"""Check that the sphere verifier rejects corrupted trees, independent of hashes."""
from pathlib import Path
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import compile_program


def test(directory):
    check = directory / "check"
    search = directory / "search"
    compile_program("search.cpp", search)
    compile_program("check.cpp", check)
    proof = directory / "tree"

    def generate(box):
        subprocess.run([search, *box, proof], stdout=subprocess.PIPE, check=True)
        subprocess.run([check, *box, proof], stdout=subprocess.PIPE, check=True)
        return proof.read_bytes()

    def reject(label, box, data, reason):
        proof.write_bytes(data)
        proc = subprocess.run([check, *box, proof], capture_output=True, text=True)
        if proc.returncode != 2 or reason not in proc.stderr:
            raise ValueError((label, proc.returncode, proc.stderr))
        print(label, proc.stderr.strip())

    a = ["12", "12", "11"]
    b = ["15", "10", "3"]
    row = generate(a)
    if len(row) != 29 or row[:1] != b"C":
        raise RuntimeError("generator changed the short test tree")
    reject("missing file contents", a, b"", "incomplete tree")
    reject("skipped box", a, b"X", "box deletion")
    reject("zero dual", a, b"C" + bytes(28), "weighted separation")
    reject("impossible threshold", a, row[:-4] + bytes.fromhex("00000080"),
           "unexcluded direction")
    reject("out of cover", ["10", "11", "0"], row, "box out of range")
    tree = generate(b)
    reject("skipped patch", b, b"N" + b"X"*64, "patch deletion")
    reject("truncated", b, tree[:-1], "incomplete tree")
    reject("extra bytes", b, tree + b"X", "trailing data")
    reject("invalid record", b, b"Q", "separator code")
    pos = 0
    while pos < len(tree) and tree[pos] != ord("P"):
        pos += 29 if tree[pos] == ord("C") else 1
    if pos == len(tree):
        raise RuntimeError("generator produced no joint test")
    reject("zero joint bound", b, tree[:pos+25] + bytes(8) + tree[pos+33:], "joint bound")
    reject("negative joint threshold", b, tree[:pos+25] + b"\xff"*4 + tree[pos+29:],
           "negative thresholds")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        test(Path(root))
