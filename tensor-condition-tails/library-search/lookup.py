"""Generate Lean #check queries, or locate declarations in a pinned source tree."""
from argparse import ArgumentParser
from pathlib import Path
import re

LIBRARIES = {
    "mathlib": ("leanprover-community/mathlib4", "31ce06eaadf4a200c0e1407c5f10953cf606b8f8", ""),
    "tauceti": ("TauCetiProject/TauCeti", "e0e414ce57522ba17560057ad0d7f2edab91bf0c", ""),
    "tr06": ("ajt60gaibb/OpenProblemsInNLA", "1842a0db71b340c9e3087d88f78dace3378f20e6",
             "tensor-computations/TR-06/lean/"),
}


def source_line(lines, name):
    """Match the declaration within a namespace. This is only a source lookup."""
    parts = name.split(".")
    pat = re.compile(r"^(?:@\[.*?\] )?(?:noncomputable )?(?:theorem|lemma|abbrev|def) "
                     r"(?:_root_\.)?([\w_'.]+)(?: |$)")
    for i in range(len(parts)):
        suffix = ".".join(parts[i:])
        matches = [k for k, line in enumerate(lines, 1)
                   if (m := pat.match(line)) and m[1] == suffix]
        if matches:
            break
    if len(matches) != 1:
        raise ValueError(f"Check {name} manually, found lines {matches}")
    return matches[0]


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("library", choices=LIBRARIES)
    p.add_argument("--sources", type=Path, help="checkout root for source locations")
    p.add_argument("--import-as", dest="module", help="single combined module for #check")
    opts = p.parse_args()
    repo, rev, base = LIBRARIES[opts.library]
    name_file = Path(__file__).with_name(opts.library + "-names.txt")
    records = [s.split() for s in name_file.read_text().splitlines() if s.strip()]
    if opts.sources:
        print("module\tname\tsource")
        for module, *names in records:
            path = base + module.replace(".", "/") + ".lean"
            lines = (opts.sources / path).read_text().splitlines()
            for name in names:
                line = source_line(lines, name)
                link = f"https://github.com/{repo}/blob/{rev}/{path}#L{line}"
                print(f"{module}\t{name}\t{link}")
    else:
        modules = [opts.module] if opts.module else [r[0] for r in records]
        for module in modules:
            print("import", module)
        print("open Module\nset_option pp.universes false")
        for _, *names in records:
            for name in names:
                print("#check", name)


if __name__ == "__main__":
    main()
