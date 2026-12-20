#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=$(mktemp -d)
cleanup_ac11() { rm -rf -- "$D"; }
trap cleanup_ac11 EXIT
cc="${CXX:-c++}"
flags=(-std=c++17 -O3 -pthread)
mode="${1:-quick}"
case "$mode" in
    quick|full|search|pilots) ;;
    *) echo 'Modes are quick, full, search and pilots' >&2; exit 2 ;;
esac
if [[ "$mode" == search || "$mode" == pilots ]]; then
    "$cc" "${flags[@]}" code/search.cpp -o "$D/ac11-all"
    "$cc" "${flags[@]}" code/boundary.cpp -o "$D/ac11-bound"
    "$cc" "${flags[@]}" code/paired.cpp -o "$D/ac11-paired"
    if [[ "$mode" == pilots ]]; then
        for n in 41 42; do
            trials=5000
            if [[ $n == 42 ]]; then trials=3000; fi
            if "$D/ac11-all" "$n" 15 "${n}15" "$trials" "$D/test"; then
                echo 'Unexpected search result' >&2; exit 1
            else
                [[ $? == 1 ]]
            fi
        done
        exit 0
    fi
    python3 code/early.py "$D" "$D/ac11-all" "$D/ac11-bound" "$D/ac11-paired"
    "$D/ac11-paired" 30 3015 180 "$D/max30.txt"
    "$D/ac11-bound" 31 3115 1000 "$D/max31.txt"
    for n in {32..40}; do "$D/ac11-all" "$n" 15 "${n}15" 25000 "$D/max$n.txt"; done
    "$D/ac11-all" 36 13 114 25000 "$D/new36.txt"
    "$D/ac11-all" 37 12 3734 30000 "$D/new37.txt"
    "$D/ac11-all" 38 12 3811 18000 "$D/new38.txt"
    python3 code/early.py lifts "$D"
    for file in certificates/{max,lift,new}*.txt; do cmp "$file" "$D/${file##*/}"; done
    echo 'PASS discovery replay'
    exit 0
fi
(cd certificates/colbrook; shasum -a 256 -c SHA256SUMS)
"$cc" "${flags[@]}" code/glynn.cpp -o "$D/glynn"
"$cc" "${flags[@]}" code/ryser.cpp -o "$D/ryser"
python3 code/tests.py "$D/ryser"
python3 code/structures.py
python3 code/stress.py
python3 code/transfer.py
python3 code/transfer.py 31 0 "$D/seed34.txt"
cmp "$D/seed34.txt" certificates/seed34.txt
python3 code/transfer.py 31 1 "$D/path36.txt"
cmp "$D/path36.txt" certificates/path36.txt
python3 code/seeds.py > "$D/Seeds.lean"
cmp "$D/Seeds.lean" lean/AC11/Seeds.lean
python3 code/table.py > "$D/Through.lean"
cmp "$D/Through.lean" lean/AC11/Through.lean
python3 code/small.py > "$D/Small.lean"
cmp "$D/Small.lean" lean/AC11/Small.lean
if [[ "$mode" == full ]]; then
    "$D/glynn" certificates/colbrook/min{1..35}.txt > "$D/residues"
    cmp "$D/residues" logs/colbrook-residues.txt
    "$D/glynn" certificates/seed34.txt > "$D/seed-residues"
    cmp "$D/seed-residues" logs/seed34.txt
    "$D/glynn" certificates/path36.txt > "$D/path-residues"
    cmp "$D/path-residues" logs/path36.txt
    "$D/ryser" certificates/max{1..40}.txt certificates/lift*.txt certificates/new*.txt
else
    "$D/ryser" certificates/colbrook/min{1..18}.txt certificates/max{1..25}.txt
fi
python3 code/verify_colbrook.py "$D/glynn"
echo "PASS $mode"
