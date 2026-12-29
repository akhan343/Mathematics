#!/bin/sh
# Heuristic experiments. None of these outputs are inputs to the Lean proof.
set -eu
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export VECLIB_MAXIMUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build/discovery
run_experiment() {
    experiment_log="$1"
    shift
    printf 'Running %s\n' "$experiment_log"
    "$PYTHON" "$@" >"build/discovery/$experiment_log.txt"
}
run_experiment search_sos_8_13 code/search_sos.py --d 8 --m 13 --rounds 12 --steps 110 --seed 23423 --out build/discovery/candidate.npy
run_experiment search_spectrum code/search_spectrum.py --numeric build/discovery/candidate.npy
run_experiment search_a5 code/search_a5.py --check certificates/eight.json
run_experiment search_hopf code/search_hopf.py --scan --check certificates/hopf.json
run_experiment search_sos_7_11 code/search_sos.py --d 7 --m 11 --rounds 32
run_experiment search_sos_7_11_extra code/search_sos.py --d 7 --m 11 --rounds 256 --steps 140 --seed 75631
run_experiment search_sos_7_12 code/search_sos.py --d 7 --m 12 --rounds 16
run_experiment search_regularized_7_11 code/search_regularized.py --d 7 --rounds 420 --seed 597818
run_experiment search_regularized_8_11 code/search_regularized.py --d 8 --rounds 150 --seed 13184
for labels in 0001111 0011223 0123456; do
    run_experiment "search_blocks_11_$labels" code/search_blocks.py --labels "$labels" --m 11 --rounds 100 --steps 110 --early .000001
done
for labels in 1234567 0011223 0012345 0011224; do
    run_experiment "search_blocks_12_$labels" code/search_blocks.py --labels "$labels" --m 12 --rounds 40 --early .012
done
run_experiment search_equivariant code/search_direct.py equivariant --rounds 5000 --seed 47289
run_experiment search_smooth code/search_direct.py smooth --rounds 12 --seed 241
run_experiment search_flow code/search_direct.py flow --rounds 20 --seed 96701
run_experiment projection code/project.py
run_experiment search_hopf11 code/search_hopf11.py
run_experiment search_complex code/search_complex.py --count 10
run_experiment sp4 code/search_sp4.py
"$PYTHON" code/search_sp4.py --direct >>build/discovery/sp4.txt
for args in '10 17' '11 20' '11 19' '12 21' '15 28'; do
    set -- $args
    run_experiment "search_sos_${1}_${2}" code/search_sos.py --d "$1" --m "$2" --rounds 12 --steps 110 --seed 23423
done
run_experiment search_rotation11 code/search_rotation11.py
run_experiment probe_complex8_plain code/probe_complex8.py --plain --steps 100 --rounds 24
run_experiment probe_complex8 code/probe_complex8.py --steps 80 --rounds 48
run_experiment probe_complex8_real code/probe_complex8.py --real --steps 100 --rounds 48
run_experiment probe_words code/probe_words.py 3
printf 'Results saved in build/discovery/\n'
