# Counts by inclusive upper bound

Each column starts at 2. Rows overlap. See the [scope and sources](README.md).

| Criterion | 165 | 1500 | 2048 | 4096 | 8192 |
|---|---:|---:|---:|---:|---:|
| Dimensions | 164 | 1499 | 2047 | 4095 | 8191 |
| Prior construction | 162 | 1360 | 1825 | 3514 | 6828 |
| Prior proof including prior computations | 164 | 1363 | 1829 | 3518 | 6832 |
| Prior numerical evidence only in this index | 0 | 136 | 136 | 136 | 136 |
| Prior unclassified | 0 | 0 | 82 | 441 | 1223 |
| Direct bundled grid certificate | 163 | 1498 | 2046 | 2610 | 2612 |
| Direct two-field weighted product | 35 | 339 | 461 | 898 | 1775 |
| Endpoint with Lean-rule input | 6 | 19 | 21 | 27 | 35 |
| Lean rule coverage, Python selection | 153 | 1195 | 1596 | 3051 | 5836 |
| Construction including this project | 164 | 1411 | 1910 | 3744 | 7372 |
| With construction here and no prior construction indexed | 2 | 51 | 85 | 230 | 544 |
| Proof including computations here | 164 | 1499 | 2047 | 4095 | 7758 |
| With proof here and no prior proof indexed | 0 | 136 | 218 | 577 | 926 |
| Unclassified after all rules | 0 | 0 | 0 | 0 | 433 |

## First omissions from selected columns

These are gaps in the implemented tests. They carry no nonexistence or priority claim.

- `prior_explicit` omits 133, 161, 209, 245, 253, 305, 325, 329, 341, 377, 403, 413 and others.
- `prior_proof` omits 245, 253, 305, 325, 329, 341, 377, 403, 413, 425, 435, 437 and others.
- `lean_rule` omits 35, 39, 65, 77, 111, 119, 123, 130, 143, 153, 165, 183 and others.
- `explicit` omits 209, 253, 305, 325, 341, 377, 425, 437, 445, 451, 473, 483 and others.
- `proof` omits 4097, 4113, 4121, 4123, 4145, 4163, 4169, 4171, 4181, 4183, 4187, 4205 and others.
