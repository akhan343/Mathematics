# Colbrook's archived inputs

These four unmodified numerical JSON files are attributed to Matthew J. Colbrook, 11 September 2026. Their [upstream directory](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/verification/certificates) and [submission record](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/README.md) identify the sources. No authorship or relicensing of these data is claimed. Review redistribution terms before any public release.

The full working archive includes them to reproduce the comparison with the original method offline. The smaller Hexagon source archive omits the four JSON inputs. To run this optional comparison there, place the unchanged files from the upstream directory here. From the project root, with NumPy installed, run

```sh
python3 computation/colbrook.py computation/previous > /tmp/fr09-historical.json
cmp /tmp/fr09-historical.json computation/data/colbrook.json
```

The verifier checks the original byte digests before use. Its rational upper bounds appear in [the result file](../data/colbrook.json). See [the calculation](../README.md#independent-replay-of-colbrooks-square-certificates) for the rounding proof. These four data files supply no premise of the Lean results.
