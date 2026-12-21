# Selected MathlibExt modules for SP-03

The source is [ATLAS Lean, library/MathlibExt at commit 2c163d1726640a0c4d5b9d63562abacdad0382d8](https://github.com/facebookresearch/atlas-lean/tree/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/MathlibExt). The upstream [LICENSE](LICENSE) and [NOTICE](NOTICE) are included. The upstream toolchain is Lean 4.36.0. The parent Lake project uses Lean 4.37.0-rc1.

The four source files listed in [UPSTREAM.sha256](UPSTREAM.sha256) are the complete local selection. The hashes refer to the original files. Only PuiseuxTheorem.lean has changed. The [patch](lean-4.37.patch) records the port. Its extensionality proofs use AddMonoidAlgebra.ext_iff and Finsupp.ext, its division cancellation uses div_left_inj₀, and its proof that the power series ideal is proper uses Ideal.isPrime_span_singleton_of_prime and PowerSeries.prime_X. No theorem statement changed.

From the workspace root, with an upstream checkout at ATLAS, the following checks reproduce the selected sources.

```sh
set -eu
vendor="$PWD/symplectic-ed/lean/vendor/atlas"
test "$(git -C "$ATLAS" rev-parse HEAD)" = 2c163d1726640a0c4d5b9d63562abacdad0382d8
stage=$(mktemp -d)
(cd "$ATLAS/library" && shasum -a 256 -c "$vendor/UPSTREAM.sha256")
while read -r digest f; do
    mkdir -p "$stage/$(dirname "$f")"
    cp "$ATLAS/library/$f" "$stage/$f"
done < "$vendor/UPSTREAM.sha256"
(cd "$stage" && patch -p1 < "$vendor/lean-4.37.patch")
diff -ru "$vendor/MathlibExt" "$stage/MathlibExt"
```

The Puiseux field theorem is used in SP03.Puiseux. The distinct eigenbasis theorem is used in SP03.OrdinarySpectrum. Both are included in the declaration audit alongside [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c) and SP03. The normal build needs no external ATLAS checkout.
