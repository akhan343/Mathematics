# AC-11 partial results on maximum row pairing and an even-order upper bound

I would like to propose a partial-results update for [AC-11](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/arithmetic-and-complexity/AC-11/README.md). The all-dimensions question should remain open.

Write $k=\lfloor\log_2(n+1)\rfloor$, $q_n=2^{n-k}$ and let $H$ be the largest integer at most $n$ with exactly $k$ ones in binary. A sign matrix with odd $\operatorname{per}(A)/q_n$ can have at most $\lfloor H/2\rfloor$ disjoint equal row pairs, even after orienting the rows by signs. The threshold is attainable for odd quotient with arbitrary values on prescribed pairs. Full matrix files attain the stronger condition $\operatorname{per}(A)=q_n$ at that threshold for every $1\le n\le40$.

A separate construction starts from a sign matrix $A$ of order $a$ with one distinguished column and all remaining columns in equal pairs. For each $t\ge1$ it gives an order-$a+2t+3$ sign matrix of permanent $2^{2t+4}\operatorname{per}(A)$. It follows that $p_n\le2^{n-4}$ for every even $n\ge36$ using the paired order-31 seed. The normalized output of this construction is always even.

The accompanying manuscript, *Paired rows and small positive permanents of sign matrices*, gives proofs and exact reproduction instructions. In the accompanying source archive, run the following from the extracted root.

```sh
lake build
lake env lean sign-permanent/lean/AuditAC11.lean
cd sign-permanent
./reproduce.sh full
./reproduce.sh search
```

The Lean library proves universal divisibility, the pairing criterion, two conditional border theorems, the transfer identity, $p_n=q_n$ through 15 and $p_n\le2^{n-3}$ for even $n\ge20$. Its stronger even-order theorem has the explicit hypothesis that the supplied order-31 permanent equals $2^{26}$. A whole-matrix inclusion-exclusion calculation checks that premise externally. The other larger finite examples also use separate exact arithmetic. The axiom log and verification report describe these distinctions.

[Matthew J. Colbrook's 2026 certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-arithmetic-2026-09-11) were the starting point. All 35 complete matrices were re-evaluated. [Yair Lavi](https://yair-lavi.com/mincs-list/conjecture-36/) reports attaining matrices through 48, which I have not independently checked beyond 40. The contribution proposed here concerns pairing and the general construction. It makes no finite-record claim. The cancellation method adapts ideas from [Mira's Hexagon preprint](https://hexagonmath.org/2612.03295v1).

GPT-6 through OpenAI Codex generated the mathematical arguments, Lean code, programs and draft manuscript. The checks were run by the same AI system. No independent human review is claimed. I welcome independent checking of the statements and the calculations before any status update.
