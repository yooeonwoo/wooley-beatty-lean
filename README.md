# A counterexample to Wooley’s $L^1$ question for Beatty sequences

A single irrational slope of finite Diophantine type yields Beatty exponential sums whose $L^1$ norms grow at least as fast as $(\log N)^2$ along a subsequence. This formalizes Theorem 1.1 and Proposition 3.3 of [Dijia Chen’s paper](https://arxiv.org/abs/2611.01494).

## The three theorems

All declarations below are in the `WooleyBeatty` namespace. Write $L_{\alpha,\beta}(N)$ for the integral over $[0,1]$ of the absolute value of the exponential sum over the positive Beatty integers up to $N$.

| Lean declaration | Statement |
| --- | --- |
| `counterexample_main` | There are $\alpha>1$, $c_0>0$, and strictly increasing integers $N_j\ge2$ tending to infinity such that $1/\alpha$ has Diophantine type at most two and $L_{\alpha,-\alpha/2}(N_j)\ge c_0(\log N_j)^2$ for every $j$. |
| `disproof_wooley_L1_question` | For some fixed $\alpha,\beta$ satisfying this Diophantine condition, no real constant $C$ bounds $L_{\alpha,\beta}(N)$ by $C\log N$ for every $N\ge2$. |
| `rational_repeat_lower_bound` | For $0<\eta\le1/2$, coprime $p,q>0$ with $q$ odd and $\eta\le p/q\le1-\eta$, the first $q^2$ terms of the rational mechanical word have exponential-sum norm at least $c_\eta(\log q)^2$ once $q\ge Q_0(\eta)$. |

The squared-logarithmic lower bound matches the order of Wooley’s finite-type upper bound. The upper bound is the published comparison result. [Wooley, Theorem 2.3](https://doi.org/10.1017/S1474748026101935)

## Definitions

| Declaration | Meaning |
| --- | --- |
| `eChar x` | $\exp(2\pi i x)$ |
| `distToInt x` | Distance to the nearest integer, attained at `round x`. The theorem `distToInt_isLeast` proves minimality over all integers. |
| `beattySet α β` | Natural numbers of the form $\lfloor\alpha m+\beta\rfloor$ for an integer $m\ge1$. |
| `beattyExpSum α β N θ` | Sum of $\exp(2\pi i n\theta)$ over $1\le n\le N$ in the Beatty set. |
| `beattyL1Norm α β N` | Integral of the complex norm of that sum over $[0,1]$. |
| `mechanicalWord ρ n` | $\lfloor(n+1)\rho+1/2\rfloor-\lfloor n\rho+1/2\rfloor$. |
| `HasFiniteDiophantineType k γ` | Irrationality and a uniform positive lower bound for $Q^k\operatorname{dist}(Q\gamma,\mathbb Z)$ over positive integers $Q$. |

## How the proofs fit together

1. [Samples](WooleyBeatty/Samples.lean) multiplies indices modulo $q$ by the unit $p$ and translates by the half-grid offset. The support becomes $p$ consecutive residues. Pairing adjacent sampled frequencies bounds the grid average below by $\sin(\pi\eta)\log q/(4\pi)$. [Fourier](WooleyBeatty/Fourier.lean) proves finite Parseval from character orthogonality and bounds the loss on a shifted grid by $2\pi u\sqrt q$.
2. [Blocks](WooleyBeatty/Blocks.lean) factors the $q$ repeated periods and changes variables on each of the $q$ subintervals. [Dirichlet](WooleyBeatty/Dirichlet.lean) integrates over complete sine oscillations to prove the short-interval estimate. [Rational](WooleyBeatty/Rational.lean) uses $0\le u\le1/\sqrt q$ to get the second logarithm.
3. [Convergents](WooleyBeatty/Convergents.lean) keeps adjacent lower and upper fractions together. The initial pair is $2/17,1/8$. Each step appends partial quotients $8q$ and $2$. The lower endpoints increase to $\gamma$, and the determinant-one identity gives coprimality and the approximation error. To prove finite type, take the first selected denominator $q>Q$. Its growth bound gives $q\le19Q^2$. Separation from every fraction with denominator $Q$ gives $Q^2\operatorname{dist}(Q\gamma,\mathbb Z)\ge1/38$.
4. [Mechanical](WooleyBeatty/Mechanical.lean) identifies the irrational word with the Beatty indicator. An odd denominator keeps every shifted rational grid point at least $1/(2q)$ from an integer. The approximation therefore preserves both floors through $n=q^2$. [Transfer](WooleyBeatty/Transfer.lean) identifies the two exponential sums exactly, takes $N_j=q_j^2$, and derives the failure of every logarithmic upper bound.

## Verification

Lean and Mathlib are pinned to `v4.35.0-rc2`. [Challenge.lean](Challenge.lean) imports Mathlib modules only and states the three claims using `sorry` placeholders. [Solution.lean](Solution.lean) imports the modular development and supplies the completed proofs without placeholders or extra axioms; Comparator verifies that [Solution.lean](Solution.lean) proves the exact statements in [Challenge.lean](Challenge.lean) as configured in [comparator.json](comparator.json). The seven shared definition bodies appear verbatim in [Defs.lean](WooleyBeatty/Defs.lean).

```sh
lake build
printf '%s\n' 'import Solution' \
  '#print axioms WooleyBeatty.counterexample_main' \
  '#print axioms WooleyBeatty.disproof_wooley_L1_question' \
  '#print axioms WooleyBeatty.rational_repeat_lower_bound' | lake env lean --stdin
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
lake comparator --inadvisably-no-sandbox
```

The local run records command output and exit codes in `.lake/verification.txt`. The comparator permits `propext`, `Quot.sound`, and `Classical.choice`.

## References

- Dijia Chen, *A Counterexample to Wooley’s $L^1$ Question for Beatty Sequences*, 2026. [arXiv:2611.01494v1](https://arxiv.org/abs/2611.01494v1)
- K. Matomäki, J. Maynard, K. Soundararajan, and T. D. Wooley, *Analytic Number Theory*, Oberwolfach Reports 22 (2025), p. 2760. [Oberwolfach report](https://doi.org/10.4171/OWR/2025/51)
- T. D. Wooley, *Subconvex $L^p$-sets, Weyl’s inequality and equidistribution*, J. Inst. Math. Jussieu 25 (2026), 2919–2959. [Journal article](https://doi.org/10.1017/S1474748026101935)
