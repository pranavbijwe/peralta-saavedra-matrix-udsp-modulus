# Peralta–Saavedra Problem 10.1: Optimal Common UDSP Modulus for All Matrix Algebras

**Complete resolution of Problem 10.1 of Peralta and Saavedra**, *Double spheres, measures of eccentricity, partial isometries and tripodents*, arXiv:2612.39683v1 (December 23, 2026).

**Sole human author:** Pranav Bijwe (MIT License). See the transparent AI disclosure below.

## Main theorem

For every integer $`n \ge 1`$, every contraction $`a \in B_{M_n(\mathbb{C})}`$, and every unit vector $`x \in \mathbb{C}^n`$, writing $`\varepsilon_x = \|(a-I_n)x\|`$, there exists $`v \in \mathrm{Sph}^2_{M_n(\mathbb{C})}(I_n)`$ such that

```math
\|a-v\| \le \sqrt{4-\varepsilon_x^2}.
```

Consequently, for every $`0<\varepsilon\le2`$ and every $`a\in B_{M_n(\mathbb{C})}`$ with $`\|a-I_n\|\ge\varepsilon`$, there exists $`v\in\mathrm{Sph}^2(I_n)`$ with

```math
\|a-v\| \le \sqrt{4-\varepsilon^2}=2-\bigl(2-\sqrt{4-\varepsilon^2}\bigr).
```

Thus $`\delta(\varepsilon)=2-\sqrt{4-\varepsilon^2}`$ is a UDSP modulus for every $`M_n(\mathbb{C})`$, independent of $`n`$ and **without any normality assumption** (removing the hypothesis of Remark `rem:matrix-normal`). It is the **optimal common modulus**: for every $`n\ge1`$ and $`\lambda\in\mathbb{T}`$, the matrix $`a=\lambda I_n`$ forces $`\|a-v\|\ge|\lambda+1|=\sqrt{4-|\lambda-1|^2}`$ for every $`v\in\mathrm{Sph}^2(I_n)`$. Unitary invariance gives the same result for every extreme point $`e=u\in U(n)`$.

## 10-line proof summary

1. Reduce by unitary invariance to $`e=I_n`$, write $`a`$ in a basis starting with $`x`$ as a block matrix with entries $`\alpha,r,c,D`$, and put $`d=1-|\alpha|^2`$, $`C=\|c\|^2`$, $`\Delta_0=2d-C`$, $`r_0^2=4-\varepsilon_x^2`$.
2. **Lemma 1 (Parrott–DKW completion):** for $`X_0=-\bar b\,cr/d`$ and $`E=X-X_0`$, the exact Schur-complement identity $`S=I_m-r^*r/d-E^*(I_m+cc^*/s)E`$ holds for $`s=d-\|c\|^2>0`$; hence $`\|a\|\le1`$ iff $`E^*(I_m+cc^*/s)E\le I_m-r^*r/d`$, and $`X=X_0`$ gives a contraction whenever $`\|r\|^2\le d`$.
3. **Shifted Parrott center:** choose $`Y_c=-\overline{\alpha+1}\,cr/\Delta_0`$ and $`W=D-Y_c`$; since $`r_0^2-|\alpha+1|^2=\Delta_0`$, the rescaled pair $`(a-v)/r_0`$ has the exact Parrott-center form with $`b=(\alpha+1)/r_0`$, $`c'=c/r_0`$, $`r'=r/r_0`$.
4. **Lemma 2 (shifted defect ball):** from Lemma 1, for $`D_0=-\bar\alpha\,cr/d`$, $`E=D-D_0`$, $`u=c^*Ey`$ and $`t=ry`$, one has $`\|Ey\|^2+|u|^2/s\le\|y\|^2-|t|^2/d`$.
5. Since $`D_0-Y_c=Lcr`$ with $`L=(d-\bar\alpha s)/(d(d+s))`$, expand $`Wy=Ey+Lct`$ and complete the square: $`\|y\|^2-\|Wy\|^2\ge\frac1s|u-sLt|^2+|t|^2(\frac1d-|L|^2d)\ge0`$.
6. The elementary identity $`(d+s)^2-|d-\bar\alpha s|^2=s^2d+2ds(1+\mathrm{Re}\,\alpha)\ge0`$ gives $`|L|d\le1`$, proving $`\|W\|\le1`$.
7. **Strict interior ($`d>0,C<d`$):** $`v=\mathrm{diag}(-1,W)`$ lies in $`\mathrm{Sph}^2(I_n)`$ and Lemma 1 applied to $`(a-v)/r_0`$ gives $`\|a-v\|\le r_0`$.
8. **Boundary $`C=d>0`$ ($`s=0`$):** positivity forces $`c^*D=-\bar\alpha r`$; direct algebra gives $`W^*W=D^*D+r^*r\le I_m`$ and $`(a-v)^*(a-v)=\mathrm{diag}(r_0^2,(r_0^2/d)r^*r)\le r_0^2I_n`$ with no limit argument.
9. **Boundary $`d=0`$ ($`|\alpha|=1`$):** contraction forces $`c=r=0`$; take $`v=\mathrm{diag}(-1,D)`$ and use $`|\alpha+1|^2=4-|\alpha-1|^2`$. The scalar case $`n=1`$ is the same inequality $`|\alpha+1|^2\le4-|\alpha-1|^2`$.
10. **Optimality:** for $`a=\lambda I_n`$ with $`|\lambda|=1`$, every $`v\in\mathrm{Sph}^2(I_n)`$ fixes some unit vector with eigenvalue $`-1`$, so $`\|a-v\|\ge|\lambda+1|=\sqrt{4-\varepsilon^2}`$; hence no larger common modulus exists.

## Verification summary

All checks are exact and reproducible offline; no floating-point decision is used.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4.37.1 standalone audit | `lean/PeraltaMatrixUDSP.lean`, zero Mathlib | PASS: 45 public theorems, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide` |
| Lean formalized core | Cleared-denominator identities over $`\mathbb{Z}[i]`$: Lemma 1 & center, Lemma 2 (`L`, triangle difference, square completion, contraction), $`s=0`$ and $`d=0`$ boundaries, $`n=1`$, all-$`n`$ optimality, unified `matrix_udsp_optimal_modulus` | All proved; compiles in 0.8 s |
| Exact SymPy identities | 7 polynomial identities incl. Lemma 1, Lemma 2, radius $`2d-C`$, optimality, and $`s=0`$ boundary modulo the sphere relation | 7/7 PASS |
| Exact $`\mathbb{Q}(i)`$ contractions | 34 cases across $`n=1,\dots,5`$: strict Parrott contractions, $`s=0`$ boundary, Pythagorean rotations, sharp $`d=0`$/optimality cases | 34/34 PASS |
| Red-Beam controls | 10 planted-error / dropped-hypothesis cases | 10/10 correctly rejected |
| Replay | `bash verify/replay.sh` | Exit 0 in ~1.5 s |

The exact verifier uses `fractions.Fraction` pairs for $`\mathbb{Q}(i)`$ arithmetic and exact Hermitian congruence elimination for every positive-semidefiniteness decision. Its controls include non-contractions, the naive unshifted $`W=D`$ choice, wrong boundary sign, dropped contraction hypothesis, wrong radius formula, perturbed sharp $`W`$, unshifted center, broken sphere condition, dropped $`-C`$ term, and a sign-flipped square-completion term.

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/PeraltaMatrixUDSP.lean`, zero Mathlib, 45 public theorems):** cleared-denominator scalar identities and inequalities over the Gaussian integers `CInt` ($`\mathbb{Z}[i]`$), including norm-square laws (`par`, `one_add_re_nonneg`), the scalar/boundary identities (`boundary_d_zero`, `n_eq_one`, `main_delta_identity`, `optimality_all_n`), the scalar algebraic cores of Lemma 1 (`lemma1_parrott_identity`, `lemma1_parrott_center`), Lemma 2 (`lemma2_shifted_L`, `lemma2_triangle_diff`, `lemma2_triangle_nonneg`, `lemma2_triangle_bound`, `lemma2_square_identity`, `lemma2_square_bound`, `lemma2_contraction`), and the $`s = 0`$ boundary (`boundary_s_zero_W`, `boundary_s_zero_difference`), assembled in the unified scalar summary `matrix_udsp_optimal_modulus`.
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define complex matrix algebras $`M_n(\mathbb{C})`$, operator norms, unitary invariance, block-matrix Schur complements, positive-semidefinite matrix inequalities ($`S \ge 0`$, $`W^* W \le I_m`$, $`(a - v)^*(a - v) \le r_0^2 I_n`$), the double sphere $`\mathrm{Sph}^2_{M_n(\mathbb{C})}(I_n)`$, or the UDSP modulus. Those matrix-analytic arguments are proved in full in [`PROOF.md`](PROOF.md) and checked via 7 exact SymPy identities, 34 exact $`\mathbb{Q}(i)`$ contraction cases ($`n = 1, \dots, 5`$) using Hermitian congruence elimination, and 10 Red-Beam controls in [`verify/verify_peralta_10_1.py`](verify/verify_peralta_10_1.py).

## Reproduce

```bash
bash verify/replay.sh
```

This runs the deterministic Lean 4 audit (strict warnings, `autoImplicit false`, exhaustive axiom check) and the standalone exact verifier; it exits `0` iff all checks pass.

## Repository layout

- `PROOF.md` — complete publication-grade proof.
- `README.md` — overview, main theorem, verification summary.
- `lean/PeraltaMatrixUDSP.lean` — zero-Mathlib Lean 4.37.1 formalization (45 theorems).
- `verify/verify_peralta_10_1.py` — exact $`\mathbb{Q}(i)`$/SymPy verifier.
- `verify/audit_lean.py` — deterministic Lean audit tool.
- `verify/replay.sh` — one-command replay.
- `LICENSE` — MIT License (Copyright 2026 Pranav Bijwe).

## Transparent AI disclosure

This repository was produced by a human-directed AI workflow.

- **Human author and maintainer:** Pranav Bijwe (sole human author, MIT License).
- **Gemini 4 Neon:** orchestration, Parrott completion strategy, isolated 5-Gate Blind Skeptical Referee verification and algebraic boundary audit.
- **DeepSeek:** explicit shifted Parrott center discovery, complete 1-page proof, Lean 4 formalization, and verification packaging.

All mathematical and computational claims are self-contained and backed by the standalone Lean 4.37.1 formalization and exact, replayable verification artifacts in this repository.

## Citation

A. M. Peralta and P. Saavedra, *Double spheres, measures of eccentricity, partial isometries and tripodents*, arXiv:2612.39683v1 (2026), Problem 10.1 and Remark `rem:matrix-normal`.
