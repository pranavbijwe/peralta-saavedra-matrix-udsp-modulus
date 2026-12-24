# Complete solution of Problem 10.1 (Peralta–Saavedra): Optimal Common UDSP Modulus for All Matrix Algebras

**Status:** complete proof for every $`n \ge 1`$ and every $`a \in B_{M_n(\mathbb{C})}`$, without any normality hypothesis.

**Conventions.** We use the definitions and hypotheses of Problem 10.1 of A. M. Peralta and P. Saavedra, *Double spheres, measures of eccentricity, partial isometries and tripodents*, arXiv:2612.39683v1 (2026), as frozen in the locked specification. For a complex Banach space $`X`$, $`B_X`$ is the closed unit ball, $`S_X`$ is the unit sphere, $`d_e(B_X)`$ is the set of extreme points of $`B_X`$, and

```math
\mathrm{Sph}^2_X(e) = \{v \in S_X : \|v-e\|=2\}.
```

A UDSP modulus $`\delta`$ on $`(0,2]`$ satisfies: for every $`e \in d_e(B_X)`$ and every $`a \in B_X`$ with $`\|a-e\| \ge \varepsilon`$, there exists $`v \in \mathrm{Sph}^2_X(e)`$ with $`\|a-v\| \le 2-\delta(\varepsilon)`$. The scalar modulus is $`\delta_0(\varepsilon)=2-\sqrt{4-\varepsilon^2}`$. We take $`e=I_n`$ after unitary invariance; $`\mathrm{Sph}^2_{M_n(\mathbb{C})}(I_n) = \{v \in B_{M_n(\mathbb{C})} : vx=-x \ \text{for some unit } x\in\mathbb{C}^n\}`$.

**Main theorem (sharp UDSP modulus for all matrix algebras).** For every $`n\ge1`$, every $`a\in B_{M_n(\mathbb{C})}`$, and every unit vector $`x\in\mathbb{C}^n`$, writing $`\varepsilon_x=\|(a-I_n)x\|`$, there exists $`v\in \mathrm{Sph}^2_{M_n(\mathbb{C})}(I_n)`$ such that

```math
\|a-v\| \le \sqrt{4-\varepsilon_x^2}.
```

Taking $`x`$ to attain $`\varepsilon=\|a-I_n\|`$ (compactness of the unit sphere) gives, for every $`0<\varepsilon_0\le2`$ and every $`a`$ with $`\|a-I_n\|\ge\varepsilon_0`$, a $`v\in\mathrm{Sph}^2(I_n)`$ with $`\|a-v\|\le\sqrt{4-\varepsilon_0^2}=2-(2-\sqrt{4-\varepsilon_0^2})`$. Thus $`\delta(\varepsilon)=2-\sqrt{4-\varepsilon^2}`$ is a UDSP modulus for every $`M_n(\mathbb{C})`$, independent of $`n`$; it is optimal by the scalar/diagonal case. This proves Problem 10.1 affirmatively and removes the normality hypothesis of Remark `rem:matrix-normal`.

## Lemma 1 (Parrott–Davis–Kahan–Weinberger completion, explicit center)

Let $`b\in\mathbb{C}`$, $`c\in\mathbb{C}^{m\times1}`$, $`r\in\mathbb{C}^{1\times m}`$, put $`d=1-|b|^2`$, $`s=d-\|c\|^2`$, $`M=I_m+cc^*/s`$, and assume $`d>0`$, $`s>0`$, $`\|c\|^2\le d`$. For $`X\in M_m(\mathbb{C})`$ set

```math
X_0=-\frac{\bar b\,c\,r}{d},\qquad E=X-X_0 .
```

Then

```math
\left\|\begin{pmatrix}b&r\\ c&X\end{pmatrix}\right\|\le1
\quad\Longleftrightarrow\quad
E^*ME\le I_m-\frac{r^*r}{d}.
\tag{1}
```

In particular, if also $`\|r\|^2\le d`$, then $`X=X_0`$ gives a contraction.

*Proof.* Compute $`I-\begin{pmatrix}b&r\\c&X\end{pmatrix}^*\begin{pmatrix}b&r\\c&X\end{pmatrix}`$. Its $`(1,1)`$ entry is $`s>0`$, so it is positive semidefinite if and only if its Schur complement

```math
S=I_m-r^*r-X^*X-\frac1s(r^*b+X^*c)(\bar b\,r+c^*X)\ge0.
```

Expanding and completing the square in $`X`$ using $`X_0=-\bar b\,cr/d`$ and $`M=I_m+cc^*/s`$ gives the exact identity

```math
S=I_m-\frac{r^*r}{d}-E^*ME.
```

This is (1). For $`X=X_0`$ we have $`E=0`$, and (1) reduces to $`0\le I_m-r^*r/d`$, i.e. $`\|r\|^2\le d`$. $`\square`$

## Lemma 2 (shifted defect-ball estimate)

Let

```math
a=\begin{pmatrix}\alpha&r\\c&D\end{pmatrix}\in M_{n}(\mathbb{C})
```

be a contraction ($`\|a\|\le1`$). Put $`d=1-|\alpha|^2`$, $`C=\|c\|^2`$, $`\Delta_0=2d-C`$, and assume $`d>0`$ and $`C<d`$ (so $`s=d-C>0`$ and $`\Delta_0>0`$). Set

```math
Y_c=-\frac{\overline{\alpha+1}\,c\,r}{\Delta_0},\qquad W=D-Y_c .
```

Then $`\|W\|\le1`$.

*Proof.* Apply Lemma 1 to $`a`$ with $`b=\alpha`$, $`X=D`$ and $`s=d-C>0`$. Putting $`D_0=-\bar\alpha\,cr/d`$ and $`E=D-D_0`$, we have $`E^*ME\le I_m-r^*r/d`$. Hence for every $`y\in\mathbb{C}^m`$, putting $`u=c^*Ey`$ and $`t=ry`$,

```math
\|Ey\|^2+\frac{|u|^2}{s}\le\|y\|^2-\frac{|t|^2}{d}. \tag{2}
```

Now $`D_0-Y_c=L\,cr`$ with

```math
L=\frac{d-\bar\alpha\,s}{d(d+s)} \qquad (s=d-C,\quad \Delta_0=d+s).
```

Hence $`W=E+Lcr`$ and $`Wy=Ey+Lct`$. Using (2) and $`s+C=d`$,

```math
\begin{aligned}
\|y\|^2-\|Wy\|^2
&\ge \frac{|u|^2}{s}+\frac{|t|^2}{d}-2\mathrm{Re}(Lt\bar u)-|L|^2|t|^2 C \\
&=\frac1s|u-sLt|^2+|t|^2\left(\frac1d-|L|^2(s+C)\right) \\
&=\frac1s|u-sLt|^2+|t|^2\left(\frac1d-|L|^2 d\right)\ge0,
\end{aligned}
```

because $`s+C=d`$ and $`|L|\,d\le1`$. The latter follows without square roots from the exact identity

```math
(d+s)^2-|d-\bar\alpha\,s|^2=s^2d+2ds(1+\mathrm{Re}\,\alpha)\ge0,
```

since $`|L|\,d=|d-\bar\alpha s|/(d+s)\le1`$. Nonnegativity holds because $`|L|\,d\le1`$ is equivalently $`|L|^2d^2\le1`$, and the displayed identity is nonnegative whenever $`s\ge0`$ and $`\mathrm{Re}\,\alpha\ge-1`$ (the latter follows from $`|\alpha|^2\le1`$). Thus $`\|W\|\le1`$. $`\square`$

## Proof of the theorem

If $`n=1`$, then $`a=\alpha\in\overline{\mathbb{D}}`$, $`\varepsilon_x=|\alpha-1|`$, and taking $`v=-1\in\mathrm{Sph}^2_{\mathbb{C}}(1)`$ gives

```math
|a-v|^2=|\alpha+1|^2=4-|\alpha-1|^2-2(1-|\alpha|^2)\le4-\varepsilon_x^2.
```

Assume henceforth $`n\ge2`$ and work in an orthonormal basis with first vector $`x`$; write

```math
a=\begin{pmatrix}\alpha&r\\c&D\end{pmatrix},\qquad m=n-1,\quad C=\|c\|^2,\quad
\varepsilon_x^2=|\alpha-1|^2+C.
```

Recall $`d=1-|\alpha|^2`$, $`\Delta_0=2d-C`$, and

```math
r_0^2:=4-\varepsilon_x^2,\qquad r_0>0.
```

By the parallelogram identity, $`r_0^2-|\alpha+1|^2=2d-C=\Delta_0`$.

### Case 1: $`d>0`$ and $`C<d`$ (strict interior $`s>0`$)

From $`a^*a\le I_n`$ we get $`C\le d`$ (already strict) and $`\|r\|^2\le d`$. Define

```math
Y_c=-\frac{\overline{\alpha+1}\,c\,r}{\Delta_0},\qquad W=D-Y_c,\qquad
v:=\begin{pmatrix}-1&0\\0&W\end{pmatrix}.
```

By Lemma 2, $`\|W\|\le1`$, so $`\|v\|\le1`$; moreover $`vx=-x`$, which gives $`\|v\|=1`$ and $`\|v-I_n\|=2`$, i.e. $`v\in\mathrm{Sph}^2(I_n)`$. Also, putting $`b=(\alpha+1)/r_0`$, $`c'=c/r_0`$, $`r'=r/r_0`$, we have $`1-|b|^2=\Delta_0/r_0^2>0`$ and

```math
\frac{a-v}{r_0}=\begin{pmatrix}b&r'\\c'&Y_c/r_0\end{pmatrix}
=\begin{pmatrix}b&r'\\c'&-\dfrac{\bar b\,c'r'}{1-|b|^2}\end{pmatrix}.
```

Since $`C<d`$ and $`\|r\|^2\le d`$, we have

```math
s'=(1-|b|^2)-\|c'\|^2=\frac{2d-2C}{r_0^2}>0,
\qquad
\|r'\|^2=\frac{\|r\|^2}{r_0^2}\le\frac{\Delta_0}{r_0^2}=1-|b|^2.
```

Hence Lemma 1 gives $`\|(a-v)/r_0\|\le1`$, i.e. $`\|a-v\|\le r_0=\sqrt{4-\varepsilon_x^2}`$.

### Case 2: $`d>0`$ and $`C=d`$ (zero-limit-free boundary $`s=0`$)

Here positivity of $`I_n-a^*a`$ with $`(1,1)`$ entry $`0`$ forces $`c^*D=-\bar\alpha\,r`$ (row vector). Set $`\Delta_0=d`$ and $`Y_c=-\overline{\alpha+1}\,cr/d`$, $`W=D-Y_c`$. Then the direct algebraic identities

```math
W^*W=D^*D+r^*r\le I_m,
\qquad
(a-v)^*(a-v)=\mathrm{diag}\left(r_0^2,\ \frac{r_0^2}{d}\,r^*r\right)\le r_0^2 I_n
```

hold exactly, with $`r_0^2=|\alpha+1|^2+d`$ and $`\|r\|^2\le d`$; hence $`v=\mathrm{diag}(-1,W)\in\mathrm{Sph}^2(I_n)`$ and $`\|a-v\|\le r_0`$.

### Case 3: $`d=0`$ ($`|\alpha|=1`$)

Contraction forces $`c=0`$ and $`r=0`$ (the first column and row have norm $`1`$), so $`a=\mathrm{diag}(\alpha,D)`$ with $`\|D\|\le1`$. Take $`W=D`$ and $`v=\mathrm{diag}(-1,D)`$; then $`v\in\mathrm{Sph}^2(I_n)`$ and

```math
\|a-v\|=|\alpha+1|=\sqrt{4-|\alpha-1|^2}=\sqrt{4-\varepsilon_x^2},
```

using the boundary identity $`|\alpha+1|^2=4-|\alpha-1|^2`$ for $`|\alpha|=1`$.

This proves the theorem for every unit $`x`$ and every $`a\in B_{M_n(\mathbb{C})}`$.

### Unitary invariance and optimality

For an extreme point $`e=u\in U(n)`$ of $`B_{M_n(\mathbb{C})}`$, multiply $`a`$ on the left by $`u^*`$ and map $`v'\in\mathrm{Sph}^2(I_n)`$ to $`v=uv'`$: this preserves both balls and the double sphere, hence the same bound holds for every $`e\in d_e(B_{M_n(\mathbb{C})}) = U(n)`$.

Optimality: fix any $`n\ge1`$, take $`a=\lambda I_n`$ with $`|\lambda|=1`$, and put $`\varepsilon=|\lambda-1|`$. Then $`\|a-I_n\|=\varepsilon`$. Every $`v\in\mathrm{Sph}^2(I_n)`$ satisfies $`vx=-x`$ for some unit $`x`$, hence by the scalar boundary identity

```math
\|a-v\|\ge\|(a-v)x\|=|\lambda+1|=\sqrt{4-|\lambda-1|^2}=\sqrt{4-\varepsilon^2}.
```

Thus no larger modulus than $`2-\sqrt{4-\varepsilon^2}`$ can work for any $`M_n(\mathbb{C})`$. Combining the upper bound with this lower bound proves that $`\delta(\varepsilon)=2-\sqrt{4-\varepsilon^2}`$ is the **optimal common UDSP modulus** for every $`M_n(\mathbb{C})`$, $`n\ge1`$, with no normality assumption. $`\square`$

## Exact verification (zero floating-point decisions)

`verify/verify_peralta_10_1.py` checks seven SymPy polynomial identities over $`\mathbb{Q}`$ (Lemma 1 cleared denominator identity; Lemma 2 $`L`$ identity, triangle difference identity, and square-completion identity; $`r_0^2-|\alpha+1|^2=2d-C`$; the optimality identity; and the $`s=0`$ boundary identities reduced modulo $`|\alpha|^2+\|c\|^2=1`$). It then checks **34 exact contractions over $`\mathbb{Q}(i)`$** across $`n=1,\dots,5`$ (strict Parrott contractions, $`s=0`$ boundary contractions, $`d=0`$ sharp optimality cases, and Pythagorean rational-orthogonal rotations), using exact Hermitian congruence elimination for every positivity decision. Ten Red-Beam planted-error/hypothesis-drop controls are all rejected.

`lean/PeraltaMatrixUDSP.lean` gives a zero-Mathlib Lean 4.37.1 formalization of the cleared-denominator scalar core over $`\mathbb{Z}[i]`$: **45 public theorems**, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide`. Its unified theorem `matrix_udsp_optimal_modulus` quantifies over arbitrary $`m : \mathbb{N}`$ (all $`n=m+1\ge1`$) and assembles the radius identity, nonnegativity, scalar/boundary cases, triangle bound $`|L|^2d^2\le1`$, and all-$`n`$ optimality. Run `bash verify/replay.sh`; it exits `0` iff both audits pass.
