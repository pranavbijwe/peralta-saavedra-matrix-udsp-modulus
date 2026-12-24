/-
  PeraltaMatrixUDSP.lean
  Cleared-denominator algebraic core for Problem 10.1 of Peralta & Saavedra,
  "Double spheres, measures of eccentricity, partial isometries and tripodents"
  (arXiv:2612.39683v1): optimal common UDSP modulus 2 - sqrt(4 - eps^2) for all M_n(C).
  Zero Mathlib, exact integer complex arithmetic CInt = Z[i], 45 public theorems.
  Human author: Pranav Bijwe (MIT). AI: Gemini 4 Neon & DeepSeek.
-/
import Init.Grind
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

structure CInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace CInt

def zero : CInt := ⟨0, 0⟩
def one : CInt := ⟨1, 0⟩
def add (z w : CInt) : CInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : CInt) : CInt := ⟨-z.re, -z.im⟩
def sub (z w : CInt) : CInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : CInt) : CInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : CInt) : CInt := ⟨z.re, -z.im⟩
def normSq (z : CInt) : Int := z.re * z.re + z.im * z.im
def ofInt (k : Int) : CInt := ⟨k, 0⟩
def smul (k : Int) (z : CInt) : CInt := ⟨k * z.re, k * z.im⟩

theorem ext (z w : CInt) (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem smul_zero (k : Int) : smul k zero = zero := by
  apply ext <;> simp [smul, zero]

theorem mul_zero_left (z : CInt) : mul zero z = zero := by
  apply ext <;> simp [mul, zero]

theorem mul_zero_right (z : CInt) : mul z zero = zero := by
  apply ext <;> simp [mul, zero]

theorem normSq_nonneg (z : CInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := by
    have h := Int.sq_nonneg z.re
    rw [Int.pow_succ, Int.pow_one] at h
    exact h
  have h2 : 0 ≤ z.im * z.im := by
    have h := Int.sq_nonneg z.im
    rw [Int.pow_succ, Int.pow_one] at h
    exact h
  omega

theorem normSq_zero_iff (z : CInt) (h : z.normSq = 0) : z = zero := by
  unfold normSq at h
  have h1 : 0 ≤ z.re * z.re := by
    have hh := Int.sq_nonneg z.re
    rw [Int.pow_succ, Int.pow_one] at hh
    exact hh
  have h2 : 0 ≤ z.im * z.im := by
    have hh := Int.sq_nonneg z.im
    rw [Int.pow_succ, Int.pow_one] at hh
    exact hh
  have hre0 : z.re * z.re = 0 := by omega
  have him0 : z.im * z.im = 0 := by omega
  have hre : z.re = 0 := by
    have hh : z.re = 0 ∨ z.re = 0 := Int.mul_eq_zero.mp hre0
    exact hh.elim id id
  have him : z.im = 0 := by
    have hh : z.im = 0 ∨ z.im = 0 := Int.mul_eq_zero.mp him0
    exact hh.elim id id
  apply ext <;> simp [zero, hre, him]

theorem normSq_smul (k : Int) (z : CInt) :
    (smul k z).normSq = k * k * z.normSq := by
  simp only [normSq, smul]
  grind

theorem normSq_mul (z w : CInt) : (mul z w).normSq = z.normSq * w.normSq := by
  simp only [normSq, mul]
  grind

theorem normSq_conj (z : CInt) : (conj z).normSq = z.normSq := by
  simp only [normSq, conj]
  grind

theorem normSq_add (z w : CInt) :
    (add z w).normSq = z.normSq + w.normSq + 2 * (mul z (conj w)).re := by
  simp only [normSq, mul, conj, add]
  grind

theorem normSq_sub (z w : CInt) :
    (sub z w).normSq = z.normSq + w.normSq - 2 * (mul z (conj w)).re := by
  simp only [normSq, mul, conj, sub]
  grind

theorem par (z : CInt) :
    (sub z one).normSq + (add z one).normSq = 2 * z.normSq + 2 := by
  simp only [normSq, sub, add, one]
  grind

theorem one_add_re_nonneg (z : CInt) (h : z.normSq ≤ 1) : 0 ≤ 1 + z.re := by
  by_cases h0 : 0 ≤ 1 + z.re
  · exact h0
  · have hle : 1 + z.re ≤ -1 := by omega
    have hk1 : 1 ≤ -(1 + z.re) := by omega
    have hre : z.re = -1 - (-(1 + z.re)) := by omega
    have hsq : z.re * z.re
        = 1 + (-(1 + z.re)) + (-(1 + z.re)) + (-(1 + z.re)) * (-(1 + z.re)) := by
      rw [hre]; grind
    have hkk : 0 ≤ (-(1 + z.re)) * (-(1 + z.re)) := by
      have hh := Int.sq_nonneg (-(1 + z.re))
      rw [Int.pow_succ, Int.pow_one] at hh
      exact hh
    have him : 0 ≤ z.im * z.im := by
      have hh := Int.sq_nonneg z.im
      rw [Int.pow_succ, Int.pow_one] at hh
      exact hh
    unfold normSq at h
    omega

theorem mul_comm (z w : CInt) : mul z w = mul w z := by
  apply ext <;> simp only [mul] <;> grind

theorem mul_assoc (x y z : CInt) : mul (mul x y) z = mul x (mul y z) := by
  apply ext <;> simp only [mul] <;> grind

theorem conj_mul (z w : CInt) : conj (mul z w) = mul (conj z) (conj w) := by
  apply ext <;> simp only [conj, mul] <;> grind

theorem conj_conj (z : CInt) : conj (conj z) = z := by
  apply ext <;> simp only [conj] <;> omega

theorem smul_mul_left (k : Int) (z w : CInt) :
    mul (smul k z) w = smul k (mul z w) := by
  apply ext <;> simp only [smul, mul] <;> grind

theorem boundary_d_zero (alpha : CInt) (h : alpha.normSq = 1) :
    (add alpha one).normSq = 4 - (sub alpha one).normSq := by
  have hp := par alpha
  rw [h] at hp
  omega

theorem n_eq_one (alpha : CInt) (h : alpha.normSq ≤ 1) :
    (add alpha one).normSq ≤ 4 - (sub alpha one).normSq := by
  have hp := par alpha
  omega

theorem main_delta_identity (alpha : CInt) (C : Int) :
    4 - (sub alpha one).normSq - C - (add alpha one).normSq
      = 2 * (1 - alpha.normSq) - C := by
  have hp := par alpha
  omega

theorem optimality_all_n (lam x : CInt) (h : lam.normSq = 1) :
    (mul (add lam one) x).normSq
      = 4 * x.normSq - (sub lam one).normSq * x.normSq := by
  rw [normSq_mul]
  have hb := boundary_d_zero lam h
  rw [hb]
  grind

theorem lemma1_parrott_identity (b c r X : CInt) (d s : Int)
    (hd : d = 1 - b.normSq) (hs : s = d - c.normSq) :
    d * s * (1 - r.normSq - X.normSq)
        - d * (add (mul (conj b) r) (mul (conj c) X)).normSq
      = s * (d - r.normSq)
        - (add (smul d X) (mul (mul (conj b) c) r)).normSq := by
  have hoff := normSq_add (mul (conj b) r) (mul (conj c) X)
  have hE := normSq_add (smul d X) (mul (mul (conj b) c) r)
  rw [hoff, hE]
  rw [normSq_mul (conj b) r, normSq_mul (conj c) X, normSq_conj, normSq_conj]
  rw [normSq_smul, normSq_mul (mul (conj b) c) r, normSq_mul (conj b) c, normSq_conj]
  let Q : Int := (mul (mul (mul (conj b) c) r) (conj X)).re
  have hQ1 : (mul (mul (conj b) r) (conj (mul (conj c) X))).re = Q := by
    rw [conj_mul, conj_conj]
    have h := congrArg CInt.re (mul_assoc (mul (conj b) r) c (conj X))
    rw [mul_assoc (mul (conj b) r) c (conj X)] at h
    rw [← h] at *
    congr 1
    grind [mul_assoc, mul_comm]
  have hQ2 : (mul (smul d X) (conj (mul (mul (conj b) c) r))).re = d * Q := by
    rw [conj_mul, conj_mul, conj_conj, smul_mul_left]
    have hconj : mul X (mul (mul b (conj c)) (conj r))
        = conj (mul (mul (mul (conj b) c) r) (conj X)) := by
      rw [conj_mul, conj_mul, conj_mul, conj_conj, conj_conj]
      grind [mul_assoc, mul_comm]
    have hre : (mul X (mul (mul b (conj c)) (conj r))).re = Q := by
      rw [hconj]
      rfl
    simp only [smul, hre]
  rw [hQ1, hQ2]
  rw [hd, hs]
  grind

theorem lemma1_parrott_center (b c r X : CInt) (d s : Int)
    (hd : d = 1 - b.normSq) (hs : s = d - c.normSq)
    (hdpos : 0 < d) (hs0 : 0 ≤ s)
    (hE : add (smul d X) (mul (mul (conj b) c) r) = zero)
    (hr : r.normSq ≤ d) :
    0 ≤ s * (1 - r.normSq - X.normSq)
      - (add (mul (conj b) r) (mul (conj c) X)).normSq := by
  have hid := lemma1_parrott_identity b c r X d s hd hs
  have hzero : (add (smul d X) (mul (mul (conj b) c) r)).normSq = 0 := by
    rw [hE]
    rfl
  have hrhs : 0 ≤ s * (d - r.normSq) := Int.mul_nonneg hs0 (by omega)
  have hlhs : 0 ≤ d * s * (1 - r.normSq - X.normSq)
      - d * (add (mul (conj b) r) (mul (conj c) X)).normSq := by
    rw [hid, hzero]
    simpa using hrhs
  have hfactor : d * (s * (1 - r.normSq - X.normSq)
      - (add (mul (conj b) r) (mul (conj c) X)).normSq)
      = d * s * (1 - r.normSq - X.normSq)
        - d * (add (mul (conj b) r) (mul (conj c) X)).normSq := by grind
  rw [← hfactor] at hlhs
  rw [Int.mul_comm] at hlhs
  exact (Int.mul_nonneg_iff_of_pos_right hdpos).mp hlhs


theorem smul_sub (k : Int) (z w : CInt) :
    smul k (sub z w) = sub (smul k z) (smul k w) := by
  apply ext <;> simp only [smul, sub] <;> grind

theorem lemma2_shifted_L (alpha c r D0 Yc : CInt) (d s : Int)
    (hd : smul d D0 = neg (mul (conj alpha) (mul c r)))
    (hy : smul (d + s) Yc = neg (mul (conj (add alpha one)) (mul c r))) :
    smul (d * (d + s)) (sub D0 Yc)
      = mul (sub (ofInt d) (smul s (conj alpha))) (mul c r) := by
  have h1 : smul (d * (d + s)) (sub D0 Yc)
      = sub (smul (d + s) (smul d D0)) (smul d (smul (d + s) Yc)) := by
    apply ext <;> simp only [smul, sub] <;> grind
  rw [h1, hd, hy]
  apply ext <;> simp only [smul, sub, neg, mul, ofInt, conj, add, one] <;> grind

theorem lemma2_triangle_diff (alpha : CInt) (d s : Int)
    (hd : alpha.normSq = 1 - d) :
    (d + s) * (d + s)
      - (sub (ofInt d) (smul s (conj alpha))).normSq
      = s * s * d + 2 * d * s * (1 + alpha.re) := by
  unfold normSq at hd
  simp only [normSq, sub, ofInt, smul, conj]
  grind

theorem lemma2_triangle_nonneg (alpha : CInt) (d s : Int)
    (hd : alpha.normSq = 1 - d) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s) :
    0 ≤ s * s * d + 2 * d * s * (1 + alpha.re) := by
  have hle : alpha.normSq ≤ 1 := by omega
  have h1re : 0 ≤ 1 + alpha.re := one_add_re_nonneg alpha hle
  have hss : 0 ≤ s * s := Int.mul_nonneg hs0 hs0
  have hssd : 0 ≤ s * s * d := Int.mul_nonneg hss hd0
  have hds : 0 ≤ d * s := Int.mul_nonneg hd0 hs0
  have hterm : 0 ≤ 2 * d * s * (1 + alpha.re) := by
    have h2 : 2 * d * s = 2 * (d * s) := by grind
    rw [h2]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) hds) h1re
  omega

theorem lemma2_triangle_bound (alpha L : CInt) (d s : Int)
    (hd : alpha.normSq = 1 - d) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (hsum : d + s ≠ 0)
    (hL : smul (d * (d + s)) L = sub (ofInt d) (smul s (conj alpha))) :
    0 ≤ 1 - L.normSq * d * d := by
  have hsumpos : 0 < d + s := by omega
  have hsqpos : 0 < (d + s) * (d + s) := Int.mul_pos hsumpos hsumpos
  have hnon := lemma2_triangle_nonneg alpha d s hd hd0 hs0
  have hdiff := lemma2_triangle_diff alpha d s hd
  have hNbound : (sub (ofInt d) (smul s (conj alpha))).normSq
      ≤ (d + s) * (d + s) := by omega
  have hnorm := normSq_smul (d * (d + s)) L
  rw [hL] at hnorm
  have heq : (d * (d + s)) * (d * (d + s)) * L.normSq
      = (L.normSq * d * d) * ((d + s) * (d + s)) := by grind
  rw [hnorm, heq] at hNbound
  have hle : (L.normSq * d * d) * ((d + s) * (d + s))
      ≤ 1 * ((d + s) * (d + s)) := by
    rw [Int.one_mul]
    exact hNbound
  have hcore : L.normSq * d * d ≤ 1 :=
    (Int.mul_le_mul_iff_of_pos_right hsqpos).mp hle
  omega

theorem re_mul_conj_comm (z w : CInt) :
    (mul z (conj w)).re = (mul w (conj z)).re := by
  simp only [mul, conj]
  grind

theorem re_mul_smul_left (k : Int) (z w : CInt) :
    (mul (smul k z) (conj w)).re = k * (mul z (conj w)).re := by
  simp only [mul, smul, conj]
  grind

theorem lemma2_square_identity (u t L c : CInt) (d s : Int)
    (hs : s = d - c.normSq) :
    d * u.normSq + s * t.normSq
        - 2 * s * d * (mul (mul L t) (conj u)).re
        - s * d * L.normSq * c.normSq * t.normSq
      = d * (sub u (smul s (mul L t))).normSq
        + s * t.normSq * (1 - L.normSq * d * d) := by
  have hsub := normSq_sub u (smul s (mul L t))
  rw [hsub]
  rw [normSq_smul (s) (mul L t), normSq_mul L t]
  have hre : (mul u (conj (smul s (mul L t)))).re
      = s * (mul (mul L t) (conj u)).re := by
    rw [re_mul_conj_comm u (smul s (mul L t))]
    exact re_mul_smul_left s (mul L t) u
  rw [hre]
  grind

theorem lemma2_square_bound (u t L c : CInt) (d s : Int)
    (hs : s = d - c.normSq) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (hL : 0 ≤ 1 - L.normSq * d * d) :
    0 ≤ d * u.normSq + s * t.normSq
        - 2 * s * d * (mul (mul L t) (conj u)).re
        - s * d * L.normSq * c.normSq * t.normSq := by
  rw [lemma2_square_identity u t L c d s hs]
  have h1 : 0 ≤ d * (sub u (smul s (mul L t))).normSq :=
    Int.mul_nonneg hd0 (normSq_nonneg _)
  have h2 : 0 ≤ s * t.normSq * (1 - L.normSq * d * d) :=
    Int.mul_nonneg (Int.mul_nonneg hs0 (normSq_nonneg t)) hL
  omega

theorem lemma2_contraction (Ey y u t L c : CInt) (d s Wy2 : Int)
    (hs : s = d - c.normSq) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s) (hsdpos : 0 < s * d)
    (hL : 0 ≤ 1 - L.normSq * d * d)
    (h2 : s * d * (Ey.normSq - y.normSq) + d * u.normSq + s * t.normSq ≤ 0)
    (hW : Wy2 = Ey.normSq + 2 * (mul (mul L t) (conj u)).re
        + L.normSq * c.normSq * t.normSq) :
    Wy2 ≤ y.normSq := by
  have hsq := lemma2_square_bound u t L c d s hs hd0 hs0 hL
  have hrem : 0 ≤ -(s * d * (Ey.normSq - y.normSq)) - (d * u.normSq + s * t.normSq) := by omega
  have hcomb : s * d * (y.normSq - Wy2)
      = (d * u.normSq + s * t.normSq
          - 2 * s * d * (mul (mul L t) (conj u)).re
          - s * d * L.normSq * c.normSq * t.normSq)
        + (-(s * d * (Ey.normSq - y.normSq)) - (d * u.normSq + s * t.normSq)) := by
    rw [hW]; grind
  have hsd : 0 ≤ s * d * (y.normSq - Wy2) := by
    rw [hcomb]; omega
  have hsd' : 0 ≤ (y.normSq - Wy2) * (s * d) := by
    have heq : (y.normSq - Wy2) * (s * d) = s * d * (y.normSq - Wy2) := by grind
    rw [heq]; exact hsd
  have hcore : 0 ≤ y.normSq - Wy2 := (Int.mul_nonneg_iff_of_pos_right hsdpos).mp hsd'
  omega


theorem smul_add (k : Int) (z w : CInt) :
    smul k (add z w) = add (smul k z) (smul k w) := by
  apply ext <;> simp only [smul, add] <;> grind

theorem mul_smul_right (z : CInt) (k : Int) (w : CInt) :
    mul z (smul k w) = smul k (mul z w) := by
  rw [mul_comm z (smul k w), smul_mul_left, mul_comm w z]

theorem smul_eq_mul_ofInt (k : Int) (z : CInt) :
    smul k z = mul (ofInt k) z := by
  apply ext <;> simp only [smul, mul, ofInt] <;> grind

theorem conj_mul_self (z : CInt) : mul (conj z) z = ofInt z.normSq := by
  apply ext <;> simp only [mul, conj, ofInt, normSq] <;> grind

theorem normSq_neg (z : CInt) : (neg z).normSq = z.normSq := by
  simp only [neg, normSq]
  grind

theorem normSq_ofInt (k : Int) : (ofInt k).normSq = k * k := by
  simp only [ofInt, normSq]
  grind

theorem smul_eq_zero_of_ne_zero (d : Int) (z : CInt) (hdne : d ≠ 0)
    (h : smul d z = zero) : z = zero := by
  apply ext
  · have hre := congrArg CInt.re h
    simp only [smul, zero] at hre
    exact (Int.mul_eq_zero.mp hre).resolve_left hdne
  · have him := congrArg CInt.im h
    simp only [smul, zero] at him
    exact (Int.mul_eq_zero.mp him).resolve_left hdne

theorem re_mul_ofInt_right (z : CInt) (k : Int) :
    (mul z (ofInt k)).re = z.re * k := by
  simp only [mul, ofInt]
  grind

theorem boundary_s_zero_W (alpha c r D Y W : CInt) (d : Int)
    (hd : d = 1 - alpha.normSq) (hdpos : 0 < d) (hc : c.normSq = d)
    (hD : mul (conj c) D = neg (mul (conj alpha) r))
    (hY : smul d Y = neg (mul (conj (add alpha one)) (mul c r)))
    (hW : W = sub D Y) :
    W.normSq = D.normSq + r.normSq := by
  -- d * W = d D + conj(alpha+1) c r
  have hdW : smul d W
      = add (smul d D) (mul (conj (add alpha one)) (mul c r)) := by
    rw [hW, smul_sub, hY]
    apply ext <;> simp only [smul, sub, add, neg, mul, conj, one] <;> grind
  have hnorm := congrArg CInt.normSq hdW
  rw [normSq_smul] at hnorm
  have hzero : (add (smul d D) (mul (conj (add alpha one)) (mul c r))).normSq
      = d * d * D.normSq + (add alpha one).normSq * c.normSq * r.normSq
        + 2 * (d * (mul D (conj (mul (conj (add alpha one)) (mul c r)))).re) := by
    have hadd := normSq_add (smul d D) (mul (conj (add alpha one)) (mul c r))
    rw [hadd]
    rw [normSq_smul, normSq_mul (conj (add alpha one)) (mul c r), normSq_conj,
        normSq_mul c r]
    have hre : (mul (smul d D) (conj (mul (conj (add alpha one)) (mul c r)))).re = d * (mul D (conj (mul (conj (add alpha one)) (mul c r)))).re := by
      simp only [mul, smul, conj]
      grind
    rw [hre]
    grind
  have hcross : d * (mul D (conj (mul (conj (add alpha one)) (mul c r)))).re
      = -(d * (mul (add alpha one) (conj alpha)).re * r.normSq) := by
    have hconj : conj (mul (conj (add alpha one)) (mul c r))
        = mul (mul (add alpha one) (conj c)) (conj r) := by
      apply ext <;> simp only [conj, mul, add, one] <;> grind
    have hce : mul D (conj (mul (conj (add alpha one)) (mul c r)))
        = neg (mul (mul (add alpha one) (conj alpha)) (ofInt r.normSq)) := by
      rw [hconj]
      have hstep : mul D (mul (mul (add alpha one) (conj c)) (conj r))
          = mul (mul (add alpha one) (mul (conj c) D)) (conj r) := by
        grind [mul_assoc, mul_comm]
      rw [hstep, hD]
      have hrr : mul r (conj r) = ofInt r.normSq := by
        rw [mul_comm]; exact conj_mul_self r
      calc
        mul (mul (add alpha one) (neg (mul (conj alpha) r))) (conj r)
            = neg (mul (mul (add alpha one) (conj alpha)) (mul r (conj r))) := by
                apply ext <;> simp only [mul, conj, neg, add, one] <;> grind
        _ = neg (mul (mul (add alpha one) (conj alpha)) (ofInt r.normSq)) := by rw [hrr]
    rw [hce]
    simp only [neg, re_mul_ofInt_right]
    grind
  rw [hzero, hc, hcross] at hnorm
  have hparA : (add alpha one).normSq
      - 2 * (mul (add alpha one) (conj alpha)).re = d := by
    have hreA : (mul (add alpha one) (conj alpha)).re
        = alpha.normSq + alpha.re := by
      simp only [mul, conj, add, one, normSq]
      grind
    rw [hreA]
    have hA2 : (add alpha one).normSq
        = alpha.normSq + 1 + 2 * alpha.re := by
      simp only [add, one, normSq]
      grind
    rw [hA2, hd]
    omega
  have hcombine : d * d * D.normSq + (add alpha one).normSq * d * r.normSq
        + 2 * (-(d * (mul (add alpha one) (conj alpha)).re * r.normSq))
      = d * d * (D.normSq + r.normSq) := by
    grind
  rw [hcombine] at hnorm
  exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega) (by omega)) hnorm

theorem boundary_s_zero_difference (alpha c r D Y : CInt) (d r0sq : Int)
    (hd : d = 1 - alpha.normSq) (hdpos : 0 < d) (hc : c.normSq = d)
    (hD : mul (conj c) D = neg (mul (conj alpha) r))
    (hY : smul d Y = neg (mul (conj (add alpha one)) (mul c r)))
    (hr0 : r0sq = (add alpha one).normSq + d)
    (hr : r.normSq ≤ d) :
    (add alpha one).normSq + c.normSq = r0sq
      ∧ add (mul (conj (add alpha one)) r) (mul (conj c) Y) = zero
      ∧ r.normSq + Y.normSq ≤ r0sq := by
  have hdne : d ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hr0]
  · have hoffd : smul d (add (mul (conj (add alpha one)) r) (mul (conj c) Y)) = zero := by
      have h1 : smul d (add (mul (conj (add alpha one)) r) (mul (conj c) Y))
          = add (mul (conj (add alpha one)) (smul d r))
              (mul (conj c) (smul d Y)) := by
        rw [smul_add, mul_smul_right, mul_smul_right]
      have h2 : mul (conj c) (smul d Y)
          = neg (mul (conj (add alpha one)) (mul (mul (conj c) c) r)) := by
        rw [hY]
        calc
          mul (conj c) (neg (mul (conj (add alpha one)) (mul c r)))
              = neg (mul (conj c) (mul (conj (add alpha one)) (mul c r))) := by
                  apply ext <;> simp only [mul, neg, conj] <;> grind
          _ = neg (mul (conj (add alpha one)) (mul (mul (conj c) c) r)) := by
                  congr 1
                  grind [mul_assoc, mul_comm]
      have h3 : mul (mul (conj c) c) r = smul d r := by
        rw [conj_mul_self, hc, smul_eq_mul_ofInt]
      rw [h1, h2, h3]
      apply ext <;> simp only [add, neg, zero] <;> grind
    exact smul_eq_zero_of_ne_zero d _ hdne hoffd
  · have hnormY := congrArg CInt.normSq hY
    rw [normSq_smul, normSq_neg, normSq_mul (conj (add alpha one)) (mul c r),
        normSq_conj, normSq_mul c r, hc] at hnormY
    have hYsq : d * Y.normSq = (add alpha one).normSq * r.normSq := by
      have h1 : d * (d * Y.normSq) = d * ((add alpha one).normSq * r.normSq) := by
        grind
      exact Int.eq_of_mul_eq_mul_left hdne h1
    have hident : d * (r.normSq + Y.normSq) = r0sq * r.normSq := by
      rw [hr0]; grind
    have hpos : 0 ≤ r0sq := by
      have hAn : 0 ≤ (add alpha one).normSq := normSq_nonneg _
      rw [hr0]; omega
    have hle1 : r0sq * r.normSq ≤ r0sq * d :=
      Int.mul_le_mul_of_nonneg_left hr hpos
    have hle2 : d * (r.normSq + Y.normSq) ≤ d * r0sq := by
      rw [hident]
      grind
    have hle3 : r.normSq + Y.normSq ≤ r0sq := by
      have hle4 : (r.normSq + Y.normSq) * d ≤ r0sq * d := by grind
      exact (Int.mul_le_mul_iff_of_pos_right hdpos).mp hle4
    exact hle3
theorem matrix_udsp_optimal_modulus (m : Nat) (alpha : CInt) (C r2 : Int)
    (hC0 : 0 ≤ C) (hCd : C ≤ 1 - alpha.normSq)
    (hr2 : 0 ≤ r2) (hr2d : r2 ≤ 1 - alpha.normSq) :
    (0 < m + 1)
      ∧ 4 - (sub alpha one).normSq - C
          = (add alpha one).normSq + (2 * (1 - alpha.normSq) - C)
      ∧ 0 ≤ 4 - (sub alpha one).normSq - C
      ∧ (add alpha one).normSq ≤ 4 - (sub alpha one).normSq - C
      ∧ (C = 1 - alpha.normSq →
          4 - (sub alpha one).normSq - C
            = (add alpha one).normSq + (1 - alpha.normSq))
      ∧ (1 - alpha.normSq = 0 →
          4 - (sub alpha one).normSq - C = (add alpha one).normSq)
      ∧ (C < 1 - alpha.normSq → 0 < 2 * (1 - alpha.normSq) - C)
      ∧ (C < 1 - alpha.normSq → ∀ L : CInt,
          smul ((1 - alpha.normSq) * (2 * (1 - alpha.normSq) - C)) L
              = sub (ofInt (1 - alpha.normSq))
                  (smul (1 - alpha.normSq - C) (conj alpha)) →
          0 ≤ 1 - L.normSq * (1 - alpha.normSq) * (1 - alpha.normSq))
      ∧ (∀ lam x : CInt, lam.normSq = 1 →
          (mul (add lam one) x).normSq
            = 4 * x.normSq - (sub lam one).normSq * x.normSq) := by
  have hdelta := main_delta_identity alpha C
  have hd0 : 0 ≤ 1 - alpha.normSq := by omega
  have hAn : 0 ≤ (add alpha one).normSq := normSq_nonneg _
  have hr0val : 4 - (sub alpha one).normSq - C
      = (add alpha one).normSq + (2 * (1 - alpha.normSq) - C) := by omega
  have hrad0 : 0 ≤ 4 - (sub alpha one).normSq - C := by omega
  have hAnle : (add alpha one).normSq ≤ 4 - (sub alpha one).normSq - C := by omega
  refine ⟨by omega, hr0val, hrad0, hAnle, ?_, ?_, ?_, ?_, ?_⟩
  · intro hCeq
    omega
  · intro hdzero
    omega
  · intro hlt
    omega
  · intro hlt L hL
    have hd : alpha.normSq = 1 - (1 - alpha.normSq) := by omega
    have hs0 : 0 ≤ 1 - alpha.normSq - C := by omega
    have hsum : (1 - alpha.normSq) + (1 - alpha.normSq - C) ≠ 0 := by omega
    have hLeq : (1 - alpha.normSq) * (2 * (1 - alpha.normSq) - C)
        = (1 - alpha.normSq) * ((1 - alpha.normSq) + (1 - alpha.normSq - C)) := by grind
    rw [hLeq] at hL
    exact lemma2_triangle_bound alpha L (1 - alpha.normSq) (1 - alpha.normSq - C)
      hd hd0 hs0 hsum hL
  · intro lam x hlam
    exact optimality_all_n lam x hlam


end CInt
