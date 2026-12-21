/-
  SteklovPolya/CurvatureDuality.lean
  Algebraic core of Fenchel-Liouville Curvature Duality (Theorems 1-4):
  1. Convex dimensional enclosures and strict positivity for all d >= 4 (n >= 3)
     and exterior strict negativity for all d >= 4;
  2. d = 3 non-ball strictness under Fenchel rigidity (J < C_2);
  3. d = 3 rank-1 shape-operator exclusion (exact torsion algebra for S = diag(k1, 0));
  4. Non-convex curvature-ratio criterion (n - 1) * I_H > I_Phi => C_2 - J > 0;
  5. d = 3 structural obstruction proving the global curvature-only threshold is vacuous
     for non-convex bodies in d = 3;
  6. Exact rational 4D peanut waist curvatures (eps = 7/10: k1 = -580/169 < 0, H = -20/169 < 0;
     eps = 1: k1 = -10 < 0, H = -2 < 0).
-/
import SteklovPolya.OrderedField

namespace SteklovPolya

section GeneralField

variable {R : Type} [OrderedField R]

/-- Convex Fenchel-Liouville two-sided enclosure:
    With alpha > 0 (representing n * omega_n / (2 * (2*pi)^n)), I_H > 0,
    C_2 = (n - 1) * alpha * I_H, and Fenchel-Liouville bound 0 <= J <= alpha * I_H:
    (n - 2) * alpha * I_H <= C_2 - J  and  C_2 + J <= n * alpha * I_H. -/
theorem fenchel_convex_enclosure (n : Nat) (hn : 2 ≤ n)
    (alpha I_H J : R) (hJ : J ≤ alpha * I_H) :
    ofNatF (n - 2) * (alpha * I_H) ≤ ofNatF (n - 1) * (alpha * I_H) - J ∧
    ofNatF (n - 1) * (alpha * I_H) + J ≤ ofNatF n * (alpha * I_H) := by
  constructor
  · have h1 : ofNatF (R := R) (n - 1) * (alpha * I_H) - alpha * I_H ≤
              ofNatF (n - 1) * (alpha * I_H) - J :=
      sub_le_sub_left hJ _
    have hcoeff : ofNatF (R := R) (n - 1) * (alpha * I_H) - alpha * I_H =
                  ofNatF (n - 2) * (alpha * I_H) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, ofNatF_succ, right_distrib, OrderedField.one_mul, add_sub_cancel]
    rw [hcoeff] at h1
    exact h1
  · have h2 := OrderedField.add_le_add_left J (alpha * I_H) (ofNatF (n - 1) * (alpha * I_H)) hJ
    have hcoeff : ofNatF (R := R) (n - 1) * (alpha * I_H) + alpha * I_H =
                  ofNatF n * (alpha * I_H) := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [ofNatF_succ, right_distrib, OrderedField.one_mul]
    rw [hcoeff] at h2
    exact h2

/-- For every d >= 4 (n >= 3) and convex domain (alpha > 0, I_H > 0, J <= alpha * I_H),
    the interior second-term lower bound C_2 - J is STRICTLY POSITIVE. -/
theorem fenchel_convex_d_ge_4_interior_pos (n : Nat) (hn : 3 ≤ n)
    (alpha I_H J : R) (ha : (0 : R) < alpha) (hH : (0 : R) < I_H)
    (hJ : J ≤ alpha * I_H) :
    (0 : R) < ofNatF (n - 1) * (alpha * I_H) - J := by
  have hlow := (fenchel_convex_enclosure n (by omega) alpha I_H J hJ).1
  have hpos : (0 : R) < ofNatF (n - 2) * (alpha * I_H) :=
    mul_pos (ofNatF_pos (by omega)) (mul_pos ha hH)
  exact lt_of_lt_of_le hpos hlow

/-- For every d >= 4 (n >= 3) and convex domain, the exterior second-term upper bound
    -C_2 + J is STRICTLY NEGATIVE. -/
theorem fenchel_convex_d_ge_4_exterior_neg (n : Nat) (hn : 3 ≤ n)
    (alpha I_H J : R) (ha : (0 : R) < alpha) (hH : (0 : R) < I_H)
    (hJ : J ≤ alpha * I_H) :
    -(ofNatF (n - 1) * (alpha * I_H)) + J < (0 : R) := by
  have hpos := fenchel_convex_d_ge_4_interior_pos n hn alpha I_H J ha hH hJ
  have hneg := neg_lt_zero_of_pos hpos
  rw [sub_eq_add_neg, neg_add, neg_neg] at hneg
  exact hneg

/-- For d = 3 (n = 2): strict Fenchel rigidity J < C_2 implies BOTH interior lower bound > 0
    and exterior upper bound < 0. -/
theorem fenchel_d3_nonball_strict {C2 J : R} (hstrict : J < C2) :
    (0 : R) < C2 - J ∧ (-C2) + J < (0 : R) := by
  have hpos : (0 : R) < C2 - J := sub_pos_of_lt hstrict
  have hneg : (-C2) + J < (0 : R) := by
    have h := neg_lt_zero_of_pos hpos
    rw [sub_eq_add_neg, neg_add, neg_neg] at h
    exact h
  exact ⟨hpos, hneg⟩

/-- Algebraic core of d = 3 umbilic rigidity (rank-1 exclusion):
    At a point x on a convex surface where S_x = diag(k1, 0) with k1 > 0,
    choosing xi = (1, 1) yields II(xi, xi) = k1 and det(xi, S_x xi) = -k1,
    so the torsion invariant II(xi, xi)^2 * det(xi, S_x xi) = -k1^3 != 0,
    contradicting planar geodesics (F(x, xi) = 0). -/
theorem rank1_shape_operator_excluded {k1 : R} (hk1 : (0 : R) < k1) :
    let xi1 : R := 1
    let xi2 : R := 1
    let sxi1 : R := k1 * xi1
    let sxi2 : R := 0 * xi2
    let II : R := xi1 * sxi1 + xi2 * sxi2
    let wedge : R := xi1 * sxi2 - xi2 * sxi1
    (II * II) * wedge ≠ (0 : R) := by
  dsimp only
  rw [mul_one, zero_mul, OrderedField.one_mul, OrderedField.one_mul, add_zero,
      sub_eq_add_neg, OrderedField.zero_add, mul_neg]
  have hpos : (0 : R) < (k1 * k1) * k1 := mul_pos (mul_pos hk1 hk1) hk1
  exact ne_zero_of_neg (neg_lt_zero_of_pos hpos)

/-- Theorem 3 algebraic criterion (Non-convex curvature threshold):
    If J <= alpha * I_Phi and (n - 1) * I_H > I_Phi with alpha > 0,
    then C_2 - J = (n - 1) * alpha * I_H - J > 0 strictly. -/
theorem nonconvex_curvature_threshold (n : Nat) (alpha I_H I_Phi J : R)
    (ha : (0 : R) < alpha)
    (hJ : J ≤ alpha * I_Phi)
    (hratio : I_Phi < ofNatF (n - 1) * I_H) :
    (0 : R) < ofNatF (n - 1) * (alpha * I_H) - J := by
  have h1 : alpha * I_Phi < alpha * (ofNatF (n - 1) * I_H) :=
    mul_lt_mul_of_pos_left hratio ha
  have h2 : alpha * (ofNatF (n - 1) * I_H) = ofNatF (n - 1) * (alpha * I_H) :=
    mul_left_comm alpha (ofNatF (n - 1)) I_H
  rw [h2] at h1
  exact sub_pos_of_lt (lt_of_le_of_lt hJ h1)

/-- Structural obstruction in d = 3 (n = 2):
    Because the pointwise triangle inequality gives I_Phi >= I_H for every smooth surface
    (strictly for every non-convex surface), the global curvature-only threshold
    (n - 1) * I_H > I_Phi can NEVER hold when n = 2 and I_H <= I_Phi. -/
theorem d3_nonconvex_threshold_obstruction {I_H I_Phi : R} (htri : I_H ≤ I_Phi) :
    ¬ (I_Phi < ofNatF (2 - 1) * I_H) := by
  change ¬ (I_Phi < ofNatF 1 * I_H)
  rw [ofNatF_one, OrderedField.one_mul]
  intro hlt
  exact not_le_of_lt hlt htri

end GeneralField

/-! ### Exact rational verification of 4D peanut waist curvatures (non-convex AND non-mean-convex) -/

section PeanutWaistExact

/-- Exact waist principal curvature kappa_1(pi/2) = (1 - 7*eps/2) / (1 - eps/2)^2 for eps = 7/10:
    equals -580/169 < 0 (strictly non-convex). -/
theorem peanut_4d_eps07_k1_exact :
    let eps : ExactRat.Q := ExactRat.mkQ 7 10 (by decide)
    let half : ExactRat.Q := ExactRat.mkQ 1 2 (by decide)
    let r0 : ExactRat.Q := (1 : ExactRat.Q) - half * eps
    let rpp0 : ExactRat.Q := ExactRat.ofInt 3 * eps
    let k1 : ExactRat.Q := (r0 - rpp0) / (r0 * r0)
    k1 = ExactRat.mkQ (-580) 169 (by decide) ∧ k1 < (0 : ExactRat.Q) := by
  dsimp only
  have heq :
      ((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide) -
        ExactRat.ofInt 3 * ExactRat.mkQ 7 10 (by decide)) /
      (((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide)) *
       ((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide))) =
      ExactRat.mkQ (-580) 169 (by decide) := by
    apply Quotient.sound
    change ExactRat.eqv _ _
    unfold ExactRat.eqv ExactRat.addRaw ExactRat.negRaw ExactRat.mulRaw ExactRat.invRaw
    decide
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨?_, ?_⟩
  · change ExactRat.leRaw ⟨-580, 169, _⟩ ⟨0, 1, _⟩; unfold ExactRat.leRaw; decide
  · change ¬ ExactRat.leRaw ⟨0, 1, _⟩ ⟨-580, 169, _⟩; unfold ExactRat.leRaw; decide

/-- Exact waist mean curvature H(pi/2) = (k1 + 2*k2)/3 derived directly from eps = 7/10
    and r0 = 1 - eps/2: k2 = 1/r0 = 20/13 and H(pi/2) = -20/169 < 0 (not even mean-convex). -/
theorem peanut_4d_eps07_H_exact :
    let eps : ExactRat.Q := ExactRat.mkQ 7 10 (by decide)
    let half : ExactRat.Q := ExactRat.mkQ 1 2 (by decide)
    let r0 : ExactRat.Q := (1 : ExactRat.Q) - half * eps
    let rpp0 : ExactRat.Q := ExactRat.ofInt 3 * eps
    let k1 : ExactRat.Q := (r0 - rpp0) / (r0 * r0)
    let k2 : ExactRat.Q := (1 : ExactRat.Q) / r0
    let H : ExactRat.Q := (k1 + ExactRat.ofInt 2 * k2) / ExactRat.ofInt 3
    k2 = ExactRat.mkQ 20 13 (by decide) ∧
    H = ExactRat.mkQ (-20) 169 (by decide) ∧ H < (0 : ExactRat.Q) := by
  dsimp only
  have hk2 :
      (1 : ExactRat.Q) / ((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide)) =
      ExactRat.mkQ 20 13 (by decide) := by
    apply Quotient.sound
    change ExactRat.eqv _ _
    unfold ExactRat.eqv ExactRat.addRaw ExactRat.negRaw ExactRat.mulRaw ExactRat.invRaw
    decide
  have hk1 :
      ((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide) -
        ExactRat.ofInt 3 * ExactRat.mkQ 7 10 (by decide)) /
      (((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide)) *
       ((1 : ExactRat.Q) - ExactRat.mkQ 1 2 (by decide) * ExactRat.mkQ 7 10 (by decide))) =
      ExactRat.mkQ (-580) 169 (by decide) :=
    peanut_4d_eps07_k1_exact.1
  have hH :
      (ExactRat.mkQ (-580) 169 (by decide) + ExactRat.ofInt 2 * ExactRat.mkQ 20 13 (by decide)) /
      ExactRat.ofInt 3 = ExactRat.mkQ (-20) 169 (by decide) := by
    apply Quotient.sound
    change ExactRat.eqv _ _
    unfold ExactRat.eqv ExactRat.addRaw ExactRat.mulRaw ExactRat.invRaw
    decide
  rw [hk1, hk2]
  refine ⟨rfl, hH, ?_⟩
  rw [hH]
  refine ⟨?_, ?_⟩
  · change ExactRat.leRaw ⟨-20, 169, _⟩ ⟨0, 1, _⟩; unfold ExactRat.leRaw; decide
  · change ¬ ExactRat.leRaw ⟨0, 1, _⟩ ⟨-20, 169, _⟩; unfold ExactRat.leRaw; decide

/-- Exact waist curvatures for eps = 1: k1(pi/2) = -10 < 0 and H(pi/2) = -2 < 0. -/
theorem peanut_4d_eps10_waist_exact :
    let r0 : ExactRat.Q := ExactRat.mkQ 1 2 (by decide)
    let k1 : ExactRat.Q := (r0 - ExactRat.ofInt 3) / (r0 * r0)
    let k2 : ExactRat.Q := (1 : ExactRat.Q) / r0
    let H : ExactRat.Q := (k1 + ExactRat.ofInt 2 * k2) / ExactRat.ofInt 3
    k1 = ExactRat.ofInt (-10) ∧ H = ExactRat.ofInt (-2) := by
  dsimp only
  constructor <;> (
    apply Quotient.sound
    change ExactRat.eqv _ _
    unfold ExactRat.eqv ExactRat.addRaw ExactRat.negRaw ExactRat.mulRaw ExactRat.invRaw
    decide)

end PeanutWaistExact

end SteklovPolya
