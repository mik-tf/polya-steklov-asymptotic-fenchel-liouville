/-
  SteklovPolya/BallAsymptotics.lean
  Exact all-dimension Steklov ball counting identities, sharp two-sided enclosures
  [n(n-2)/n!, n^2/n!] (interior) and [-n^2/n!, -n(n-2)/n!] (exterior),
  all-sigma ball Polya theorems for all d >= 3 (n = d - 1 >= 2),
  d = 3 exterior equality vs d >= 4 strictness, and d = 2 disk failure witness.
-/
import SteklovPolya.OrderedField

namespace SteklovPolya

/-- Factorial on Nat. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos : ∀ n : Nat, 0 < natFact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

/-- Rising product prod_{j=1}^{k} (m + j), so prodInt m (n - 1) = prod_{j=1}^{n-1} (m + j). -/
def prodInt (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodInt m k * (m + (k + 1))

/-- Falling product prod_{j=0}^{k-1} (m - j), so prodExt m (n - 1) = prod_{j=0}^{n-2} (m - j). -/
def prodExt (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodExt m k * (m - k)

/-- Every factor in prodInt m k is >= m + 1, so prodInt m k >= (m + 1)^k. -/
theorem prodInt_ge_pow (m : Nat) : ∀ k : Nat, (m + 1) ^ k ≤ prodInt m k
  | 0 => by simp [prodInt]
  | k + 1 => by
    rw [Nat.pow_succ, prodInt]
    exact Nat.mul_le_mul (prodInt_ge_pow m k) (by omega)

theorem prodInt_pos (m : Nat) : ∀ k : Nat, 0 < prodInt m k
  | 0 => by simp [prodInt]
  | k + 1 => Nat.mul_pos (prodInt_pos m k) (by omega)

/-- For k >= 2, prodInt m k is strictly larger than (m + 1)^k because m + k >= m + 2 > m + 1. -/
theorem prodInt_gt_pow (m : Nat) {k : Nat} (hk : 2 ≤ k) : (m + 1) ^ k < prodInt m k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Nat.pow_succ, prodInt]
    have h1 : (m + 1) ^ k' ≤ prodInt m k' := prodInt_ge_pow m k'
    have h2 : 0 < (m + 1) ^ k' := Nat.pow_pos (Nat.succ_pos m)
    have h3 : m + 1 < m + (k' + 1) := by omega
    have h4 : (m + 1) ^ k' * (m + 1) < (m + 1) ^ k' * (m + (k' + 1)) :=
      Nat.mul_lt_mul_of_pos_left h3 h2
    have h5 : (m + 1) ^ k' * (m + (k' + 1)) ≤ prodInt m k' * (m + (k' + 1)) :=
      Nat.mul_le_mul_right _ h1
    exact Nat.lt_of_lt_of_le h4 h5

/-- Exact all-sigma interior ball Steklov Polya in Nat form (scaled by n!):
    For all n >= 2 (d = n + 1 >= 3) and all m : Nat,
    n! * N_St(B^{n+1}, m) = (2m + n) * prod_{j=1}^{n-1} (m + j) >= 2 * (m + 1)^n.
    Since sigma < m + 1 for m = floor(sigma), this gives N_St(B^d, sigma) > W_St(B^d, sigma)
    for EVERY sigma >= 0 and EVERY d >= 3! -/
theorem ball_interior_all_sigma_nat (m n : Nat) (hn : 2 ≤ n) :
    2 * (m + 1) ^ n ≤ (2 * m + n) * prodInt m (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
    have h1 : 2 * (m + 1) ≤ 2 * m + (k + 1) := by omega
    have h2 : (m + 1) ^ k ≤ prodInt m k := prodInt_ge_pow m k
    exact Nat.mul_le_mul h1 h2

/-- Strict all-sigma interior ball inequality for all d >= 4 (n >= 3). -/
theorem ball_interior_strict_d_ge_4_nat (m n : Nat) (hn : 3 ≤ n) :
    2 * (m + 1) ^ n < (2 * m + n) * prodInt m (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
    have h1 : 2 * (m + 1) < 2 * m + (k + 1) := by omega
    have h2 : (m + 1) ^ k ≤ prodInt m k := prodInt_ge_pow m k
    have hpos : 0 < (m + 1) ^ k := Nat.pow_pos (Nat.succ_pos m)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hpos)
      (Nat.mul_le_mul_left (2 * m + (k + 1)) h2)

/-- Exact d = 3 (n = 2) interior ball identity: 2 * (m + 1)^2 = (2m + 2) * (m + 1). -/
theorem ball_interior_d3_eq_nat (m : Nat) :
    (2 * m + 2) * prodInt m 1 = 2 * (m + 1) ^ 2 := by
  simp only [prodInt, Nat.one_mul, Nat.pow_succ, Nat.pow_zero]
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.mul_assoc]

/-- Every factor in prodExt m k is <= m, so prodExt m k <= m^k. -/
theorem prodExt_le_pow (m : Nat) : ∀ k : Nat, prodExt m k ≤ m ^ k
  | 0 => by simp [prodExt]
  | k + 1 => by
    rw [Nat.pow_succ, prodExt]
    exact Nat.mul_le_mul (prodExt_le_pow m k) (Nat.sub_le m k)

/-- Exact all-sigma exterior ball Steklov Polya in Nat form (scaled by n!):
    For all n >= 2 (d = n + 1 >= 3) and all m >= n - 1,
    n! * N_St^ext(B^{n+1}, m) = (2m + 2 - n) * prod_{j=0}^{n-2} (m - j) <= 2 * m^n. -/
theorem ball_exterior_all_sigma_nat (m n : Nat) (hn : 2 ≤ n) :
    (2 * m + 2 - n) * prodExt m (n - 1) ≤ 2 * m ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : m ^ (k + 1) = m * m ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
    have h1 : 2 * m + 2 - (k + 1) ≤ 2 * m := by omega
    have h2 : prodExt m k ≤ m ^ k := prodExt_le_pow m k
    exact Nat.mul_le_mul h1 h2

/-- Exact d = 3 (n = 2) exterior ball equality at every integer m:
    N_St^ext(B^3, m) = m^2 = W_St(B^3, m) (proving strict inequality fails on B^3!). -/
theorem ball_exterior_d3_eq_nat (m : Nat) :
    (2 * m + 2 - 2) * prodExt m 1 = 2 * m ^ 2 := by
  simp only [prodExt, Nat.one_mul, Nat.sub_zero, Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_zero]
  rw [Nat.mul_assoc]

/-- Strict all-sigma exterior ball inequality for all d >= 4 (n >= 3) and m >= 1. -/
theorem ball_exterior_strict_d_ge_4_nat (m n : Nat) (hn : 3 ≤ n) (hm : 1 ≤ m) :
    (2 * m + 2 - n) * prodExt m (n - 1) < 2 * m ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : m ^ (k + 1) = m * m ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
    have h1 : 2 * m + 2 - (k + 1) < 2 * m := by omega
    have h2 : prodExt m k ≤ m ^ k := prodExt_le_pow m k
    have hpos : 0 < m ^ k := Nat.pow_pos hm
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2 * m + 2 - (k + 1)) h2)
      (Nat.mul_lt_mul_of_pos_right h1 hpos)

section OrderedFieldBalls

variable {R : Type} [OrderedField R]

/-- Ball second-term constant C_2(B^{n+1}) = n(n - 1) / n!. -/
def ballC2 (R : Type) [OrderedField R] (n : Nat) : R :=
  ofNatF (n * (n - 1)) / ofNatF (natFact n)

/-- Ball periodic-geodesic oscillation amplitude J(S^n) = n / n!. -/
def ballJ (R : Type) [OrderedField R] (n : Nat) : R :=
  ofNatF n / ofNatF (natFact n)

/-- Ball interior lower bound C_2 - J = n(n - 2) / n!. -/
theorem ball_interior_lower_eq (n : Nat) (hn : 2 ≤ n) :
    ballC2 R n - ballJ R n = ofNatF (n * (n - 2)) / ofNatF (natFact n) := by
  unfold ballC2 ballJ
  rw [div_sub_div_same]
  have hnat : n * (n - 2) = n * (n - 1) - n := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have hle : n ≤ n * (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
  rw [hnat, ofNatF_sub hle]

/-- Ball interior upper bound C_2 + J = n^2 / n!. -/
theorem ball_interior_upper_eq (n : Nat) (hn : 2 ≤ n) :
    ballC2 R n + ballJ R n = ofNatF (n * n) / ofNatF (natFact n) := by
  unfold ballC2 ballJ
  rw [div_add_div_same]
  have hnat : n * (n - 1) + n = n * n := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
  rw [← ofNatF_add, hnat]

/-- Exact Fenchel-Liouville equality on round spheres: (n - 1) * J(S^n) = C_2(B^{n+1}). -/
theorem ball_fenchel_equality (n : Nat) :
    ofNatF (n - 1) * ballJ R n = ballC2 R n := by
  unfold ballJ ballC2
  rw [div_eq_mul_inv, div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, Nat.mul_comm (n - 1) n]

/-- For d = 3 (n = 2): C_2(B^3) - J(S^2) = 0 and -C_2(B^3) + J(S^2) = 0. -/
theorem ball_d3_lower_zero : ballC2 R 2 - ballJ R 2 = 0 := by
  rw [ball_interior_lower_eq 2 (by decide)]
  change ofNatF 0 / ofNatF (natFact 2) = 0
  rw [ofNatF_zero, div_eq_mul_inv, zero_mul]

theorem ball_d3_exterior_upper_zero : -(ballC2 R 2) + ballJ R 2 = 0 := by
  have h := ball_d3_lower_zero (R := R)
  have hneg := congrArg (fun x => -x) h
  rw [sub_eq_add_neg, neg_add, neg_neg, neg_zero] at hneg
  exact hneg

/-- For all d >= 4 (n >= 3): interior lower bound C_2(B^d) - J(S^{d-1}) > 0 strictly. -/
theorem ball_d_ge_4_interior_lower_pos (n : Nat) (hn : 3 ≤ n) :
    (0 : R) < ballC2 R n - ballJ R n := by
  rw [ball_interior_lower_eq n (by omega)]
  have hnum : 0 < n * (n - 2) := Nat.mul_pos (by omega) (by omega)
  exact div_pos (ofNatF_pos hnum) (ofNatF_pos (natFact_pos n))

/-- For all d >= 4 (n >= 3): exterior upper bound -C_2(B^d) + J(S^{d-1}) < 0 strictly. -/
theorem ball_d_ge_4_exterior_upper_neg (n : Nat) (hn : 3 ≤ n) :
    -(ballC2 R n) + ballJ R n < (0 : R) := by
  have hpos := ball_d_ge_4_interior_lower_pos (R := R) n hn
  have hneg := neg_lt_zero_of_pos hpos
  rw [sub_eq_add_neg, neg_add, neg_neg] at hneg
  exact hneg

/-- Sharpness of d >= 3: in d = 2 (unit disk B^2), at sigma = m + 3/4,
    N_St(B^2, sigma) = 2m + 1 < 2m + 3/2 = 2 * sigma = W_St(B^2, sigma) for EVERY m : Nat. -/
theorem disk_d2_polya_failure (m : Nat) :
    ofNatF (R := R) (2 * m + 1) <
      ofNatF 2 * (ofNatF m + ofNatF 3 / ofNatF 4) := by
  have h4 : (0 : R) < ofNatF 4 := ofNatF_pos (by decide)
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h4ne : ofNatF (R := R) 4 ≠ 0 := ne_zero_of_pos h4
  have hterm1 : (ofNatF (R := R) 2 * ofNatF m) * ofNatF 4 = ofNatF (8 * m) := by
    rw [OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF m) (ofNatF 4),
        ← OrderedField.mul_assoc, ← ofNatF_mul, ← ofNatF_mul]
  have hterm2 : (ofNatF (R := R) 2 * (ofNatF 3 / ofNatF 4)) * ofNatF 4 = ofNatF 6 := by
    rw [div_eq_mul_inv, OrderedField.mul_assoc (ofNatF 2),
        OrderedField.mul_assoc (ofNatF 3),
        OrderedField.mul_comm (OrderedField.inv (ofNatF 4)) (ofNatF 4),
        OrderedField.mul_inv_cancel (ofNatF 4) h4ne, mul_one, ← ofNatF_mul]
  have hstep : ofNatF (R := R) 2 * (ofNatF m + ofNatF 3 / ofNatF 4) * ofNatF 4 =
      ofNatF (8 * m + 6) := by
    rw [OrderedField.left_distrib, right_distrib, hterm1, hterm2, ← ofNatF_add]
  have hlhs : ofNatF (R := R) (2 * m + 1) * ofNatF 4 = ofNatF (8 * m + 4) := by
    rw [← ofNatF_mul]
    have hnat : (2 * m + 1) * 4 = 8 * m + 4 := by omega
    rw [hnat]
  have hdiff : ofNatF (R := R) (8 * m + 4) < ofNatF (8 * m + 6) := by
    have h0 := add_lt_add_left h2 (ofNatF (R := R) (8 * m + 4))
    rw [add_zero, ← ofNatF_add] at h0
    exact h0
  rw [← hlhs, ← hstep] at hdiff
  have hinv := inv_pos h4
  have hmul := mul_lt_mul_of_pos_right hdiff hinv
  rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
      OrderedField.mul_inv_cancel (ofNatF 4) h4ne, mul_one, mul_one] at hmul
  exact hmul

end OrderedFieldBalls

end SteklovPolya
