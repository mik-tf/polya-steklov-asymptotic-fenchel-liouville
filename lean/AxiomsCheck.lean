/-
  AxiomsCheck.lean: Independent axiom audit for all main theorems of SteklovPolya.
  Must display ONLY standard Lean axioms (propext, Classical.choice, Quot.sound)
  with ZERO sorryAx and ZERO Lean.ofReduceBool / Lean.trustCompiler.
-/
import SteklovPolya

#print axioms SteklovPolya.ball_interior_all_sigma_nat
#print axioms SteklovPolya.ball_interior_strict_d_ge_4_nat
#print axioms SteklovPolya.ball_interior_d3_eq_nat
#print axioms SteklovPolya.ball_exterior_all_sigma_nat
#print axioms SteklovPolya.ball_exterior_d3_eq_nat
#print axioms SteklovPolya.ball_exterior_strict_d_ge_4_nat
#print axioms SteklovPolya.ball_interior_lower_eq
#print axioms SteklovPolya.ball_interior_upper_eq
#print axioms SteklovPolya.ball_fenchel_equality
#print axioms SteklovPolya.ball_d3_lower_zero
#print axioms SteklovPolya.ball_d3_exterior_upper_zero
#print axioms SteklovPolya.ball_d_ge_4_interior_lower_pos
#print axioms SteklovPolya.ball_d_ge_4_exterior_upper_neg
#print axioms SteklovPolya.disk_d2_polya_failure
#print axioms SteklovPolya.fenchel_convex_enclosure
#print axioms SteklovPolya.fenchel_convex_d_ge_4_interior_pos
#print axioms SteklovPolya.fenchel_convex_d_ge_4_exterior_neg
#print axioms SteklovPolya.fenchel_d3_nonball_strict
#print axioms SteklovPolya.rank1_shape_operator_excluded
#print axioms SteklovPolya.nonconvex_curvature_threshold
#print axioms SteklovPolya.d3_nonconvex_threshold_obstruction
#print axioms SteklovPolya.peanut_4d_eps07_k1_exact
#print axioms SteklovPolya.peanut_4d_eps07_H_exact
#print axioms SteklovPolya.peanut_4d_eps10_waist_exact
#print axioms SteklovPolya.steklov_polya_master_convex
#print axioms SteklovPolya.steklov_polya_master_nonconvex
#print axioms SteklovPolya.steklov_polya_master_exterior
#print axioms SteklovPolya.concrete_ball_4d_consistency
