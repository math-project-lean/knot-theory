import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeThresholdEnlargement
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Choose a rational reference first, then one integer cone for its entire
real interval. This uses the supplied compatible denominator enlargement.
These are arithmetic suppliers; no analytic conclusion is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open SingularAnalysis SingularAnalysis.FixedConeParameterChoice

/-- The supplied enlarged denominator can exceed any real threshold while its
compatible integer is nonnegative for a positive rational parameter. -/
theorem positive_rational_compatible_cone_above (q : ℚ) (hq : 0 < (q : ℝ))
    (threshold : ℝ) :
    ∃ n ell : ℕ, 0 < n ∧ threshold < (n : ℝ) ∧ (n : ℝ) * (q : ℝ) = (ell : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt threshold
  let n := enlargedNu 0 q N
  have hn : 0 < n := enlargedNu_pos 0 q N
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m,hm⟩ := enlargedNu_compatible 0 q N
  change (n : ℝ) * (q : ℝ) = (m : ℝ) at hm
  have hmR : (0 : ℝ) ≤ m := by rw [← hm]; exact (mul_pos hnR hq).le
  have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast hmR
  have hmcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
  refine ⟨n,m.toNat,hn,hN.trans ?_,hm.trans hmcast.symm⟩
  exact_mod_cast threshold_lt_enlargedNu 0 q N

/-- One fixed integer cone and one compatible rational reference lie inside
the requested real interval. The cone clears both an arbitrary threshold and
the actual whole-interval root gap. It does not depend on the target omega. -/
theorem compatible_cone_for_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1 / 2) (threshold : ℝ) :
    ∃ (q : ℚ) (n ell : ℕ), (q : ℝ) ∈ Ioo a b ∧ n ≠ 0 ∧
      threshold < (n : ℝ) ∧ (n : ℝ) * (q : ℝ) = (ell : ℝ) ∧
      1 < (n : ℝ) * boundaryGap a b := by
  obtain ⟨q,hqa,hqb⟩ := exists_rat_btwn hab
  have hgap := boundaryGap_pos ha hb
  obtain ⟨n,ell,hn,hnT,he⟩ := positive_rational_compatible_cone_above q (ha.trans hqa)
    (max threshold (1 / boundaryGap a b))
  refine ⟨q,n,ell,⟨hqa,hqb⟩,Nat.ne_of_gt hn,(le_max_left _ _).trans_lt hnT,he,?_⟩
  exact (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hnT)

end KnotHolonomy.Dots.Development.FixedConeBridge
