import KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction

/-!
The original positive integral cover and 0 < omega < 1/2 already give
nu > 2. The generator's literal normal rotation then has no nonzero fixed
vector. Only this one real vector calculation is needed for the actual
continuous time lift at an axis point; there is no tensor character
classification or new large-order input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261031.ActualDeckNormalFixed
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeOrbifoldDeckDifferential

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

include E C in
/-- The retained original cover integer supplies the small order bound;
it is not added to the original geometric hypotheses. -/
theorem originalCoverOrder_gt_two (h0 : 0 < omega) (hhalf : omega < 1/2) :
    2 < nu := by
  have hn : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr C.positive_order
  have hell : (0 : ℝ) < (C.ell : ℝ) := by
    rw [← C.original_cover_integrality]
    exact mul_pos hn h0
  have hellNat : 1 ≤ C.ell := Nat.succ_le_iff.mpr (Nat.cast_pos.mp hell)
  have hellOne : (1 : ℝ) ≤ (C.ell : ℝ) := by exact_mod_cast hellNat
  have hbound : (C.ell : ℝ) < (nu : ℝ) * (1/2 : ℝ) := by
    rw [← C.original_cover_integrality]
    exact mul_lt_mul_of_pos_left hhalf hn
  have hreal : (2 : ℝ) < (nu : ℝ) := by linarith
  exact_mod_cast hreal

/-- A fixed vector of the same actual generator has zero normal part.
The unchanged complex normal coordinate is used only to evaluate the
already defined real rotation. -/
theorem actualDeckGenerator_fixed_normal_zero (nu : ℕ) (hnu : 2 < nu)
    (v : Model 4) (hv : actualDeckLinear nu 1 v = v) :
    normalProjection v = 0 := by
  have hn : (0 : ℝ) < (nu : ℝ) := by exact_mod_cast (lt_trans (by decide : 0 < 2) hnu)
  have hnTwo : (2 : ℝ) < (nu : ℝ) := by exact_mod_cast hnu
  have htheta0 : 0 < 2 * Real.pi / (nu : ℝ) := div_pos (by positivity) hn
  have hthetaPi : 2 * Real.pi / (nu : ℝ) < Real.pi := by
    apply (div_lt_iff₀ hn).mpr
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (2 * Real.pi / (nu : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi htheta0 hthetaPi)
  have hc : (deckCircle nu 1 : ℂ) ≠ 1 := by
    intro he
    have he' : (Circle.exp (2 * Real.pi / (nu : ℝ)) : ℂ) = 1 := by
      simpa only [deckCircle, Int.cast_one, mul_one] using he
    have him := congrArg Complex.im he'
    apply hsin
    simpa only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      mul_one, mul_zero, add_zero, zero_add, Complex.one_im] using him
  have hnormal := congrArg normalProjection hv
  simp only [actualDeckLinear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, map_add, actualNormalProjection_tangentialProjection,
    actualNormalProjection_normalInclusion, zero_add] at hnormal
  have hcomplex : (deckCircle nu 1 : ℂ) * normalComplexCLM (normalProjection v) =
      normalComplexCLM (normalProjection v) := by
    rw [← normalRotation_complex]
    exact congrArg normalComplexCLM hnormal
  have hzero : ((deckCircle nu 1 : ℂ) - 1) * normalComplexCLM (normalProjection v) = 0 := by
    rw [sub_mul, one_mul, hcomplex, sub_self]
  have hz : normalComplexCLM (normalProjection v) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc)
  exact normalComplexCLM_injective (hz.trans (map_zero normalComplexCLM).symm)

include E C in
/-- Direct use under the original unchanged noncentral cover conditions. -/
theorem originalDeck_fixed_normal_zero (h0 : 0 < omega) (hhalf : omega < 1/2)
    (v : Model 4) (hv : actualDeckLinear nu 1 v = v) :
    normalProjection v = 0 :=
  actualDeckGenerator_fixed_normal_zero nu (originalCoverOrder_gt_two E C h0 hhalf) v hv

#print axioms originalCoverOrder_gt_two
#print axioms actualDeckGenerator_fixed_normal_zero
#print axioms originalDeck_fixed_normal_zero

end KnotHolonomy.ContractRevision20261031.ActualDeckNormalFixed
end
