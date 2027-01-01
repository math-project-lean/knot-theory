import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalPlaneCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRelativeHomologyLocalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalLineFromActualIntegerRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
def twoStarClock {K : Set E2} (h : (0:E2) ∈ K) (s : StarConvex ℝ 0 K) (c : IsCompact K) :
    integralRelativeHomology 2 Kᶜ ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (restrictZ 2 (singleton_subset_iff.mpr h)) (restrictZ_star_center 2 h s c.isBounded)).trans orientedPlaneClock
private theorem zeroShift (a : integralLocalHomology 2 (0:E2)) : shiftZ 2 0 0 a = a := by
  have h : (shift (0:E2) 0 : C(E2,E2)) = ContinuousMap.id E2 := by ext x i; simp [shift]
  unfold shiftZ; generalize_proofs g
  subst_vars
  simpa [h,integralRelativeHomologyMap_id]
theorem primitive_two_star_support {K : Set E2} (h : (0:E2) ∈ K) (s : StarConvex ℝ 0 K) (c : IsCompact K) :
    ∃ z : integralRelativeHomology 2 Kᶜ, (twoStarClock h s c z = 1) ∧
      (∀ p : K, orientedPlaneClock (shiftZ 2 p.val 0 (restrictZ 2 (singleton_subset_iff.mpr p.property) z)) = 1) ∧
      ∃ e : (((qSubsetPair Kᶜ).chainComplex coeff).homology 2) ≃ₗ[ℚ] ℚ, e ((integerToRationalRelativeH Kᶜ 2).hom z) = 1 := by
  obtain ⟨z,hz⟩ := original_two_cube_support K h c
  have zp (p : K) : shiftZ 2 p.val 0 (restrictZ 2 (singleton_subset_iff.mpr p.property) z) = literalPlaneTwo := (hz p).1
  have zz := zp ⟨0,h⟩
  change shiftZ 2 0 0 _ = _ at zz
  rw [zeroShift] at zz
  have iz : twoStarClock h s c z = 1 := (congrArg orientedPlaneClock zz).trans literal_plane_cube_positive
  refine ⟨z,iz,fun p => (congrArg orientedPlaneClock (zp p)).trans literal_plane_cube_positive,?_⟩
  let f : integralRelativeHomology 2 Kᶜ →+ (((qSubsetPair Kᶜ).chainComplex coeff).homology 2) := (integerToRationalRelativeH Kᶜ 2).hom.toAddMonoidHom
  have hc := actual_relative_integer_to_rational Kᶜ 2
  let e := actual_rational_line f hc.1 hc.2 (twoStarClock h s c)
  refine ⟨e,?_⟩
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change f z = (1:ℚ) • f ((twoStarClock h s c).symm 1)
  rw [one_smul,←iz,LinearEquiv.symm_apply_apply]
#print axioms primitive_two_star_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
