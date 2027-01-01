import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04TrueTwoCubeSupportGenerators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem centeredShift (k : ℕ) (a : integralLocalHomology k (0:E)) : shiftZ k 0 0 a = a := by
  have h : (shift (0:E) 0 : C(E,E)) = ContinuousMap.id E := by ext x;simp [shift]
  unfold shiftZ;generalize_proofs g;simp [h,integralRelativeHomologyMap_id]
theorem normalized_genuine_star (k : ℕ) (μ : integralLocalHomology k (0:E)) (e : integralLocalHomology k (0:E) ≃ₗ[ℤ] ℤ)
    (cal : e μ = 1) {K : Set E} (center : (0:E) ∈ K) (star : StarConvex ℝ 0 K) (compact : IsCompact K) :
    ∃ z : integralRelativeHomology k Kᶜ, (∃ f : integralRelativeHomology k Kᶜ ≃ₗ[ℤ] ℤ, f z = 1) ∧
      (∀ p : K, shiftZ k p.val 0 (restrictZ k (singleton_subset_iff.mpr p.property) z) = μ ∧
        shiftQ k p.val 0 (restrictQ k (singleton_subset_iff.mpr p.property) ((integerToRationalRelativeH Kᶜ k).hom z)) = (integerToRationalRelativeH ({(0:E)}ᶜ) k).hom μ) ∧
      ∃ g : (((qSubsetPair Kᶜ).chainComplex coeff).homology k) ≃ₗ[ℚ] ℚ, g ((integerToRationalRelativeH Kᶜ k).hom z) = 1 := by
  obtain ⟨z,hz⟩ := supported_integer_and_rational_readback k center compact μ
  let F := (LinearEquiv.ofBijective (restrictZ k (singleton_subset_iff.mpr center)) (restrictZ_star_center k center star compact.isBounded)).trans e
  have zero := (hz ⟨0,center⟩).1
  change shiftZ k 0 0 _ = _ at zero
  rw [centeredShift] at zero
  have iz : F z = 1 := (congrArg e zero).trans cal
  refine ⟨z,⟨F,iz⟩,hz,?_⟩
  let f : integralRelativeHomology k Kᶜ →+ (((qSubsetPair Kᶜ).chainComplex coeff).homology k) := (integerToRationalRelativeH Kᶜ k).hom.toAddMonoidHom
  have hc := actual_relative_integer_to_rational Kᶜ k
  let g := actual_rational_line f hc.1 hc.2 F
  refine ⟨g,?_⟩
  apply g.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change f z = (1:ℚ) • f (F.symm 1)
  rw [one_smul,←iz,LinearEquiv.symm_apply_apply]
#print axioms normalized_genuine_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
