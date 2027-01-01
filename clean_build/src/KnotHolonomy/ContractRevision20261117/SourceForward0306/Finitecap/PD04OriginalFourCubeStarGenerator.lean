import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04AnyDimensionPrimitiveStar
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
theorem actual_four_star_generator {K : Set (V 4)} (center : 0 ∈ K) (star : StarConvex ℝ 0 K) (compact : IsCompact K) :
    ∃ z : integralRelativeHomology 4 Kᶜ, (∃ f : integralRelativeHomology 4 Kᶜ ≃ₗ[ℤ] ℤ, f z = 1) ∧
      (∀ p : K,shiftZ 4 p.val 0 (restrictZ 4 (singleton_subset_iff.mpr p.property) z) = literalFourClass ∧
        shiftQ 4 p.val 0 (restrictQ 4 (singleton_subset_iff.mpr p.property) ((integerToRationalRelativeH Kᶜ 4).hom z)) = (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass) ∧
      ∃ g : (((qSubsetPair Kᶜ).chainComplex coeff).homology 4) ≃ₗ[ℚ] ℚ, g ((integerToRationalRelativeH Kᶜ 4).hom z) = 1 := by
  obtain ⟨e,h,_⟩ := four_true_local_calibration
  exact normalized_genuine_star 4 literalFourClass e h center star compact
#print axioms actual_four_star_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
