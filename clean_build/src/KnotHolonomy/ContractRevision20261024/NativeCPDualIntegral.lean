import KnotHolonomy.ContractRevision20261024.NativeCPDualCurvature

/-!
The actual dual density and actual curvature integral have the opposite sign
to their original native counterparts. Integrability is stated separately as
an exact equivalence here; it is not inferred from the total integral identity
and it is not assumed as a new original input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 CPDualCharacteristicNumbers
open NativeCPDualGeometry NativeCPDualConnection NativeCPDualCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem canonicalDensity_opposite (hC : C.Conditions) :
    c1Density S C (canonicalGeometry S C) (canonicalConnection S C) =
      fun p => -ASDCharacteristicNumbers.reducedC1Density S.bundle C.reducedLine
        C.lineReference p := by
  funext p
  simp only [c1Density, ASDCharacteristicNumbers.reducedC1Density,
    canonicalCurvature_opposite S C hC, Complex.neg_im, neg_neg, neg_div]

theorem canonicalDensity_integrable_iff (hC : C.Conditions) :
    Integrable (c1Density S C (canonicalGeometry S C) (canonicalConnection S C))
        (properSourceAreaMeasure d) ↔
      Integrable (ASDCharacteristicNumbers.reducedC1Density S.bundle C.reducedLine
        C.lineReference) (properSourceAreaMeasure d) := by
  rw [canonicalDensity_opposite S C hC]
  exact integrable_neg_iff

theorem canonicalIntegral_opposite (hC : C.Conditions) :
    realL S C (canonicalGeometry S C) (canonicalConnection S C) = -C.realL := by
  unfold realL ASDSetup.Raw.CharacteristicData.realL
    ASDCharacteristicNumbers.surfaceRealL ASDCharacteristicNumbers.surfaceRealC1
  rw [canonicalDensity_opposite S C hC]
  simp only [integral_neg, neg_neg]

end KnotHolonomy.ContractRevision20261024.NativeCPDualIntegral
