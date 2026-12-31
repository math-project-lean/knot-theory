import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorDensityL2
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedPlateau

/-! Exact mixed-radius recovery for the actual weighted exterior maps.
The forward map uses the inner cutoff fixing the original input. The return
uses the outer plateau controlling the entire fixed approximant support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

/-- Monotonicity of the genuine native tube, proved from its actual inverse
normal coordinates on the true tube domain. -/
theorem nativeComplementTubeBall_mono (K : Representative) {r R : ℝ}
    (hrR : r ≤ R) (hRt : R ≤ tubeRadius K) :
    complementTubeBall K r ⊆ complementTubeBall K R := by
  intro p hp
  obtain ⟨ht,hr⟩ := (mem_complementTubeBall_iff K (hrR.trans hRt) p).mp hp
  exact (mem_complementTubeBall_iff K hRt p).mpr ⟨ht,hr.trans_le hrR⟩

/-- The actual outer weighted return recovers the inner weighted forward
value. The only support assumption is genuine a.e. vanishing of the original
input on the displayed larger core tube. -/
theorem nativeExteriorWeightedReturnL2_forward_of_le (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≤ R) (hRt : R ≤ tubeRadius K) (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0) :
    nativeExteriorWeightedReturnL2 K hnu z₀ hr (hrR.trans hRt)
      (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u) = u := by
  apply Lp.ext
  have hf := nativeSpatialCoordinates_ae_comp K nu z₀
    (nativeExteriorWeightedForwardL2_ae K hnu z₀ hR hRt u)
  filter_upwards [nativeExteriorWeightedReturnL2_ae K hnu z₀ hr (hrR.trans hRt)
    (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u),hf,hu] with p hrp hf hu
  have hs : nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) =
      complementCoordinates K z₀ p := nativeSpatialToCoordinate.apply_symm_apply _
  simp only [hs,nativeExteriorCoordinateRepresentative_apply] at hf
  rw [hrp,hf,nativeExteriorDensityWeight_apply,nativeExteriorInverseDensityWeight_apply]
  by_cases hp : p ∈ complementTubeBall K R
  · simp only [nativeExteriorRepresentative,indicator_of_notMem
      (show p ∉ (complementTubeBall K R)ᶜ by simpa using hp),smul_zero,hu hp]
  · have hpr : p ∉ complementTubeBall K r := fun h => hp (nativeComplementTubeBall_mono K hrR hRt h)
    rw [nativeExteriorRepresentative,indicator_of_mem
      (show p ∈ (complementTubeBall K R)ᶜ from hp),
      (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds,
      (nativeExteriorPlateau_one_germ K z₀ hr (hrR.trans hRt) p hpr).eq_of_nhds]
    simp only [one_mul,one_smul,smul_smul,
      inv_mul_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne',one_smul]

/-- The concrete outer radius already constructed from the inner cutoff
support supplies the mixed-radius roundtrip needed for compact approximation. -/
theorem nativeExteriorWeightedReturnL2_forward_outer (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0) :
    nativeExteriorWeightedReturnL2 K hnu z₀
      (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
      (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u) = u :=
  nativeExteriorWeightedReturnL2_forward_of_le K hnu z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt) hR
    (nativeExteriorOuterRadius_le K z₀ hR hRt) hRt u hu

end KnotHolonomy.Dots.Development.FixedConeBridge
