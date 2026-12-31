import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceInnerDifference
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceExteriorDifference
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeInnerRadialGraphBound

/-! Actual reference variation on every unchanged native compact input.
The singular inner term uses the proved root absorption and the constructed
cutoff graph estimate. The exterior term uses the proved genuine coefficient
bound. No input core estimate remains as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm

/-- The actual root absorption coefficient from the positive normal gap. -/
def nativeReferenceGraphRootFactor (nu a b : ℝ) : ℝ :=
  2 * nu / (nu * boundaryGap a b - 1)

/-- The lower-order cost of actual inner localization and true exterior. -/
def nativeReferenceGraphValueFactor (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (a b : ℝ) : ℝ :=
  nativeReferenceGraphRootFactor nu a b * nativeInnerRadialDerivativeBound K hnu z₀ +
    4 * nativeReferenceExteriorBound K hnu z₀

theorem nativeReferenceGraphRootFactor_nonneg {nu a b : ℝ} (hnu : 0 < nu)
    (hgap : 1 < nu * boundaryGap a b) :
    0 ≤ nativeReferenceGraphRootFactor nu a b :=
  div_nonneg (mul_nonneg (by norm_num) hnu.le) (sub_nonneg.mpr hgap.le)

theorem nativeReferenceGraphValueFactor_nonneg (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (hgap : 1 < nu * boundaryGap a b) :
    0 ≤ nativeReferenceGraphValueFactor K hnu.ne' z₀ a b :=
  add_nonneg (mul_nonneg (nativeReferenceGraphRootFactor_nonneg hnu hgap)
    (nativeInnerRadialDerivativeBound_nonneg K hnu.ne' z₀))
    (mul_nonneg (by norm_num) (nativeReferenceExteriorBound_nonneg K hnu.ne' z₀))

/-- Actual real-holonomy difference estimate on the whole original compact
core. The input may meet the outer collar and need not have inner support. -/
theorem nativeReferenceDifferenceH_graph_le (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeReferenceDifferenceH K hnu z₀ omega omega' u hu‖ ≤ |omega' - omega| *
      (nativeReferenceGraphRootFactor nu a b * ‖nativeReferenceOutputH K hnu z₀ omega u hu‖ +
        nativeReferenceGraphValueFactor K hnu.ne' z₀ a b *
          ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖) := by
  let v := nativeInnerLocalized K u
  let hv := nativeInnerLocalized_compact K nu z₀ u hu
  let d := nativeReferenceDifferenceH K hnu z₀ omega omega' u hu
  let e := nativeReferenceDifferenceH K hnu z₀ omega omega' v hv
  have hi := nativeReferenceDifferenceH_inner_graph_le K hnu z₀ ha hb homega hgap omega' v hv
    (nativeInnerLocalized_tsupport K nu z₀ u)
  have he := nativeReferenceDifferenceH_exterior_norm_le K hnu z₀ omega omega' u hu
  have hl := nativeInnerLocalized_hessian_norm_le K hnu z₀
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) u hu
  have hc : 0 ≤ 2 * nu * |omega' - omega| / (nu * boundaryGap a b - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnu.le) (abs_nonneg _))
      (sub_nonneg.mpr hgap.le)
  calc
    ‖d‖ = ‖e + (d-e)‖ := by congr 1; abel
    _ ≤ ‖e‖ + ‖d-e‖ := norm_add_le _ _
    _ ≤ (2 * nu * |omega' - omega| / (nu * boundaryGap a b - 1)) *
          ‖nativeReferenceOutputH K hnu z₀ omega v hv‖ +
        (4 * nativeReferenceExteriorBound K hnu.ne' z₀ * |omega' - omega|) *
          ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ :=
      add_le_add hi he
    _ ≤ (2 * nu * |omega' - omega| / (nu * boundaryGap a b - 1)) *
        (‖nativeReferenceOutputH K hnu z₀ omega u hu‖ +
          nativeInnerRadialDerivativeBound K hnu.ne' z₀ *
            ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖) +
        (4 * nativeReferenceExteriorBound K hnu.ne' z₀ * |omega' - omega|) *
          ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hl hc) (le_refl _)
    _ = _ := by
      dsimp only [nativeReferenceGraphRootFactor, nativeReferenceGraphValueFactor]
      ring

/-- Original reference output estimate, with the genuine compact input norm
and the original reference output on the right. -/
theorem nativeReferenceOutputH_graph_le (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeReferenceOutputH K hnu z₀ omega' u hu‖ ≤
      ‖nativeReferenceOutputH K hnu z₀ omega u hu‖ + |omega' - omega| *
        (nativeReferenceGraphRootFactor nu a b * ‖nativeReferenceOutputH K hnu z₀ omega u hu‖ +
          nativeReferenceGraphValueFactor K hnu.ne' z₀ a b *
            ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖) := by
  calc
    _ = ‖nativeReferenceOutputH K hnu z₀ omega u hu +
        nativeReferenceDifferenceH K hnu z₀ omega omega' u hu‖ := by
      congr 1
      unfold nativeReferenceDifferenceH
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _)
      (nativeReferenceDifferenceH_graph_le K hnu z₀ ha hb homega hgap omega' u hu))

end KnotHolonomy.Dots.Development.FixedConeBridge
