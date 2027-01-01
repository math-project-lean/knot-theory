import P037BandCoordinates

/-! The exact chart expression of the genuine cap/cylinder band copy.
Both metric slots and the physical calibration use the actual reflection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
open P037OpenPartial P037BandPoints P037MetricGluing P037BandMaps P037NativeAtlas
open P037OutgoingCalibration P037Matching P037Hodge
open Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry


section General
variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
  (γ : ℝ) (hγ : 0 < γ)
variable (f : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y × gg40SignedTailTime γ) E4 ∞)
  (c : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y × ℝ) E4 ∞)

def actualTransition : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
  by
  let T : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (Y × gg40SignedTailTime γ) (Y × ℝ) ∞ := signedBandToCylinder (Y := Y) I γ hγ
  exact (f.symm.trans T).trans c


theorem actualTransition_value (e : Y → BoundaryCoord) (a : ℝ)
    (hf : ∀ q, f q = originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀ q, c q = originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z ∈ (actualTransition I γ hγ f c).source) :
    actualTransition I γ hγ f c z = reflectedCoordinate 2 z := by
  let q := f.symm z
  have hq : q ∈ (signedBandToCylinder (Y := Y) I γ hγ).source := hz.1.2
  have he : f q = z := f.right_inv hz.1.1
  change c (signedBandToCylinder (Y := Y) I γ hγ q) = _
  rw [signedBandToCylinder_value I γ hγ q hq,hc,←he,hf]
  apply originalProductCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,reflectedCoordinate_coordinates,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · dsimp
    ring


theorem actualTransition_derivative (e : Y → BoundaryCoord) (a : ℝ)
    (hf : ∀ q, f q = originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀ q, c q = originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z ∈ (actualTransition I γ hγ f c).source) :
    fderiv ℝ (actualTransition I γ hγ f c) z = tangentReflection.toContinuousLinearMap := by
  have he : (actualTransition I γ hγ f c : E4 → E4) =ᶠ[𝓝 z] reflectedCoordinate 2 := by
    filter_upwards [(actualTransition I γ hγ f c).open_source.mem_nhds hz] with w hw
    exact actualTransition_value I γ hγ f c e a hf hc w hw
  exact he.fderiv_eq.trans (tangentReflection_actual z).symm


set_option maxHeartbeats 120000 in
theorem actualTransition_metric (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (e : Y → BoundaryCoord) (a : ℝ)
    (hf : ∀ q, f q = originalProductCoordinates.symm (e q.1,q.2.val+a))
    (hc : ∀ q, c q = originalProductCoordinates.symm (e q.1,q.2-a))
    (z : E4) (hz : z ∈ (actualTransition I γ hγ f c).source) (v w : E4) :
    chartTensor (I.prod 𝓘(ℝ,ℝ)) (fun p : Y × ℝ => realProductForm (g p.1)) c
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w) =
    chartTensor (I.prod 𝓘(ℝ,ℝ)) (fun p : Y × gg40SignedTailTime γ => realProductForm (g p.1)) f z v w := by
  have h := signedBand_chart_metric I γ hγ g f c z hz v w
  change chartTensor (I.prod 𝓘(ℝ,ℝ)) _ c (actualTransition I γ hγ f c z)
    (fderiv ℝ (actualTransition I γ hγ f c) z v)
    (fderiv ℝ (actualTransition I γ hγ f c) z w) = _ at h
  rw [actualTransition_value I γ hγ f c e a hf hc z hz,
    actualTransition_derivative I γ hγ f c e a hf hc z hz] at h
  exact h
end General


#print axioms actualTransition_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
