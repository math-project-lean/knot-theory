import KnotHolonomy.ContractRevision20261020.NativeEndTranslationGeometry
import KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure

/-!
The true four-dimensional Riemannian volume in translated original end
charts. Both metric Gram matrices are computed from derivatives of the
actual maps, and the image measure formula is derived from the original
MetricVolumeCondition. No translated-chart volume law is assumed.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators Matrix ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndTranslationMeasure
open KnotHolonomy.FullContracts20261013
open NativeEndTranslation NativeEndTranslationGeometry NativeEndReferenceCalculus
open NativeRiemannianParameterGram NativeRiemannianPartialChartMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The actual parameter Gram matrix is exactly independent of the
translation amount at every point of the unchanged t > 1 tail. -/
theorem nativeEndPhysicalCoordinateGram_eq (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (f : Model 4 → endSource (G := G) side) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) Completion.ambientEndModel f z)
    (ht : 1 < (f z).val.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualParameterGram G D.metric (nativeEndPhysicalMap G side c hc ∘ f) z =
      actualParameterGram G D.metric (endSourcePoint (G := G) side ∘ f) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hshift := ((nativeEndPhysicalMap_contMDiff G side c hc) (f z)).mdifferentiableAt (by simp)
  have horig := ((endSourcePoint_contMDiff (G := G) side) (f z)).mdifferentiableAt (by simp)
  ext i j
  simp only [actualParameterGram,actualParameterTangent,ContinuousLinearMap.comp_apply]
  rw [mfderiv_comp z hshift hf, mfderiv_comp z horig hf]
  exact nativeEndPhysicalMap_metric G nu D hD side c hc (f z) ht _ _

/-- Every base end chart gives an actual physical chart at every outward
translation. The anchor supplies only nonemptiness for the partial inverse;
it has no effect on the map or any source or metric formula. -/
def nativeTranslatedEndChart (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side)) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) := by
  letI : Nonempty (endSource (G := G) side) := ⟨anchor⟩
  exact e.trans ((nativeEndPhysicalMap_isOpenEmbedding G side c hc).toOpenPartialHomeomorph
    (nativeEndPhysicalMap G side c hc))

theorem nativeTranslatedEndChart_apply (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side)) (z : Model 4) :
    nativeTranslatedEndChart G side c hc anchor e z = nativeEndPhysicalMap G side c hc (e z) := rfl

theorem nativeTranslatedEndChart_source (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side)) :
    (nativeTranslatedEndChart G side c hc anchor e).source = e.source := by
  simp only [nativeTranslatedEndChart,OpenPartialHomeomorph.trans_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source,preimage_univ,inter_univ]

theorem nativeTranslatedEndChart_contMDiffOn (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (nativeTranslatedEndChart G side c hc anchor e)
      (nativeTranslatedEndChart G side c hc anchor e).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeTranslatedEndChart_source]
  intro z hz
  exact (((nativeEndPhysicalMap_contMDiff G side c hc) (e z)).comp z
    ((he z hz).contMDiffAt (e.open_source.mem_nhds hz))).contMDiffWithinAt

/-- All translated actual metric coefficient matrices agree in the same
base coordinate domain, not merely up to a bound depending on the slab. -/
theorem nativeTranslatedEndChart_gram_eq (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool)
    (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (z : Model 4) (hz : z ∈ e.source) (ht : 1 < (e z).val.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualParameterGram G D.metric (nativeTranslatedEndChart G side c hc anchor e) z =
      actualParameterGram G D.metric (nativeTranslatedEndChart G side r hr anchor e) z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hd := ((he z hz).contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  exact (nativeEndPhysicalCoordinateGram_eq G nu D hD side c hc e z hd ht).trans
    (nativeEndPhysicalCoordinateGram_eq G nu D hD side r hr e z hd ht).symm

local instance nativeEndTranslationMeasureSpace : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeEndTranslationBorelSpace : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Exact original-volume invariance for every measurable piece of every
actual end chart. This is the measure transfer used by uniform end-slab
Sobolev estimates, and is derived from the fixed volume condition. -/
theorem nativeTranslatedEndChart_volume_eq (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D)
    (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
    (side : Bool) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source)
    (ht : ∀ z ∈ S, 1 < (e z).val.2.val) :
    mu (nativeTranslatedEndChart G side c hc anchor e '' S) =
      mu (nativeTranslatedEndChart G side r hr anchor e '' S) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualPartialChart_measure_image G D.metric mu hmu
      (nativeTranslatedEndChart G side c hc anchor e)
      (nativeTranslatedEndChart_contMDiffOn G side c hc anchor e he) S hS
      (by simpa only [nativeTranslatedEndChart_source] using hsub),
    actualPartialChart_measure_image G D.metric mu hmu
      (nativeTranslatedEndChart G side r hr anchor e)
      (nativeTranslatedEndChart_contMDiffOn G side r hr anchor e he) S hS
      (by simpa only [nativeTranslatedEndChart_source] using hsub)]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [nativeTranslatedEndChart_gram_eq G nu D hD side c r hc hr anchor e he z
    (hsub hz) (ht z hz)]

end KnotHolonomy.ContractRevision20261020.NativeEndTranslationMeasure
