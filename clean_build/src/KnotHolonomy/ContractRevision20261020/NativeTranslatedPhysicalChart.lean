import KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
import KnotHolonomy.ContractRevision20261020.NativeParameterGramGerm
import KnotHolonomy.ContractRevision20261020.NativeParameterScalarIntegration

/-!
Translation of ANY actual physical chart lying on an original tail. In
particular the chart can be an actual normal complement chart: no normal
atlas lift is used. The genuine translated differential has exactly the
same metric Gram matrix and scalar volume density as the original chart.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedPhysicalChart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslationGeometry NativeEndTranslationMeasure NativeEndPhysicalInverse
open NativeRiemannianParameterGram NativeParameterGramGerm NativeParameterScalarIntegration

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def nativeTranslatedPhysicalChart (side : Bool) (anchor : endSource (G := G) side)
    (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  e.trans (nativePhysicalEndTranslation G side anchor c hc)

theorem nativeTranslatedPhysicalChart_apply (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) (z : Model 4) :
    nativeTranslatedPhysicalChart G side anchor c hc e z =
      nativeEndPhysicalMap G side c hc ((nativeEndBaseChart G side anchor).symm (e z)) := rfl

theorem nativeTranslatedPhysicalChart_source_iff (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) (z : Model 4) :
    z ∈ (nativeTranslatedPhysicalChart G side anchor c hc e).source ↔
      z ∈ e.source ∧ (e z).val ∈ actualEndOpen G side := by
  simp only [nativeTranslatedPhysicalChart,OpenPartialHomeomorph.trans_source,
    Set.mem_inter_iff,Set.mem_preimage,nativePhysicalEndTranslation_source,
    nativeEndBaseChart_target_iff]

theorem nativeTranslatedPhysicalChart_contMDiffOn (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (nativeTranslatedPhysicalChart G side anchor c hc e)
      (nativeTranslatedPhysicalChart G side anchor c hc e).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro z hz
  obtain ⟨hze,hzt⟩ := (nativeTranslatedPhysicalChart_source_iff G side anchor c hc e z).mp hz
  have hi := nativeEndBaseChart_symm_contMDiffAt G side anchor (e z) hzt
  have hp := hi.comp z ((he z hze).contMDiffAt (e.open_source.mem_nhds hze))
  exact (((nativeEndPhysicalMap_contMDiff G side c hc)
    ((nativeEndBaseChart G side anchor).symm (e z))).comp z hp).contMDiffWithinAt

/-- Exact equality to the original chart Gram, valid for the entire
unchanged t>1 tail and every outward translation. -/
theorem nativeTranslatedPhysicalChart_gram_eq
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source)
    (z : Model 4) (hz : z ∈ e.source) (hend : (e z).val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d (e z).val) :
    actualParameterGram G D.metric (nativeTranslatedPhysicalChart G side anchor c hc e) z =
      actualParameterGram G D.metric e z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let p := (nativeEndBaseChart G side anchor).symm ∘ e
  have hez := (he z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have hp : MDifferentiableAt 𝓘(ℝ,Model 4) Completion.ambientEndModel p z :=
    ((nativeEndBaseChart_symm_contMDiffAt G side anchor (e z) hend).comp z hez).mdifferentiableAt (by simp)
  have hpt : 1 < (p z).val.2.val := by
    change 1 < ((nativeEndBaseChart G side anchor).symm (e z)).val.2.val
    rw [nativeEndBaseChart_symm_eq_parameter G side anchor (e z) hend]
    change 1 < (endParameter G side (nativeEndPhysicalAnchor G side anchor) (e z)).2.val
    rw [endParameter_time G side (nativeEndPhysicalAnchor G side anchor) (e z) hend]
    exact ht
  have hb : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4)
      (endSourcePoint (G := G) side ∘ p) z :=
    (((endSourcePoint_contMDiff (G := G) side) (p z)).mdifferentiableAt (by simp)).comp z hp
  have hEq : endSourcePoint (G := G) side ∘ p =ᶠ[𝓝 z] e := by
    have htarg : ∀ᶠ y in 𝓝 z, e y ∈ (nativeEndBaseChart G side anchor).target :=
      hez.continuousAt.eventually ((nativeEndBaseChart G side anchor).open_target.mem_nhds
        ((nativeEndBaseChart_target_iff G side anchor (e z)).mpr hend))
    filter_upwards [htarg] with y hy
    exact (nativeEndBaseChart G side anchor).right_inv hy
  have hgram := nativeEndPhysicalCoordinateGram_eq G nu D hD side c hc p z hp hpt
  exact hgram.trans (nativeActualParameterGram_germ_congr G D.metric
    (endSourcePoint (G := G) side ∘ p) e z hb (hez.mdifferentiableAt (by simp)) hEq)

local instance nativeTranslatedPhysicalMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeTranslatedPhysicalBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Scalar change of variables uses the original, unshifted chart
density. This will be applied to the actual normal complement chart,
whose density extends continuously through its normal axis. -/
theorem nativeTranslatedPhysicalChart_lintegral
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source)
    (A : Set (Model 4)) (hA : MeasurableSet A) (hAe : A ⊆ e.source)
    (hend : ∀ z ∈ A, (e z).val ∈ actualEndOpen G side)
    (ht : ∀ z ∈ A, 1 < actualAttachedTime d (e z).val)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in nativeTranslatedPhysicalChart G side anchor c hc e '' A, f q ∂μ) =
      ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (actualParameterGram G D.metric e z).det) *
        f (nativeTranslatedPhysicalChart G side anchor c hc e z) := by
  have hAc : A ⊆ (nativeTranslatedPhysicalChart G side anchor c hc e).source := by
    intro z hz
    exact (nativeTranslatedPhysicalChart_source_iff G side anchor c hc e z).mpr
      ⟨hAe hz,hend z hz⟩
  rw [actualParameterChart_lintegral G D.metric μ hμ
    (nativeTranslatedPhysicalChart G side anchor c hc e)
    (nativeTranslatedPhysicalChart_contMDiffOn G side anchor c hc e he) A hA hAc f hf]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  rw [nativeTranslatedPhysicalChart_gram_eq G nu D hD side anchor c hc e he z
    (hAe hz) (hend z hz) (ht z hz)]

end KnotHolonomy.ContractRevision20261020.NativeTranslatedPhysicalChart
