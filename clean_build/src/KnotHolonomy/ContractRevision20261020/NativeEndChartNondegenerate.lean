import KnotHolonomy.ContractRevision20261020.NativeParameterScalarIntegration
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
Nondegeneracy of the actual end-chart parameter differential is derived
from the original open-end immersion and the genuine chart inverse. This
supplies the strictly positive uniform density comparison; no Jacobian
lower bound or independent volume premise is added to the original input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeEndChartNondegenerate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open PositiveWeightSupply NativeRiemannianParameterGram NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndTranslationMeasure
open NativeParameterScalarIntegration
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The true off-axis end source has injective physical differential,
as follows from the two original open inclusions and open-end immersion. -/
theorem nativeEndSourcePoint_mfderiv_injective (side : Bool)
    (p : endSource (G := G) side) :
    Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (endSourcePoint (G := G) side) p) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := endSourcePoint (G := G) side
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let par : endSource (G := G) side → UnitS3 × Completion.PositiveTime := Subtype.val
  have hf := ((endSourcePoint_contMDiff (G := G) side) p).mdifferentiableAt (by simp)
  have hi := ((actualComplement_inclusion_contMDiff G) (f p)).mdifferentiableAt (by simp)
  have hp := ((contMDiff_subtype_val (I := Completion.ambientEndModel)
    (U := endSource (G := G) side) (n := ∞)) p).mdifferentiableAt (by simp)
  have ho := ((actualOpenEnd_isImmersion G side).contMDiff p.val).mdifferentiableAt (by simp)
  have heq : inc ∘ f = ASDGeometry.openEndMap (d := d) side ∘ par := rfl
  have hd : (mfderiv (𝓡 4) (𝓡 4) inc (f p)).comp
      (mfderiv Completion.ambientEndModel (𝓡 4) f p) =
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p.val).comp
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p) := by
    rw [← mfderiv_comp p hi hf,heq,mfderiv_comp p ho hp]
  have hpar : Function.Injective
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p) :=
    (IsImmersion.of_opens (I := Completion.ambientEndModel) (n := ∞)
      (endSource (G := G) side)).mfderiv_injective (by simp) p
  intro v w hvw
  have h := congrArg (mfderiv (𝓡 4) (𝓡 4) inc (f p)) hvw
  change ((mfderiv (𝓡 4) (𝓡 4) inc (f p)).comp
    (mfderiv Completion.ambientEndModel (𝓡 4) f p)) v =
      ((mfderiv (𝓡 4) (𝓡 4) inc (f p)).comp
        (mfderiv Completion.ambientEndModel (𝓡 4) f p)) w at h
  rw [hd] at h
  exact hpar ((actualOpenEnd_mfderiv_bijective G side p.val).1 h)

theorem nativeEndPhysicalMap_zero (side : Bool) :
    nativeEndPhysicalMap G side 0 (by rfl) = endSourcePoint (G := G) side := by
  funext p
  apply Subtype.ext
  have hp : nativeEndShift 0 (by rfl) p.val = p.val := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change p.val.2.val + 0 = p.val.2.val
      exact add_zero _
  change ASDGeometry.openEndMap (d := d) side (nativeEndShift 0 (by rfl) p.val) =
    ASDGeometry.openEndMap (d := d) side p.val
  rw [hp]

theorem nativeTranslatedEndChart_zero (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side)) :
    (nativeTranslatedEndChart G side 0 (by rfl) anchor e : Model 4 → ASDGeometry.Complement G) =
      endSourcePoint (G := G) side ∘ e := by
  funext z
  rw [nativeTranslatedEndChart_apply,nativeEndPhysicalMap_zero]
  rfl

/-- A genuine differentiable end chart, with its genuine inverse, has a
nondegenerate actual physical parameter map. -/
theorem nativeTranslatedEndChart_zero_parameter_injective
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : e.MDifferentiable 𝓘(ℝ,Model 4) Completion.ambientEndModel)
    (z : Model 4) (hz : z ∈ e.source) :
    Function.Injective (actualParameterTangent G
      (nativeTranslatedEndChart G side 0 (by rfl) anchor e) z) := by
  rw [nativeTranslatedEndChart_zero]
  unfold actualParameterTangent
  rw [mfderiv_comp z
    (((endSourcePoint_contMDiff (G := G) side) (e z)).mdifferentiableAt (by simp))
    (he.mdifferentiableAt hz)]
  exact (nativeEndSourcePoint_mfderiv_injective G side (e z)).comp
    ((he.mfderiv_injective hz).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective)

local instance nativeEndNondegenerateMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeEndNondegenerateBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The uniform original end integration constant is derived solely from
a genuine smooth end chart and its genuine smooth inverse. No quantitative
Jacobian or boundedness premise remains. -/
theorem nativeTranslatedEndChart_compact_uniform_lintegral_lower
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (hi : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞ e.symm e.target)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source) :
    ∃ b : ℝ, 0 < b ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)),
      MeasurableSet S → S ⊆ Q → (∀ z ∈ S, 1 < (e z).val.2.val) →
      ∀ f : ASDGeometry.Complement G → ℝ≥0∞, Measurable f →
      ENNReal.ofReal b * (∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z)) ≤
        ∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ := by
  have hdiff : e.MDifferentiable 𝓘(ℝ,Model 4) Completion.ambientEndModel :=
    ⟨he.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩
  exact nativeTranslatedEndChart_lintegral_lower G nu D hD μ hμ side anchor e he Q hQ hQe
    (fun z hz => nativeTranslatedEndChart_zero_parameter_injective G side anchor e hdiff z (hQe hz))

end KnotHolonomy.ContractRevision20261020.NativeEndChartNondegenerate
