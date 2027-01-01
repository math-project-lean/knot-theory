import P044RetainedGeometry
import P044MeasureTransportCore
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Comap

/-! Exact scalar transport through the original two open embeddings and
the SAME paired witness's measure. The support premise in the helper below
is discharged separately by the represented-reference strict-tail proof.
This module is a measure-theoretic provider, not the terminal PH02 claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
open Set Function MeasureTheory Topology
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044AmbientTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
  SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
  SourceActualOriginalNormalFiniteMeasure001
open KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume
open P037SameWitness P044Retained

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
local instance (b : ℝ) : MeasurableSpace (retainedOriginalOpen x d S.completion b) := borel _
local instance (b : ℝ) : BorelSpace (retainedOriginalOpen x d S.completion b) := ⟨rfl⟩

variable (w : Paired x d n S hn anchor)

theorem same_retained_measure :
    w.Q.mu.restrict (range (retainedOriginalInclusion x d S.completion w.Q.beta)) =
      actualRetainedOriginalMeasureOnX x d S w.Q.beta := w.Q.D11.retained

theorem retainedAmbient_eq_range :
    retainedAmbient x d n hn S anchor w =
      range (retainedOriginalAmbientPoint x d S.completion w.Q.beta) := by
  ext q
  constructor
  · rintro ⟨r,hr,hret⟩
    exact ⟨⟨r,hret⟩,hr⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r.val,rfl,r.property⟩

def retainedScalarExtension (f : Completion.Ambient d.disk → ℝ) :
    ActualTwoCapAttachment x d S.completion → ℝ :=
  Function.extend (retainedOriginalInclusion x d S.completion w.Q.beta)
    (fun r => f (retainedOriginalAmbientPoint x d S.completion w.Q.beta r)) (fun _ => 0)

theorem retainedScalarExtension_on (f : Completion.Ambient d.disk → ℝ)
    (r : retainedOriginalOpen x d S.completion w.Q.beta) :
    retainedScalarExtension x d n hn S anchor w f
      (retainedOriginalInclusion x d S.completion w.Q.beta r) =
      f (retainedOriginalAmbientPoint x d S.completion w.Q.beta r) :=
  (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.Q.beta).injective.extend_apply
    _ _ r

theorem retainedScalarExtension_off (f : Completion.Ambient d.disk → ℝ)
    (q : ActualTwoCapAttachment x d S.completion)
    (hq : q ∉ range (retainedOriginalInclusion x d S.completion w.Q.beta)) :
    retainedScalarExtension x d n hn S anchor w f q = 0 :=
  Function.extend_apply' _ _ q hq

theorem retainedScalarExtension_integrable (f : Completion.Ambient d.disk → ℝ)
    (hf : Integrable f (originalAmbientPhysicalMeasure S)) :
    Integrable (retainedScalarExtension x d n hn S anchor w f) w.Q.mu :=
  P044MeasureTransportCore.pushScalar_integrable
    (retainedOriginalAmbientPoint x d S.completion w.Q.beta)
    (retainedOriginalInclusion x d S.completion w.Q.beta)
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.Q.beta).measurableEmbedding
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.Q.beta).measurableEmbedding
    (originalAmbientPhysicalMeasure S) w.Q.mu
    (same_retained_measure x d n hn S anchor w) f hf

theorem retainedScalarExtension_integral (f : Completion.Ambient d.disk → ℝ)
    (hsupp : ∀ q, q ∉ retainedAmbient x d n hn S anchor w → f q = 0) :
    (∫ q, retainedScalarExtension x d n hn S anchor w f q ∂w.Q.mu) =
      ∫ q, f q ∂originalAmbientPhysicalMeasure S := by
  apply P044MeasureTransportCore.pushScalar_integral
    (retainedOriginalAmbientPoint x d S.completion w.Q.beta)
    (retainedOriginalInclusion x d S.completion w.Q.beta)
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.Q.beta).measurableEmbedding
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.Q.beta).measurableEmbedding
    (originalAmbientPhysicalMeasure S) w.Q.mu
    (same_retained_measure x d n hn S anchor w) f
  intro q hq
  apply hsupp q
  rwa [retainedAmbient_eq_range]

def originalScalarExtension (f : Complement S.completion → ℝ) :
    Completion.Ambient d.disk → ℝ :=
  Function.extend (Subtype.val : Complement S.completion → Completion.Ambient d.disk)
    f (fun _ => 0)

theorem originalScalarExtension_on (f : Complement S.completion → ℝ)
    (q : Complement S.completion) :
    originalScalarExtension x d n S f q.val = f q :=
  Subtype.val_injective.extend_apply _ _ q

theorem originalComplement_measurableEmbedding :
    @MeasurableEmbedding (Complement S.completion) (Completion.Ambient d.disk)
      (borel (Complement S.completion)) (borel (Completion.Ambient d.disk))
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) := by
  have he : IsOpenEmbedding
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) :=
    S.completion.surfaceClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  exact @IsOpenEmbedding.measurableEmbedding
    (Complement S.completion) (Completion.Ambient d.disk)
    inferInstance (borel (Complement S.completion)) ⟨rfl⟩
    inferInstance (borel (Completion.Ambient d.disk)) ⟨rfl⟩ Subtype.val he

theorem originalScalarExtension_integrable (f : Complement S.completion → ℝ)
    (hf : Integrable f S.measure) :
    Integrable (originalScalarExtension x d n S f) (originalAmbientPhysicalMeasure S) := by
  have heq : (originalScalarExtension x d n S f ∘
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk)) = f :=
    funext (originalScalarExtension_on x d n S f)
  change Integrable (originalScalarExtension x d n S f)
    (@Measure.map (Complement S.completion) (Completion.Ambient d.disk)
      (borel (Complement S.completion)) (borel (Completion.Ambient d.disk))
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) S.measure)
  exact ((originalComplement_measurableEmbedding x d n S).integrable_map_iff
    (μ := S.measure) (g := originalScalarExtension x d n S f)).mpr
    (heq.symm ▸ hf)

theorem originalScalarExtension_integral (f : Complement S.completion → ℝ) :
    (∫ q, originalScalarExtension x d n S f q ∂originalAmbientPhysicalMeasure S) =
      ∫ q, f q ∂S.measure := by
  change (∫ q, originalScalarExtension x d n S f q
    ∂@Measure.map (Complement S.completion) (Completion.Ambient d.disk)
      (borel (Complement S.completion)) (borel (Completion.Ambient d.disk))
      (Subtype.val : Complement S.completion → Completion.Ambient d.disk) S.measure) = _
  exact ((originalComplement_measurableEmbedding x d n S).integral_map
    (μ := S.measure) (originalScalarExtension x d n S f)).trans
      (integral_congr_ae (Filter.Eventually.of_forall (originalScalarExtension_on x d n S f)))

#print axioms retainedScalarExtension_integrable
#print axioms retainedScalarExtension_integral
#print axioms originalScalarExtension_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044AmbientTransport
