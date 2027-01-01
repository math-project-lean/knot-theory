import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsPullBackThePhysicalMetric

universe u

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

/- Extending the two-slot Gram identity requires extensionality twice.
   No symmetry assumption on either tensor is needed. -/
private theorem basis_ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : Model 4 →L[ℝ] F)
    (h : ∀ i, A (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      B (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    A = B := by
  have he : A.toLinearMap = B.toLinearMap :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext h
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun he v

private theorem gram_ext
    (A B : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (h : let e := EuclideanSpace.basisFun (Fin 4) ℝ
         ∀ i j, A (e i) (e j) = B (e i) (e j)) :
    A = B := by
  apply basis_ext
  intro i
  apply basis_ext
  exact h i

section Charts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ)

local notation "R₀" => retainedOriginalOpen x d S.completion β
local notation "P₀" => capAttachmentOriginalPiece x d S.completion
local notation "Y₀" => ASDGeometry.Complement S.completion
local notation "ι₀" => retainedOriginalInclusion x d S.completion β
local notation "g₀" => retainedOriginalAmbientPoint x d S.completion β
local notation "j₀" => rightInclusion (actualTwoCapOverlap x d S.completion)

private theorem read_original_point
    (q : P₀) (r : R₀)
    (he : j₀ q = ι₀ r) :
    q.val = g₀ r := by
  have hinj : Injective j₀ :=
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
  have h : q = r.val := hinj he
  exact congrArg Subtype.val h

private theorem uniformizer_value
    (p : Completion.Surface d.disk)
    (b : retained949Domain x d n S p)
    (v : Model 4) (hv : v ∈ retained949Domain x d n S p) :
    retained949Projection x d n S p b v =
      j₀ ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v, hv.2⟩ := by
  unfold retained949Projection Registry809.native949Extend
  rw [dite_eq_left hv]
  rfl

/- Recover an off-axis neighbourhood using the fact that the germ
   takes values in the physical complement. -/
private theorem uniformizer_germ
    (p : Completion.Surface d.disk) (b : retained949Domain x d n S p)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809NormalizedChart x d n S hn β p b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    let L := (Reentry983.retained950NativeGauge
      (Reentry984.retained984Weight x d n S p b.val)).symm
    let C := (S.atlas.charts p).chart
    ∀ᶠ y in 𝓝 z, L y ∈ OffAxisSource n C ∧
      (f y).val = uniformizingMap S.completion n C (L y) := by
  intro L C
  let K := retained809NormalizedChart x d n S hn β p b
  filter_upwards [K.domain_open.mem_nhds hz, hf] with y hy h
  obtain ⟨r, he, hg⟩ := h
  have hv : L y ∈ retained949Domain x d n S p := hy.1
  change retained949Projection x d n S p b (L y) = ι₀ r at he
  rw [uniformizer_value x d n S p b _ hv] at he
  have eq : uniformizingMap S.completion n C (L y) = (f y).val :=
    (read_original_point x d n S β _ r he).trans hg
  refine ⟨⟨hv.1, ?_⟩, eq.symm⟩
  rw [eq]
  exact (f y).property

private theorem uniformizer_metric
    (law : Retained1065NativeGramLaw x d n S)
    (p : Completion.Surface d.disk) (b : retained949Domain x d n S p)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809NormalizedChart x d n S hn β p b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    letI := S.completion.ambientCharts
    ∀ u v : Model 4,
      retained1029Tensor x d n S p (Reentry984.retained984Weight x d n S p b.val) z u v =
      S.metricData.metric.tensor (f z)
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm u))
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v)) := by
  let := S.completion.ambientCharts
  let a := Reentry984.retained984Weight x d n S p b.val
  let L := (Reentry983.retained950NativeGauge a).symm
  have h := uniformizer_germ x d n S hn β p b z f hz hf
  obtain ⟨U, hU, ho, hzU⟩ := mem_nhds_iff.mp h
  have gram := law p L f U ho z hzU (fun y hy => (hU hy).1)
    (fun y hy => (hU hy).2) L.differentiableAt
  rw [L.fderiv] at gram
  let J : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) f z
  let G : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := S.metricData.metric.tensor (f z)
  have he : retained1029Tensor x d n S p a z = bilinear1029Pullback J G := by
    apply gram_ext
    intro e i j
    exact (congrFun (congrFun gram i) j).symm
  intro u v
  exact congrArg (fun T : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ => T u v) he

/- The second branch first reads the ordinary ambient parametrization.
   Its domain checks include the target of the chart on the open piece. -/
private theorem ordinary_read
    (q : P₀) (v : Model 4)
    (hv : v ∈ (retained949RegularChart x d n S q).domain)
    (r : R₀) (he : (retained949RegularChart x d n S q).projection v = ι₀ r) :
    let P := retained949OrdinaryParameter x d n S q
    v ∈ P.source ∧ P v = g₀ r := by
  let := S.completion.ambientCharts
  have ht : v ∈ (chartAt (Model 4) q).target := hv.1
  refine ⟨⟨ht, trivial⟩, ?_⟩
  exact read_original_point x d n S β ((chartAt (Model 4) q).symm v) r he

set_option maxHeartbeats 800000 in
private theorem ordinary_parameter
    (q : P₀) (b : (retained949RegularChart x d n S q).domain)
    (v : Model 4) (y : Y₀)
    (hv : v ∈ (retained949RegularChart x d n S q).domain)
    (r : R₀) (he : (retained949RegularChart x d n S q).projection v = ι₀ r)
    (hy : g₀ r = y.val) :
    letI := S.completion.ambientCharts
    let e := ordinary1032Parameter x d n S q b
    v ∈ e.source ∧ e v = y := by
  let := S.completion.ambientCharts
  let P := retained949OrdinaryParameter x d n S q
  obtain ⟨hP, h⟩ := ordinary_read x d n S β q v hv r he
  have hval : P v = y.val := h.trans hy
  unfold ordinary1032Parameter
  dsimp only
  generalize_proofs hbase
  let j := SourceOpenInclusionSmooth001.openInclusionPartialDiffeomorph
    (𝓡 4) S.completion.complementOpen ⟨P b.val, hbase⟩
  refine ⟨⟨hP, ?_⟩, ?_⟩
  · change P v ∈ j.target
    rw [hval]
    exact j.map_source (show y ∈ j.source from trivial)
  change j.symm (P v) = y
  rw [hval]
  exact j.left_inv (show y ∈ j.source from trivial)

private theorem ordinary_germ
    (q : P₀) (b : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809OrdinaryNormalizedChart x d n S β q b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    letI := S.completion.ambientCharts
    let L := (Reentry983.retained950NativeGauge (retained809OrdinaryWeight x d n S q b.val)).symm
    let e := ordinary1032Parameter x d n S q b
    ∀ᶠ y in 𝓝 z, L y ∈ e.source ∧ e (L y) = f y := by
  let := S.completion.ambientCharts
  intro L e
  let K := retained809OrdinaryNormalizedChart x d n S β q b
  filter_upwards [K.domain_open.mem_nhds hz, hf] with y hy h
  obtain ⟨r, he, hg⟩ := h
  exact ordinary_parameter x d n S β q b (L y) (f y) hy.1 r he hg

private theorem ordinary_metric
    (q : P₀) (b : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809OrdinaryNormalizedChart x d n S β q b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    letI := S.completion.ambientCharts
    ∀ u v : Model 4, ordinary1032NormalizedTensor x d n S q b z u v =
      S.metricData.metric.tensor (f z)
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm u))
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v)) := by
  let := S.completion.ambientCharts
  let L := (Reentry983.retained950NativeGauge (retained809OrdinaryWeight x d n S q b.val)).symm
  let e := ordinary1032Parameter x d n S q b
  have h := ordinary_germ x d n S β q b z f hz hf
  have hz' : L z ∈ e.source := h.self_of_nhds.1
  have he : f =ᶠ[𝓝 z] e ∘ L := h.mono fun _ hy => hy.2.symm
  have h₁ : MDifferentiableAt (𝓡 4) (𝓡 4) e (L z) :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt (𝓡 4) (𝓡 4) L z :=
    mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
  have hd : mfderiv (𝓡 4) (𝓡 4) f z = mfderiv (𝓡 4) (𝓡 4) (e ∘ L) z :=
    he.mfderiv_eq
  rw [mfderiv_comp z h₁ h₂, mfderiv_eq_fderiv, L.fderiv] at hd
  intro u v
  rw [hd, he.eq_of_nhds]
  rfl

end Charts

/-- Pullback by any physical reading of either retained chart. The
    equality uses the original metric at the actual value of the germ. -/

theorem retainedChartsPullBackThePhysicalMetric :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    Retained1065NativeGramLaw x d n S →
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let inc := retainedOriginalInclusion x d S.completion β
    let g := retainedOriginalAmbientPoint x d S.completion β
    let K := normalized809Family x d n S hn β
    let P := ASDGeometry.Complement S.completion
    let pull := fun (f : Model 4 → P) (z u v : Model 4) =>
      S.metricData.metric.tensor (f z)
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm u))
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v))
    (∀ (p : Completion.Surface d.disk) (b : retained949Domain x d n S p),
      let C := K (Sum.inr (Sum.inr (Sum.inl ⟨p, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        ∀ u v, retained1029Tensor x d n S p
          (Reentry984.retained984Weight x d n S p b.val) z u v = pull f z u v) ∧
    (∀ (q : capAttachmentOriginalPiece x d S.completion)
      (b : (retained949RegularChart x d n S q).domain),
      let C := K (Sum.inr (Sum.inr (Sum.inr ⟨q, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        ∀ u v, ordinary1032NormalizedTensor x d n S q b z u v = pull f z u v) := by
  intro x d n S hn β law inc g K P pull
  constructor
  · intro p b C z hz f hf
    exact uniformizer_metric x d n S hn β law p b z f hz hf
  · intro q b C z hz f hf
    exact ordinary_metric x d n S β q b z f hz hf

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    Retained1065NativeGramLaw x d n S →
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let inc := retainedOriginalInclusion x d S.completion β
    let g := retainedOriginalAmbientPoint x d S.completion β
    let K := normalized809Family x d n S hn β
    let P := ASDGeometry.Complement S.completion
    let pull := fun (f : Model 4 → P) (z u v : Model 4) =>
      S.metricData.metric.tensor (f z)
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm u))
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v))
    (∀ (p : Completion.Surface d.disk) (b : retained949Domain x d n S p),
      let C := K (Sum.inr (Sum.inr (Sum.inl ⟨p, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        ∀ u v, retained1029Tensor x d n S p
          (Reentry984.retained984Weight x d n S p b.val) z u v = pull f z u v) ∧
    (∀ (q : capAttachmentOriginalPiece x d S.completion)
      (b : (retained949RegularChart x d n S q).domain),
      let C := K (Sum.inr (Sum.inr (Sum.inr ⟨q, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        ∀ u v, ordinary1032NormalizedTensor x d n S q b z u v = pull f z u v) := retainedChartsPullBackThePhysicalMetric.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsPullBackThePhysicalMetric
