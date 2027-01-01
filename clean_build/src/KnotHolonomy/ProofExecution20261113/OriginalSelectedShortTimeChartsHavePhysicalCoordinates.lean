import KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 400000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates

universe u

open KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

section Charts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ)

local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "R₀" => retainedOriginalOpen x d S.completion β
local notation "P₀" => capAttachmentOriginalPiece x d S.completion
local notation "ι₀" => retainedOriginalInclusion x d S.completion β
local notation "g₀" => retainedOriginalAmbientPoint x d S.completion β
local notation "j₀" => rightInclusion (actualTwoCapOverlap x d S.completion)

/- Both alternatives are statements on open neighbourhoods in the full
   model.  In the second alternative the image stays off the original
   surface throughout that neighbourhood. -/
private def Reads
    (π : Model 4 → X₀)
    (z : Model 4) (r : R₀) : Prop :=
  letI := S.completion.ambientCharts
  let g := g₀
  let inc := ι₀;
    (∃ (p : Completion.Surface d.disk) (L : Model 4 ≃L[ℝ] Model 4),
      ∀ᶠ y in 𝓝 z,
        L y ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
          ∃ r', π y = inc r' ∧
            g r' = uniformizingMap S.completion n (S.atlas.charts p).chart (L y)) ∨
    (g r ∉ range (Completion.surfaceMap d.disk) ∧
      ∃ (b : Completion.Ambient d.disk) (L : Model 4 ≃L[ℝ] Model 4),
        ∀ᶠ y in 𝓝 z,
          L y ∈ (chartAt (Model 4) b).target ∧
            ∃ r', π y = inc r' ∧
              g r' = (chartAt (Model 4) b).symm (L y) ∧
              g r' ∉ range (Completion.surfaceMap d.disk))

/- First remove the domain restriction of continuity at the centre.
   We never need to invert a possibly ramified native projection. -/
private theorem near_retained
    (C : Registry809.Native949ChartData X₀)
    (z : Model 4) (hz : z ∈ C.domain)
    (r : R₀) (he : C.projection z = ι₀ r) :
    ∀ᶠ y in 𝓝 z, y ∈ C.domain ∧ ∃ r' : R₀, C.projection y = ι₀ r' := by
  have hdom := C.domain_open.mem_nhds hz
  have hc : ContinuousAt C.projection z :=
    (C.projection_continuous z hz).continuousAt hdom
  have ho : IsOpen (range ι₀) :=
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion β).isOpen_range
  have hp : C.projection z ∈ range ι₀ := ⟨r, he.symm⟩
  have him : ∀ᶠ y in 𝓝 z, C.projection y ∈ range ι₀ :=
    hc (ho.mem_nhds hp)
  filter_upwards [hdom, him] with y hy hm
  obtain ⟨r', hr'⟩ := hm
  exact ⟨hy, r', hr'.symm⟩

private theorem read_original_point
    (q : P₀) (r : R₀)
    (he : j₀ q = ι₀ r) :
    g₀ r = q.val := by
  have hinj : Injective j₀ :=
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
  have h : q = r.val := hinj he
  exact congrArg Subtype.val h.symm

private theorem off_original_surface
    (r : R₀) (h : ι₀ r ∉ actualTwoCapDivisor x d S.completion) :
    g₀ r ∉ range (Completion.surfaceMap d.disk) := by
  intro hm
  apply h
  right
  have hdiv : r.val ∈ twoCapOriginalDivisor x d S.completion := hm
  exact ⟨r.val, hdiv, rfl⟩

/- On a genuine uniformizing domain the total extension uses its value
   at the input. Its arbitrary value outside the domain is irrelevant. -/
private theorem uniformizer_value
    (p : Completion.Surface d.disk)
    (b : retained949Domain x d n S p)
    (v : Model 4) (hv : v ∈ retained949Domain x d n S p) :
    retained949Projection x d n S p b v =
      j₀ ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v, hv.2⟩ := by
  unfold retained949Projection Registry809.native949Extend
  rw [dite_eq_left hv]
  rfl

private theorem uniformizer_read
    (p : Completion.Surface d.disk)
    (b : retained949Domain x d n S p)
    (v : Model 4)
    (hv : v ∈ (retained949Chart x d n hn S p b).domain)
    (r : R₀)
    (he : (retained949Chart x d n hn S p b).projection v = ι₀ r) :
    v ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
      g₀ r = uniformizingMap S.completion n (S.atlas.charts p).chart v := by
  change v ∈ retained949Domain x d n S p at hv
  change retained949Projection x d n S p b v = ι₀ r at he
  rw [uniformizer_value x d n S p b v hv] at he
  exact ⟨hv.1, read_original_point x d n S β _ r he⟩

private theorem normalized_uniformizer
    (p : Completion.Surface d.disk)
    (b : retained949Domain x d n S p)
    (z : Model 4)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p b).domain)
    (r : R₀)
    (he : (retained809NormalizedChart x d n S hn β p b).projection z = ι₀ r) :
    Reads x d n S β (retained809NormalizedChart x d n S hn β p b).projection z r := by
  let C := retained809NormalizedChart x d n S hn β p b
  let a := Reentry984.retained984Weight x d n S p b.val
  let L := (Reentry983.retained950NativeGauge a).symm
  unfold Reads
  left
  refine ⟨p, L, ?_⟩
  filter_upwards [near_retained x d n S β C z hz r he] with y hy
  obtain ⟨hdom, r', hr'⟩ := hy
  have hv : L y ∈ (retained949Chart x d n hn S p b).domain := hdom.1
  have h := uniformizer_read x d n S hn β p b (L y) hv r' hr'
  exact ⟨h.1, r', hr', h.2⟩

/- The regular chart is a restriction of the inverse of a lifted
   subtype chart. First read the target and inverse on the open subtype,
   then remove that subtype by the chart restriction identity. -/
private theorem subtype_inverse
    (q : P₀) (v : Model 4) :
    letI := S.completion.ambientCharts
    v ∈ (chartAt (Model 4) q).target →
      v ∈ (chartAt (Model 4) q.val).target ∧
      ((chartAt (Model 4) q).symm v).val =
        (chartAt (Model 4) q.val).symm v := by
  let := S.completion.ambientCharts
  intro hv
  rw [TopologicalSpace.Opens.chartAt_eq] at hv ⊢
  exact ⟨hv.1, OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv⟩

private theorem regular_restriction
    (q : P₀) (v : Model 4)
    (hv : v ∈ (retained949RegularChart x d n S q).domain) :
    letI := S.completion.ambientCharts
    v ∈ (chartAt (Model 4) q).target ∧
    (retained949RegularChart x d n S q).projection v =
      j₀ ((chartAt (Model 4) q).symm v) ∧
    (retained949RegularChart x d n S q).projection v ∉
      actualTwoCapDivisor x d S.completion := by
  let := S.completion.ambientCharts
  exact ⟨hv.1, rfl, hv.2⟩

private theorem regular_read
    (q : P₀) (v : Model 4)
    (hv : v ∈ (retained949RegularChart x d n S q).domain)
    (r : R₀)
    (he : (retained949RegularChart x d n S q).projection v = ι₀ r) :
    letI := S.completion.ambientCharts
    v ∈ (chartAt (Model 4) q.val).target ∧
    g₀ r = (chartAt (Model 4) q.val).symm v ∧
    g₀ r ∉ range (Completion.surfaceMap d.disk) := by
  let := S.completion.ambientCharts
  obtain ⟨ht, hp, hdiv⟩ := regular_restriction x d n S q v hv
  obtain ⟨ht', hi⟩ := subtype_inverse x d n S q v ht
  refine ⟨ht', ?_, ?_⟩
  · have h := read_original_point x d n S β _ r (hp.symm.trans he)
    exact h.trans hi
  · apply off_original_surface x d n S β r
    rw [← he]
    exact hdiv

private theorem normalized_regular
    (q : P₀) (b : (retained949RegularChart x d n S q).domain)
    (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (r : R₀)
    (he : (retained809OrdinaryNormalizedChart x d n S β q b).projection z = ι₀ r) :
    Reads x d n S β (retained809OrdinaryNormalizedChart x d n S β q b).projection z r := by
  let C := retained809OrdinaryNormalizedChart x d n S β q b
  let a := retained809OrdinaryWeight x d n S q b.val
  let L := (Reentry983.retained950NativeGauge a).symm
  unfold Reads
  right
  constructor
  · have hv : L z ∈ (retained949RegularChart x d n S q).domain := hz.1
    exact (regular_read x d n S β q (L z) hv r he).2.2
  refine ⟨q.val, L, ?_⟩
  filter_upwards [near_retained x d n S β C z hz r he] with y hy
  obtain ⟨hdom, r', hr'⟩ := hy
  have hv : L y ∈ (retained949RegularChart x d n S q).domain := hdom.1
  have h := regular_read x d n S β q (L y) hv r' hr'
  exact ⟨h.1, r', hr', h.2⟩

private theorem family_read
    (r : R₀) (ht : actualAttachedTime d.disk (g₀ r) ≤ 2)
    (j : Normalized809Index x d n S)
    (z : Model 4)
    (hz : z ∈ (normalized809Family x d n S hn β j).domain)
    (he : (normalized809Family x d n S hn β j).projection z = ι₀ r) :
    Reads x d n S β (normalized809Family x d n S hn β j).projection z r := by
  obtain ⟨k, hk⟩ := shortTimeIndexIsRetained.{u} x d n S hn β r ht j z he
  subst j
  cases k with
  | inl pb =>
    exact normalized_uniformizer x d n S hn β pb.1 pb.2 z hz r he
  | inr qb =>
    exact normalized_regular x d n S β qb.1 qb.2 z hz r he

end Charts

/-- The actual finite atlas at short time reads either an original
    uniformizer or an ordinary inverse ambient chart off the surface.
    The same linear change of frame works on a full neighbourhood. -/
theorem selectedShortTimePhysicalCoordinates :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (A : GG06Data x d n S hn),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let T := Reentry1023.selected1023Atlas x d n S hn A
    let g := retainedOriginalAmbientPoint x d S.completion A.beta
    let inc := retainedOriginalInclusion x d S.completion A.beta
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
    (∃ (p : Completion.Surface d.disk) (L : Model 4 ≃L[ℝ] Model 4),
      ∀ᶠ y in 𝓝 z,
        L y ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
          ∃ r', T.projection i y = inc r' ∧
            g r' = uniformizingMap S.completion n (S.atlas.charts p).chart (L y)) ∨
    (g r ∉ range (Completion.surfaceMap d.disk) ∧
      ∃ (b : Completion.Ambient d.disk) (L : Model 4 ≃L[ℝ] Model 4),
        ∀ᶠ y in 𝓝 z,
          L y ∈ (chartAt (Model 4) b).target ∧
            ∃ r', T.projection i y = inc r' ∧
              g r' = (chartAt (Model 4) b).symm (L y) ∧
              g r' ∉ range (Completion.surfaceMap d.disk)) := by
  intro x d n S hn A T g inc i z hz r he ht
  exact family_read x d n S hn A.beta r ht (A.finite.index i) z hz he

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (A : GG06Data x d n S hn),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let T := Reentry1023.selected1023Atlas x d n S hn A
    let g := retainedOriginalAmbientPoint x d S.completion A.beta
    let inc := retainedOriginalInclusion x d S.completion A.beta
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
    (∃ (p : Completion.Surface d.disk) (L : Model 4 ≃L[ℝ] Model 4),
      ∀ᶠ y in 𝓝 z,
        L y ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
          ∃ r', T.projection i y = inc r' ∧
            g r' = uniformizingMap S.completion n (S.atlas.charts p).chart (L y)) ∨
    (g r ∉ range (Completion.surfaceMap d.disk) ∧
      ∃ (b : Completion.Ambient d.disk) (L : Model 4 ≃L[ℝ] Model 4),
        ∀ᶠ y in 𝓝 z,
          L y ∈ (chartAt (Model 4) b).target ∧
            ∃ r', T.projection i y = inc r' ∧
              g r' = (chartAt (Model 4) b).symm (L y) ∧
              g r' ∉ range (Completion.surfaceMap d.disk)) := selectedShortTimePhysicalCoordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedShortTimeChartsHavePhysicalCoordinates
