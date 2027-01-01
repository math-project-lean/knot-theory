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

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsUseThePhysicalOrientation

universe u

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation

/- The linear map of the reparametrization is conjugate to the original
   axis frame, so that the determinant is the prescribed sign. -/
private theorem gauge_sign (a : ℝ) :
    (Reentry983.retained950NativeGauge a).symm.toContinuousLinearMap.det =
      Reentry983.axis953Sign a := by
  exact (LinearMap.det_conj (Reentry983.axis953Frame a).symm.toLinearEquiv.toLinearMap
    Reentry983.original891SourceFrame.toLinearEquiv).trans
      (Reentry983.axis953_frame_symm_det a)

private theorem eval_basis (A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ)
    (B : Model 4 →L[ℝ] Model 4) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    A (fun i => B (e i)) = B.det * A e := by
  intro e
  let b := e.toBasis
  let T := A.toAlternatingMap
  change T (B.toLinearMap ∘ b) = LinearMap.det B.toLinearMap * T b
  calc
    _ = (T b • b.det) (B.toLinearMap ∘ b) :=
      congrArg (fun F : Model 4 [⋀^Fin 4]→ₗ[ℝ] ℝ => F (B.toLinearMap ∘ b))
        (AlternatingMap.eq_smul_basis_det b T)
    _ = _ := by
      change T b * b.det (B.toLinearMap ∘ b) = _
      rw [b.det_comp, b.det_self, mul_one, mul_comm]

/- An ambient parametrization precomposed with a smooth map from the model. -/
private theorem parameter_comp {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (O : SmoothOrientation M) (e : Model 4 → M) (c : Model 4 → Model 4)
    (z : Model 4) (he : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e (c z))
    (hc : ContDiffAt ℝ ∞ c z) :
    nativeOrientationParameterCoefficient O (e ∘ c) z =
      (fderiv ℝ c z).det * nativeOrientationParameterCoefficient O e (c z) := by
  have hcm : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c z := contMDiffAt_iff_contDiffAt.mpr hc
  unfold nativeOrientationParameterCoefficient nativeOrientationParameterTangent
  rw [mfderiv_comp z (he.mdifferentiableAt (by simp)) (hcm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact eval_basis ((O.topForm (e (c z))).compContinuousLinearMap
    (nativeOrientationParameterTangent e (c z))) (fderiv ℝ c z)

private theorem parameter_congr {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (O : SmoothOrientation M) (f g : Model 4 → M) (z : Model 4)
    (h : f =ᶠ[𝓝 z] g) :
    nativeOrientationParameterCoefficient O f z =
      nativeOrientationParameterCoefficient O g z := by
  have hd : mfderiv (𝓡 4) (𝓡 4) f z = mfderiv (𝓡 4) (𝓡 4) g z := h.mfderiv_eq
  unfold nativeOrientationParameterCoefficient nativeOrientationParameterTangent
  rw [hd, h.eq_of_nhds]

private theorem off_axis_projection {K : Representative} {D : ImmersedDisk K}
    (G : Completion.Geometry D) (n : ℕ) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ OffAxisSource n C) :
    normalProjection z ≠ 0 := by
  intro h
  apply hz.2
  apply (C.surface_iff _ hz.1).mpr
  have hzero : NormalCone.coverMap n (0 : E2) = 0 := by simp [NormalCone.coverMap]
  simp [normalUniformizingCoordinates, h, hzero, tangentialProjection,
    EuclideanSpace.basisFun_apply]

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

/- Use the actual open inclusion to compare the two top forms. Smoothness
   of the ambient representative gives smoothness into the complement. -/
set_option maxHeartbeats 900000 in
private theorem physical_reading
    (z : Model 4) (f : Model 4 → Y₀) (g : Model 4 → Completion.Ambient d.disk)
    (h : Subtype.val ∘ f =ᶠ[𝓝 z] g) :
    letI := S.completion.ambientCharts
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ g z →
    0 < nativeOrientationParameterCoefficient S.completion.ambientOrientation g z →
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let := S.completion.ambientCharts
  intro hg hp J
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z :=
    (ContMDiffAt.subtypeVal_comp_iff S.completion.complementOpen f z).mp
      (hg.congr_of_eventuallyEq h)
  have hj : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : Y₀ → Completion.Ambient d.disk) :=
    contMDiff_subtype_val (U := S.completion.complementOpen)
  rw [← parameter_congr S.completion.ambientOrientation _ _ z h] at hp
  unfold nativeOrientationParameterCoefficient nativeOrientationParameterTangent at hp
  rw [mfderiv_comp z ((hj (f z)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))] at hp
  exact hp

private theorem reframe_positive
    (a : ℝ) (z : Model 4) (f : Model 4 → Y₀) (g : Model 4 → Completion.Ambient d.disk) :
    letI := S.completion.ambientCharts
    let L := (Reentry983.retained950NativeGauge a).symm
    Subtype.val ∘ f =ᶠ[𝓝 z] g ∘ L →
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ g (L z) →
    0 < Reentry983.axis953Sign a *
      nativeOrientationParameterCoefficient S.completion.ambientOrientation g (L z) →
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let := S.completion.ambientCharts
  intro L h hg hp
  apply physical_reading x d n S z f (g ∘ L) h
  · exact hg.comp z (contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt)
  rw [parameter_comp _ _ _ z hg L.contDiff.contDiffAt, L.fderiv, gauge_sign]
  exact hp

set_option maxHeartbeats 900000 in
private theorem uniformizer_positive
    (p : Completion.Surface d.disk) (b : retained949Domain x d n S p)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809NormalizedChart x d n S hn β p b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    letI := S.completion.ambientCharts
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let := S.completion.ambientCharts
  let a := Reentry984.retained984Weight x d n S p b.val
  let L := (Reentry983.retained950NativeGauge a).symm
  let C := (S.atlas.charts p).chart
  let c := normalUniformizingCoordinates n
  have h := uniformizer_germ x d n S hn β p b z f hz hf
  have hmem : L z ∈ OffAxisSource n C := h.self_of_nhds.1
  have hne := off_axis_projection S.completion n C (L z) hmem
  have hc : ContDiffAt ℝ ∞ c (L z) := normalUniformizingCoordinates_contDiffAt n hne
  have he : ContMDiffAt (𝓡 4) (𝓡 4) ∞ C.chart (c (L z)) :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hmem.1)
  apply reframe_positive x d n S a z f (C.chart ∘ c) (h.mono fun _ hy => hy.2)
  · exact he.comp (L z) (contMDiffAt_iff_contDiffAt.mpr hc)
  rw [parameter_comp _ _ _ _ he hc, mul_left_comm]
  exact mul_pos (actualNormalUniformizing_det_fderiv_pos n hn (L z) hne)
    (retained809_normalized_positive x d n S hn β p b z hz)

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

private theorem ordinary_positive
    (q : P₀) (b : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (f : Model 4 → Y₀)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (retained809OrdinaryNormalizedChart x d n S β q b).projection y = ι₀ r ∧
      g₀ r = (f y).val) :
    letI := S.completion.ambientCharts
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let := S.completion.ambientCharts
  let a := retained809OrdinaryWeight x d n S q b.val
  let L := (Reentry983.retained950NativeGauge a).symm
  let P := retained949OrdinaryParameter x d n S q
  let K := retained809OrdinaryNormalizedChart x d n S β q b
  have h : ∀ᶠ y in 𝓝 z, L y ∈ P.source ∧ (f y).val = P (L y) := by
    filter_upwards [K.domain_open.mem_nhds hz, hf] with y hy h
    obtain ⟨r, he, hg⟩ := h
    obtain ⟨hmem, heq⟩ := ordinary_read x d n S β q (L y) hy.1 r he
    exact ⟨hmem, hg.symm.trans heq.symm⟩
  apply reframe_positive x d n S a z f P (h.mono fun _ hy => hy.2)
  · exact P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds h.self_of_nhds.1)
  exact retained809_ordinary_normalized_positive x d n S β q b z hz

end Charts

/-- The two retained normalized chart families induce the physical orientation
    on the complement wherever their projection has a physical reading. -/

theorem retainedChartsUseThePhysicalOrientation :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let inc := retainedOriginalInclusion x d S.completion β
    let g := retainedOriginalAmbientPoint x d S.completion β
    let K := normalized809Family x d n S hn β
    let P := ASDGeometry.Complement S.completion
    let positive := fun (f : Model 4 → P) (z : Model 4) =>
      let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
      0 < ASDGeometry.orientationForm S.completion (f z)
        (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (∀ (p : Completion.Surface d.disk) (b : retained949Domain x d n S p),
      let C := K (Sum.inr (Sum.inr (Sum.inl ⟨p, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        positive f z) ∧
    (∀ (q : capAttachmentOriginalPiece x d S.completion)
      (b : (retained949RegularChart x d n S q).domain),
      let C := K (Sum.inr (Sum.inr (Sum.inr ⟨q, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        positive f z) := by
  intro x d n S hn β inc g K P positive
  constructor
  · intro p b C z hz f hf
    exact uniformizer_positive x d n S hn β p b z f hz hf
  · intro q b C z hz f hf
    exact ordinary_positive x d n S β q b z f hz hf

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ),
    letI := originalNativeFilledAttachmentTopology x d S.completion
    letI := S.completion.ambientCharts
    let inc := retainedOriginalInclusion x d S.completion β
    let g := retainedOriginalAmbientPoint x d S.completion β
    let K := normalized809Family x d n S hn β
    let P := ASDGeometry.Complement S.completion
    let positive := fun (f : Model 4 → P) (z : Model 4) =>
      let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
      0 < ASDGeometry.orientationForm S.completion (f z)
        (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (∀ (p : Completion.Surface d.disk) (b : retained949Domain x d n S p),
      let C := K (Sum.inr (Sum.inr (Sum.inl ⟨p, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        positive f z) ∧
    (∀ (q : capAttachmentOriginalPiece x d S.completion)
      (b : (retained949RegularChart x d n S q).domain),
      let C := K (Sum.inr (Sum.inr (Sum.inr ⟨q, b⟩)))
      ∀ z ∈ C.domain, ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r, C.projection y = inc r ∧ g r = (f y).val) →
        positive f z) := retainedChartsUseThePhysicalOrientation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsUseThePhysicalOrientation
