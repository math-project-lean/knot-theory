import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl

open private realCovectorExteriorDerivativeWithin_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open private physicalCoord goodCorePatch_open physicalCoord_smooth_at
  physicalCoord_total_deriv physicalCoord_forward_inverse
  mem_closure_inter_open_of_mem core_mem_closure_interior from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private chartLift from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E" => Model 2
local notation "J" => 𝓘(ℝ, E)
local notation "I" => 𝓡∂ 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "chart" => CompletionOrientedNormalFrame.surfaceChart

section Local

variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d
local notation "TF" => TangentSpace (𝓡∂ 2)

private def ambientChartRow
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (t : Σ) (x : E) : E →L[ℝ] ℝ :=
  let L := Completion.surfaceMap d ∘ chart d t
  (b₀ (L x)).comp ((mfderiv J (𝓡 4) L x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

private def ambientCoreRow
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (p : Core) : TF p →L[ℝ] ℝ :=
  let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
  (b₀ (F p)).comp (mfderiv I (𝓡 4) F p)

set_option maxHeartbeats 6000000 in
private theorem chart_row_smooth
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2))
    (t : Σ) :
    ContDiffOn ℝ ∞ (ambientChartRow d b₀ t) (chart d t).source := by
  let χ := chart d t
  let L := Completion.surfaceMap d ∘ χ
  let U := χ.source
  have hU : IsOpen U := χ.open_source
  have hMap : ContMDiff (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) :=
    CompletionSurfaceSmoothEmbedding.surfaceMap_smooth d
  have hL : ContMDiffOn J (𝓡 4) ∞ L U :=
    hMap.comp_contMDiffOn (CompletionOrientedNormalFrame.surfaceChart_spec d t).2.2.1
  let TU := (Bundle.TotalSpace.proj : TangentBundle J E → E) ⁻¹' U
  have hTU : IsOpen TU :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace J : E → Type))
  have hLift : ContMDiffOn (𝓘(ℝ, E)).tangent (𝓡 4).tangent ∞
      (tangentMap J (𝓡 4) L) TU := by
    have hWithin := hL.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn p.proj hp)
      ((hL.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  apply contDiffOn_clm_apply.mpr
  intro v x hx
  let V : (y : E) → TangentSpace J y := fun _ => v
  let σ := fun y : E => (⟨y, V y⟩ : TangentBundle J E)
  have hσ : ContMDiffAt J (𝓘(ℝ, E)).tangent ∞ σ x := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact contDiffAt_const
  have hx' : σ x ∈ TU := hx
  have hT := (hLift.contMDiffAt (hTU.mem_nhds hx')).comp x hσ
  have hEval := hb.contMDiffAt.comp x hT
  exact hEval.contDiffAt.contDiffWithinAt

set_option maxHeartbeats 6000000 in
private theorem chart_row_value
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (t : Σ) (x : E) (hx : x ∈ (chart d t).source) (w : E) :
    ambientChartRow d b₀ t x w =
      b₀ (Completion.surfaceMap d (chart d t x))
        (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (chart d t x)
          (chartLift d t x w)) := by
  have hχ := ((CompletionOrientedNormalFrame.surfaceChart_spec d t).2.2.1.contMDiffAt
    ((chart d t).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hMap : ContMDiff (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) :=
    CompletionSurfaceSmoothEmbedding.surfaceMap_smooth d
  have hF := (hMap (chart d t x)).mdifferentiableAt (by simp)
  change b₀ _ (mfderiv J (𝓡 4) (Completion.surfaceMap d ∘ chart d t) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) = _
  rw [mfderiv_comp x hF hχ]; rfl

set_option maxHeartbeats 6000000 in
private theorem core_row_value
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (p : Core) (v : TF p) :
    ambientCoreRow d b₀ p v =
      b₀ (Completion.surfaceMap d (Completion.surfaceCore d p))
        (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) (Completion.surfaceCore d p)
          (mfderiv I (𝓡 2) (Completion.surfaceCore d) p v)) := by
  have hCore := ((G₀ d).surfaceCore_smooth p).mdifferentiableAt (by simp)
  have hMap : ContMDiff (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) :=
    CompletionSurfaceSmoothEmbedding.surfaceMap_smooth d
  have hF := (hMap (Completion.surfaceCore d p)).mdifferentiableAt (by simp)
  change b₀ _ (mfderiv I (𝓡 4) (Completion.surfaceMap d ∘ Completion.surfaceCore d) p v) = _
  rw [mfderiv_comp p hF hCore]; rfl

set_option maxHeartbeats 6000000 in
private theorem core_chart_pullback
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (t : Σ) (p : Core) (hp : p ∈ goodCorePatch d t) :
    ambientCoreRow d b₀ p =
      (ambientChartRow d b₀ t (physicalCoord d t p)).comp
        (mvfderiv I (physicalCoord d t) p) := by
  apply ContinuousLinearMap.ext
  intro v
  have hx : physicalCoord d t p ∈ (chart d t).source := (chart d t).symm.map_source hp
  have hχ : chart d t (physicalCoord d t p) = Completion.surfaceCore d p :=
    (chart d t).right_inv hp
  rw [ContinuousLinearMap.comp_apply, chart_row_value d b₀ t _ hx, core_row_value,
    physicalCoord_forward_inverse d t p hp, hχ]

set_option maxHeartbeats 6000000 in
private theorem core_row_smooth
    (b₀ : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2)) :
    ContMDiff I ((𝓡∂ 2).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, ambientCoreRow d b₀ p⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun p : Core => TF p →L[ℝ] Bundle.Trivial Core ℝ p))) := by
  intro p
  let t := Completion.surfaceCore d p
  have hp : p ∈ goodCorePatch d t :=
    (CompletionOrientedNormalFrame.surfaceChart_spec d t).2.1
  let g := physicalCoord d t
  let a := ambientChartRow d b₀ t
  have hg := physicalCoord_smooth_at d t hp
  have hc : ContMDiffAt J 𝓘(ℝ,E →L[ℝ] ℝ) ∞ a (g p) :=
    (((chart_row_smooth d b₀ hb t).contDiffAt
      ((chart d t).open_source.mem_nhds ((chart d t).symm.map_source hp))).contMDiffAt)
  have hD := hg.mfderiv_const (m := ∞) (by simp)
  have hP := (hc.comp p hg).clm_comp hD
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, hP.congr_of_eventuallyEq ?_⟩
  filter_upwards [(goodCorePatch_open d t).mem_nhds hp] with q hq
  apply ContinuousLinearMap.ext
  intro v
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    TangentBundle.continuousLinearMapAt_model_space]
  let w : TF q := (trivializationAt E TF p).symmL ℝ q v
  change (Bundle.Trivial.trivialization (PuncturedSource d) ℝ).continuousLinearMapAt ℝ q
      (ambientCoreRow d b₀ q w) =
    (a (g q)) ((1 : E →L[ℝ] E) (mfderiv I J (physicalCoord d t) q w))
  rw [core_chart_pullback d b₀ t q hq]
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rfl

set_option maxHeartbeats 6000000 in
private theorem intrinsic_pair_on_patch
    (a : Σ) (H : ∀ p : Core, TF p →L[ℝ] ℝ) (A : E → E →L[ℝ] ℝ)
    (hSmooth : ContDiffOn ℝ ∞ A (chart d a).source)
    (hRead : ∀ p ∈ goodCorePatch d a,
      H p = (A (physicalCoord d a p)).comp (mvfderiv I (physicalCoord d a) p))
    (p : Core) (hp : p ∈ goodCorePatch d a) :
    ∀ v : Fin 2 → TF p,
    let D := mvfderiv I (physicalCoord d a) p
    properSourceIntrinsicExteriorDerivative d H p v =
      fderiv ℝ A (physicalCoord d a p) (D (v 0)) (D (v 1)) -
      fderiv ℝ A (physicalCoord d a p) (D (v 1)) (D (v 0)) := by
  let S : Set E := PuncturedSource d
  let x : E := p
  let τ := properSourceTotalization d p
  let g := physicalCoord d a ∘ τ
  let B := properSourceCovectorInclusionCoordinate d p H
  have hτp : properSourceTotalization d p x = p := properSourceTotalization_coe d p p
  have hτ := properSourceTotalization_contMDiffOn d p x p.property
  have hτgood : properSourceTotalization d p x ∈ goodCorePatch d a := by
    rw [hτp]
    exact hp
  have hChart : τ ⁻¹' goodCorePatch d a ∈ 𝓝[S] x :=
    hτ.continuousWithinAt.preimage_mem_nhdsWithin
      ((goodCorePatch_open d a).mem_nhds hτgood)
  obtain ⟨U₀, hU₀, hsU₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hChart
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  let T := S ∩ U
  have hU' : ∀ z ∈ T, τ z ∈ goodCorePatch d a := by
    intro z hz
    exact hsU₀ ⟨hUsub hz.2, hz.1⟩
  have hT : UniqueDiffOn ℝ T :=
    fun z hz => (properSourceCarrier_uniqueDiffOn d z hz.1).inter (hU.mem_nhds hz.2)
  have hxT : x ∈ T := ⟨p.property, hxU⟩
  have hxC : x ∈ closure (interior T) :=
    closure_mono (interior_maximal (by
      intro z hz
      exact ⟨interior_subset hz.1, hz.2⟩) (isOpen_interior.inter hU))
      (mem_closure_inter_open_of_mem (core_mem_closure_interior d x p.property) hU hxU)
  have hg : ContDiffWithinAt ℝ ∞ g T x :=
    ((physicalCoord_smooth_at d a (hU' x hxT)).comp_contMDiffWithinAt x hτ).contDiffWithinAt.mono
      inter_subset_left
  have hSource : g x ∈ (chart d a).source := (chart d a).symm.map_source (hU' x hxT)
  have hA : ContDiffWithinAt ℝ ∞ A Set.univ (g x) :=
    (hSmooth.contDiffAt
      ((chart d a).open_source.mem_nhds hSource)).contDiffWithinAt
  have hB : EqOn B (fun z => (A (g z)).comp (fderivWithin ℝ g T z)) T := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    have hd := physicalCoord_total_deriv d a p z hz.1 (hU' z hz) w
    change B z w = A (g z) (fderivWithin ℝ g T z w)
    rw [fderivWithin_inter (hU.mem_nhds hz.2), hd]
    change H (τ z) ((properSourceInclusionEquiv d (τ z)).symm w) = _
    rw [hRead (τ z) (hU' z hz)]; rfl
  have hPull := realCovectorExteriorDerivativeWithin_pullback A g T Set.univ x
    hA hg hT uniqueDiffWithinAt_univ hxT hxC (mapsTo_univ _ _)
  let P := fun z => (A (g z)).comp (fderivWithin ℝ g T z)
  have hDB0 : fderivWithin ℝ B T x = fderivWithin ℝ B S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hDB1 : fderivWithin ℝ B T x = fderivWithin ℝ P T x :=
    fderivWithin_congr hB (hB hxT)
  have hDB : fderivWithin ℝ B S x = fderivWithin ℝ P T x :=
    hDB0.symm.trans hDB1
  have hDg : fderivWithin ℝ g T x = fderivWithin ℝ g S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hext : realCovectorExteriorDerivativeWithin B S x =
      (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
        (fderivWithin ℝ g S x) := by
    calc
      realCovectorExteriorDerivativeWithin B S x =
          realCovectorExteriorDerivativeWithin P T x := by
        unfold realCovectorExteriorDerivativeWithin
        rw [hDB]
      _ = (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
            (fderivWithin ℝ g T x) := hPull
      _ = _ := by rw [hDg]
  intro v
  let W := properSourceInclusionEquiv d p
  let V : Fin 2 → E := fun i => W (v i)
  have hh := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V) hext
  change realCovectorExteriorDerivativeWithin B S x V =
    realCovectorExteriorDerivativeWithin A Set.univ (g x)
      (fun i => fderivWithin ℝ g S x (V i)) at hh
  simp only [realCovectorExteriorDerivativeWithin_apply A, fderivWithin_univ] at hh
  have hi := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V)
    (properSourceIntrinsicExteriorDerivative_inclusion d H p p)
  change properSourceIntrinsicExteriorDerivative d H p
    (fun i => W.symm (W (v i))) = realCovectorExteriorDerivativeWithin B S x V at hi
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hi
  have hd (i : Fin 2) : fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (v i) := by
    have h := physicalCoord_total_deriv d a p x p.property (hU' x hxT) (V i)
    dsimp only at h
    rw [hτp] at h
    change fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (W.symm (W (v i))) at h
    rw [W.symm_apply_apply] at h
    exact h
  rw [hi, hh]
  simp only [hd, show g x = physicalCoord d a p from congrArg (physicalCoord d a) hτp]

end Local

set_option maxHeartbeats 8000000 in
theorem ambient_covector_pullback_has_its_intrinsic_physical_core_curl :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ t : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d t
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let a := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let A := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let g := χ.symm ∘ Completion.surfaceCore d
    ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, Model 2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, A p⟩ : TotalSpace (Model 2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d =>
          TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
    ContDiffOn ℝ ∞ a χ.source ∧
    ∀ p ∈ goodCorePatch d t,
    let D := mvfderiv (𝓡∂ 2) g p
    A p = (a (g p)).comp D ∧
    properSourceIntrinsicExteriorDerivative d A p =
      (realCovectorExteriorDerivativeWithin a Set.univ (g p)).compContinuousLinearMap D ∧
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      properSourceIntrinsicExteriorDerivative d A p v =
        fderiv ℝ a (g p) (D (v 0)) (D (v 1)) -
        fderiv ℝ a (g p) (D (v 1)) (D (v 0)) := by
  intro K d
  let G := G₀ d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro b₀ hb t
  let g := physicalCoord d t
  let a := ambientChartRow d b₀ t
  let A := ambientCoreRow d b₀
  have ha := chart_row_smooth d b₀ hb t
  have hA := core_chart_pullback d b₀ t
  refine ⟨core_row_smooth d b₀ hb, ha, ?_⟩
  intro p hp
  have hPair := intrinsic_pair_on_patch d t A a ha hA p hp
  refine ⟨hA p hp, ?_, hPair⟩
  apply ContinuousAlternatingMap.ext
  intro v
  change properSourceIntrinsicExteriorDerivative d A p v =
    realCovectorExteriorDerivativeWithin a Set.univ (g p)
      (fun i => mvfderiv I g p (v i))
  rw [realCovectorExteriorDerivativeWithin_apply, fderivWithin_univ]
  exact hPair v

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ t : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d t
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let a := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let A := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let g := χ.symm ∘ Completion.surfaceCore d
    ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, Model 2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, A p⟩ : TotalSpace (Model 2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d =>
          TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
    ContDiffOn ℝ ∞ a χ.source ∧
    ∀ p ∈ goodCorePatch d t,
    let D := mvfderiv (𝓡∂ 2) g p
    A p = (a (g p)).comp D ∧
    properSourceIntrinsicExteriorDerivative d A p =
      (realCovectorExteriorDerivativeWithin a Set.univ (g p)).compContinuousLinearMap D ∧
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      properSourceIntrinsicExteriorDerivative d A p v =
        fderiv ℝ a (g p) (D (v 0)) (D (v 1)) -
        fderiv ℝ a (g p) (D (v 1)) (D (v 0)) := ambient_covector_pullback_has_its_intrinsic_physical_core_curl

end KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl
