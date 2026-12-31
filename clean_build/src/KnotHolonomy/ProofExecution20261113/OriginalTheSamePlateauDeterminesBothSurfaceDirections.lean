import KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open MeasureTheory
open scoped BigOperators
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open ASDGeometry ASDAdjoint
open OriginalNativeCorePairSuppliesItsActualCompletedAxisCurvature
open OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open OriginalProperSourceCurrentReferenceStokes OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private ordered_evaluation from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
open private projectionZero from
  KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms

open CompletionOrientedNormalFrame
open private hx hx_base hx_axis Raw Coeff e₀ e₁ from
  KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections

universe u

private def front : Model 2 →L[ℝ] Model 4 := LinearMap.toContinuousLinearMap {
  toFun := hx
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hx]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hx] }

private theorem area_eval (β : Model 2 [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → Model 2) :
    β u = β basis2 * physicalSourceArea u := by
  have h : physicalSourceArea basis2 = 1 := by
    rw [physicalSourceArea_apply]
    norm_num [basis2]
  rw [ordered_evaluation β u, ordered_evaluation physicalSourceArea u,h,one_mul]

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}

private def PairRead (R : Raw.{u} d ν ω₀) (F' : ASDClosedGraph.TwoForm R.bundle)
    (V : Set (Completion.Ambient d)) (k : Coeff d) : Prop :=
  ∀ (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart),
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    q.val ∈ V →
      (nativeAxisFirstRead (C.fiberIsometry z
        (F' q ![coverTangent ν C.chart z (hx e₀),coverTangent ν C.chart z (hx e₁)]))).im =
        k t (baseCoordinates z.val)

private theorem regular_horizontal (R : Raw.{u} d ν ω₀) (F' : ASDClosedGraph.TwoForm R.bundle)
    (V : Set (Completion.Ambient d)) (k : Coeff d) (hp : PairRead R F' V k)
    (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart) :
    let C := R.atlas.charts t
    let q := coverPoint ν C.chart z
    q.val ∈ V → ∀ u : Fin 2 → Model 2,
      (nativeAxisFirstRead (C.fiberIsometry z
        (F' q (fun i => coverTangent ν C.chart z (hx (u i)))))).im =
        k t (baseCoordinates z.val) * physicalSourceArea u := by
  intro C q hq u
  let J := coverTangent ν C.chart z
  let T := Complex.imCLM.comp (nativeAxisFirstRead.comp
    (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap)
  let β := T.compContinuousAlternatingMap ((F' q).compContinuousLinearMap (J.comp front))
  have hu : (fun i => J (hx (basis2 i))) = ![J (hx e₀),J (hx e₁)] := by
    funext i
    fin_cases i <;> simp [e₀,e₁,basis2,EuclideanSpace.basisFun_apply]
  have hb : β basis2 = k t (baseCoordinates z.val) := by
    change T (F' q (fun i => J (hx (basis2 i)))) = _
    rw [hu]
    exact hp t z hq
  exact (area_eval β u).trans (congrArg (fun x : ℝ => x * physicalSourceArea u) hb)

private def approach (a : Model 2) (δ : ℝ) : Model 4 :=
  hx a + δ • EuclideanSpace.basisFun (Fin 4) ℝ 2

private theorem approach_base (a : Model 2) (δ : ℝ) :
    baseCoordinates (approach a δ) = a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [approach,hx,baseCoordinates,EuclideanSpace.basisFun_apply]

private theorem approach_regular (a : Model 2) (δ : ℝ) (h : δ ≠ 0) :
    normalProjection (approach a δ) ≠ 0 := by
  intro he
  apply h
  simpa [approach,hx,EuclideanSpace.basisFun_apply] using ((projectionZero _).mp he).1

private theorem approach_tendsto (a : Model 2) :
    Tendsto (approach a) (𝓝[≠] (0 : ℝ)) (𝓝 (hx a)) := by
  have h : Continuous (approach a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hz : approach a 0 = hx a := by simp [approach]
  have ht : Tendsto (approach a) (𝓝[≠] (0 : ℝ)) (𝓝 (approach a 0)) :=
    (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rwa [hz] at ht

private abbrev AxisField := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel

/-- The radius ray stays over precisely the same base coordinate. In particular
no continuity assumption on k and no alternating assumption on f are needed. -/
private theorem axis_horizontal (R : Raw.{u} d ν ω₀) (F' : ASDClosedGraph.TwoForm R.bundle)
    (V : Set (Completion.Ambient d)) (hV : IsOpen V) (k : Coeff d)
    (hp : PairRead R F' V k) (hν : 0 < ν) (t : Completion.Surface d) :
    let C := R.atlas.charts t
    ∀ f : Model 4 → AxisField,
    ContinuousOn f (uniformizingSource R.completion ν C.chart) →
    (∀ (z : OffAxisSource ν C.chart) (v : Fin 2 → Model 4),
      f z.val v = C.fiberIsometry z
        (F' (coverPoint ν C.chart z) (fun i => coverTangent ν C.chart z (v i)))) →
    ∀ a : Model 2, hx a ∈ C.chart.chart.source → C.chart.chart (hx a) ∈ V →
    ∀ u : Fin 2 → Model 2,
      (nativeAxisFirstRead (f (hx a) (fun i => hx (u i)))).im = k t a * physicalSourceArea u := by
  intro C f hfc hcover a ha haV u
  let L := 𝓝[≠] (0 : ℝ)
  let U := uniformizingSource R.completion ν C.chart
  let g := uniformizingMap R.completion ν C.chart
  have haU : hx a ∈ U := by
    change normalUniformizingCoordinates ν (hx a) ∈ C.chart.chart.source
    rwa [hx_axis]
  have hg : ContinuousAt g (hx a) :=
    (C.chart.chart.continuousAt haU).comp
      (normalUniformizingCoordinates_continuous ν).continuousAt
  have hgV : g (hx a) ∈ V := by
    change C.chart.chart (normalUniformizingCoordinates ν (hx a)) ∈ V
    rwa [hx_axis]
  have heV : ∀ᶠ δ in L, g (approach a δ) ∈ V :=
    (hg.tendsto.comp (approach_tendsto a)).eventually (hV.eventually_mem hgV)
  have hU : IsOpen U := uniformizingSource_isOpen R.completion ν C.chart
  have heU : ∀ᶠ δ in L, approach a δ ∈ U :=
    (approach_tendsto a).eventually (hU.eventually_mem haU)
  let v (i : Fin 2) := hx (u i)
  let b := Complex.imCLM.comp nativeAxisFirstRead
  have hf : ContinuousAt (fun z => f z v) (hx a) :=
    (continuous_eval : Continuous (fun z : AxisField × (Fin 2 → Model 4) => z.1 z.2)).continuousAt.comp
      ((hfc.continuousAt (hU.mem_nhds haU)).prodMk continuousAt_const)
  have hb : Tendsto (fun δ => b (f (approach a δ) v)) L (𝓝 (b (f (hx a) v))) :=
    (b.continuous.continuousAt.comp hf).tendsto.comp (approach_tendsto a)
  have he : (fun _ : ℝ => k t a * physicalSourceArea u) =ᶠ[L]
      (fun δ => b (f (approach a δ) v)) := by
    have hne : ∀ᶠ δ in L, δ ≠ 0 := self_mem_nhdsWithin
    filter_upwards [heU,heV,hne] with δ hδ hq hn
    let z : OffAxisSource ν C.chart := ⟨approach a δ,
      (((normalUniformizationPullsBackTheActualAngularAndRadialForms ν hν).2.2
        R.completion C.chart).1 _).mpr ⟨hδ,approach_regular a δ hn⟩⟩
    change k t a * physicalSourceArea u = b (f z.val v)
    rw [hcover z v]
    have hr := regular_horizontal R F' V k hp t z hq u
    rw [show baseCoordinates z.val = a from approach_base a δ] at hr
    exact hr.symm
  exact tendsto_nhds_unique hb (tendsto_const_nhds.congr' he)

private abbrev Plain (d : ImmersedDisk K) :=
  Completion.Surface d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 2) ℂ

/-- Only the value of the chosen chart on the actual zero section is retained. -/
private def Anchored (G : Completion.Geometry d)
    (D : Completion.Surface d → AdaptedNormalChart G) : Prop :=
  ∀ t : Completion.Surface d, let e := χ d t;
    ∀ᶠ p in 𝓝 t, hx (e.symm p) ∈ (D t).chart.source ∧
      (D t).chart (hx (e.symm p)) = Completion.surfaceMap d p

private theorem anchored_of_tube (d : ImmersedDisk K)
    (W : Completion.Surface d → Set (Model 2))
    (hW : ∀ t, IsOpen (W t) ∧ (χ d t).symm t ∈ W t)
    (s : ℝ) (hs : 0 < s)
    (D : Completion.Surface d → AdaptedNormalChart (G₀ d))
    (P : Completion.Ambient d → Completion.Ambient d)
    (O : ℝ → Set (Completion.Ambient d))
    (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
    (hid : EqOn (P ∘ P) P (O (s / 4)))
    (hbase : ∀ t, L₀ t = Completion.surfaceMap d ∘ χ d t)
    (hsrc : ∀ t, (D t).chart.source = {z | baseCoordinates z ∈ W t ∧ normalRadius z < s / 2})
    (hrad : ∀ t, ∀ z ∈ (D t).chart.source,
      P ((D t).chart z) = L₀ t (baseCoordinates z) ∧
      (∀ a : ℝ, 0 < a → ((D t).chart z ∈ O a ↔ normalRadius z < a))) :
    Anchored (G₀ d) D := by
  have hzero (b : Model 2) : normalRadius (hx b) = 0 := by
    simp [normalRadius,hx]
  have hfront (t : Completion.Surface d) (b : Model 2) (hb : b ∈ W t) :
      hx b ∈ (D t).chart.source ∧ P ((D t).chart (hx b)) = Completion.surfaceMap d (χ d t b) ∧
      (D t).chart (hx b) ∈ O (s/4) := by
    have h : hx b ∈ (D t).chart.source := by
      rw [hsrc]
      exact ⟨(hx_base b).symm ▸ hb, by rw [hzero]; positivity⟩
    obtain ⟨hh,hu⟩ := hrad t _ h
    rw [hx_base,hbase] at hh
    exact ⟨h,hh,(hu _ (by positivity)).mpr (by rw [hzero]; positivity)⟩
  have hfix (p : Completion.Surface d) :
      P (Completion.surfaceMap d p) = Completion.surfaceMap d p := by
    obtain ⟨_,h,ho⟩ := hfront p _ (hW p).2
    rw [(χ d p).right_inv (surfaceChart_spec d p).2.1] at h
    rw [← h]
    exact hid ho
  intro t e
  have ht : t ∈ e.target := (surfaceChart_spec d t).2.1
  have he : ∀ᶠ p in 𝓝 t, e.symm p ∈ W t :=
    (e.symm.continuousAt ht).eventually ((hW t).1.eventually_mem (hW t).2)
  filter_upwards [he,e.open_target.eventually_mem ht] with p hb hp
  obtain ⟨hsr,hp',_⟩ := hfront t _ hb
  have hem : (D t).chart (hx (e.symm p)) ∈ range (Completion.surfaceMap d) :=
    ((D t).surface_iff _ hsr).mpr ⟨rfl,rfl⟩
  obtain ⟨q,hq⟩ := hem
  change P ((D t).chart (hx (e.symm p))) = Completion.surfaceMap d (e (e.symm p)) at hp'
  rw [← hq,hfix,e.right_inv hp] at hp'
  exact ⟨hsr,hq.symm.trans hp'⟩

private theorem move_anchored {G H : Completion.Geometry d}
    {C : Completion.Surface d → AdaptedNormalChart G}
    {D : Completion.Surface d → AdaptedNormalChart H}
    (he : ∀ t, (C t).chart = (D t).chart) (ha : Anchored H D) :
    Anchored G C := by
  intro t
  rw [he t]
  exact ha t

section OnSurface

variable (d : ImmersedDisk K)
local instance : ChartedSpace (Model 2) (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold

private abbrev chartU (t : Completion.Surface d) (v : Fin 2 → Model 2) :=
  fun i => mvfderiv (𝓡 2) (χ d t).symm t (v i)

private def ChartRead (Ω : Plain d) (k : Coeff d) : Prop :=
  ∀ t : Completion.Surface d, let e := χ d t;
    ∀ v : Fin 2 → Model 2,
      (Ω t v).im = k t (e.symm t) *
        physicalSourceArea (fun i => mvfderiv (𝓡 2) e.symm t (v i))

private abbrev chartD (σ : ChartedSpace (Model 2) (Completion.Surface d))
    (c : Completion.Surface d → Model 4) (t : Completion.Surface d) :
    Model 2 →L[ℝ] Model 4 :=
  @mfderiv ℝ _ (Model 2) _ _ (Model 2) _ (𝓡 2) (Completion.Surface d) _ σ
    (Model 4) _ _ (Model 4) _ 𝓘(ℝ,Model 4) (Model 4) _ _ c t

private theorem front_derivative (σ : ChartedSpace (Model 2) (Completion.Surface d))
    (hσ : σ = (G₀ d).surfaceCharts)
    (t : Completion.Surface d) (c : Completion.Surface d → Model 4)
    (he : c =ᶠ[𝓝 t] front ∘ (χ d t).symm) (v : Model 2) :
    chartD d σ c t v = hx (mvfderiv (𝓡 2) (χ d t).symm t v) := by
  subst σ
  have ht := (surfaceChart_spec d t).2.1
  have hf := ((surfaceChart_spec d t).2.2.2.contMDiffAt
    ((χ d t).open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ,Model 2) 𝓘(ℝ,Model 4) front ((χ d t).symm t) :=
    front.differentiableAt.mdifferentiableAt
  change mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c t v = _
  have hchain := mfderiv_comp t hg hf
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hchain
  exact DFunLike.congr_fun
    ((he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ,Model 4))).trans hchain) v

end OnSurface

theorem read_from_plateau :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
    (R : Raw.{u} d ν ω₀) (F' : ASDClosedGraph.TwoForm R.bundle)
    (V : Set (Completion.Ambient d)), IsOpen V →
    range (Completion.surfaceMap d) ⊆ V → ∀ k : Coeff d,
    (∀ (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart),
        let C := R.atlas.charts t
        let q := coverPoint ν C.chart z
        q.val ∈ V →
          (nativeAxisFirstRead (C.fiberIsometry z
            (F' q ![coverTangent ν C.chart z (hx e₀),coverTangent ν C.chart z (hx e₁)]))).im =
            k t (baseCoordinates z.val)) →
    0 < ν → R.completion.surfaceCharts = (G₀ d).surfaceCharts →
    (∀ t : Completion.Surface d, let e := χ d t;
      ∀ᶠ p in 𝓝 t, hx (e.symm p) ∈ (R.atlas.charts t).chart.chart.source ∧
        (R.atlas.charts t).chart.chart (hx (e.symm p)) = Completion.surfaceMap d p) →
    ∀ Ω : SurfaceCurvature R.completion, AxisCurvatureRelation R F' Ω →
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ t : Completion.Surface d, let e := χ d t;
      ∀ v : Fin 2 → Model 2,
        (Ω t v).im = k t (e.symm t) *
          physicalSourceArea (fun i => mvfderiv (𝓡 2) e.symm t (v i)) := by
  intro K d ν ω₀ R F' V hV hinc k hp hν hσ ha Ω hΩ
  change ChartRead d Ω k
  intro t e v
  let C := R.atlas.charts t
  let coord : Completion.Surface d → Model 4 := C.chart.chart.symm ∘ Completion.surfaceMap d
  have he : coord =ᶠ[𝓝 t] front ∘ e.symm := by
    filter_upwards [ha t] with p hp'
    change C.chart.chart.symm (Completion.surfaceMap d p) = hx (e.symm p)
    rw [← hp'.2]
    exact C.chart.chart.left_inv hp'.1
  obtain ⟨hst,htt⟩ := (ha t).self_of_nhds
  have ht : Completion.surfaceMap d t ∈ C.chart.chart.target := by
    rw [← htt]
    exact C.chart.chart.map_source hst
  obtain ⟨f,hfc,hcover,haxis⟩ := hΩ t
  let _ := (G₀ d).surfaceCharts
  let _ := (G₀ d).surfaceManifold
  let u : Fin 2 → Model 2 := fun i => mvfderiv (𝓡 2) (χ d t).symm t (v i)
  have hfront (σ : ChartedSpace (Model 2) (Completion.Surface d))
      (h : σ = (G₀ d).surfaceCharts) :
      (fun i => chartD d σ coord t (v i)) = (fun i => hx (u i)) := by
    subst σ
    funext i
    exact front_derivative d (G₀ d).surfaceCharts rfl t coord he (v i)
  have hv := hfront R.completion.surfaceCharts hσ
  have hc : coord t = hx (e.symm t) := he.eq_of_nhds
  have hslots : f (coord t) (fun i => chartD d R.completion.surfaceCharts coord t (v i)) =
      f (hx (e.symm t)) (fun i => hx (u i)) :=
    congr (congrArg (fun x => ⇑(f x)) hc) hv
  have heq : nativeAxisFirstRead (f (coord t)
      (fun i => chartD d R.completion.surfaceCharts coord t (v i))) = Ω t v :=
    (haxis t ht).2 v
  have hread := axis_horizontal R F' V hV k hp hν t f hfc hcover (e.symm t) hst
    (htt.symm ▸ hinc ⟨t,rfl⟩) u
  exact (congrArg Complex.im heq.symm).trans
    ((congrArg (fun y => (nativeAxisFirstRead y).im) hslots).trans hread)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
    (R : Raw.{u} d ν ω₀) (F' : ASDClosedGraph.TwoForm R.bundle)
    (V : Set (Completion.Ambient d)), IsOpen V →
    range (Completion.surfaceMap d) ⊆ V → ∀ k : Coeff d,
    (∀ (t : Completion.Surface d) (z : OffAxisSource ν (R.atlas.charts t).chart),
        let C := R.atlas.charts t
        let q := coverPoint ν C.chart z
        q.val ∈ V →
          (nativeAxisFirstRead (C.fiberIsometry z
            (F' q ![coverTangent ν C.chart z (hx e₀),coverTangent ν C.chart z (hx e₁)]))).im =
            k t (baseCoordinates z.val)) →
    0 < ν → R.completion.surfaceCharts = (G₀ d).surfaceCharts →
    (∀ t : Completion.Surface d, let e := χ d t;
      ∀ᶠ p in 𝓝 t, hx (e.symm p) ∈ (R.atlas.charts t).chart.chart.source ∧
        (R.atlas.charts t).chart.chart (hx (e.symm p)) = Completion.surfaceMap d p) →
    ∀ Ω : SurfaceCurvature R.completion, AxisCurvatureRelation R F' Ω →
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ t : Completion.Surface d, let e := χ d t;
      ∀ v : Fin 2 → Model 2,
        (Ω t v).im = k t (e.symm t) *
          physicalSourceArea (fun i => mvfderiv (𝓡 2) e.symm t (v i)) := read_from_plateau.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePlateauDeterminesBothSurfaceDirections
