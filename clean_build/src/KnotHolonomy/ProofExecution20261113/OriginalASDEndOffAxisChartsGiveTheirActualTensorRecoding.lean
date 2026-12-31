import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent
    original_actual_off_axis_cover_point_is_smooth
    original_global_smooth_rank_two_section_with_value)

private abbrev Z := Model 4
private abbrev X := ASDWeightedGauge.EndModel
private abbrev U₂ := SU2Model
private abbrev Xop := U₂ →L[ℝ] U₂

private theorem local_inverses_agree {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {e f : OpenPartialHomeomorph P Q} {x : P}
    (he : x ∈ e.source) (hf : x ∈ f.source) (h : (e : P → Q) =ᶠ[𝓝 x] f) :
    (e.symm : Q → P) =ᶠ[𝓝 (e x)] f.symm := by
  have het := e.map_source he
  have hec : ContinuousAt e.symm (e x) := e.symm.continuousAt het
  have he' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,e.left_inv he] using hec
  have hnear := he'.eventually (Filter.Eventually.and (f.open_source.mem_nhds hf) h)
  filter_upwards [hnear,e.open_target.mem_nhds het] with y hy hyt
  calc
    e.symm y = f.symm (f (e.symm y)) := (f.left_inv hy.1).symm
    _ = f.symm y := congrArg f.symm (hy.2.symm.trans (e.right_inv hyt))

private theorem actual_cover_chart_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (U : Set Z) (hU : IsOpen U) (hUeq : U = ASDAdjoint.OffAxisSource (G := G) ν C)
    (f : OpenPartialHomeomorph Z (ASDGeometry.Complement G))
    (hf : ∀ w : ASDAdjoint.OffAxisSource (G := G) ν C, w.val ∈ f.source →
      f w.val = ASDAdjoint.coverPoint ν C w) :
    ∀ z ∈ f.source ∩ U, ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ f z ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (f z) := by
  intro z hz
  let w : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨z,hUeq ▸ hz.2⟩
  obtain ⟨g,hg,hVal,hgFor,hgInv⟩ :=
    original_complement_uniformizing_map_smooth_local_inverse G hν C w
  have hGerm : (f : Z → ASDGeometry.Complement G) =ᶠ[𝓝 z] g := by
    filter_upwards [f.open_source.mem_nhds hz.1,g.open_source.mem_nhds hg,
      hU.mem_nhds hz.2] with x hf' hg' hx
    let w' : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨x,hUeq ▸ hx⟩
    exact (hf w' hf').trans (hVal w' hg').symm
  have hInvGerm := local_inverses_agree hz.1 hg hGerm
  have hq : f z = ASDAdjoint.coverPoint ν C w := hf w hz.1
  rw [← hq] at hgInv
  exact ⟨hgFor.congr_of_eventuallyEq hGerm,hgInv.congr_of_eventuallyEq hInvGerm⟩

private def ordinaryChart {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    (q : M) : OpenPartialHomeomorph M Z where
  toPartialEquiv := extChartAt (𝓡 4) q
  open_source := isOpen_extChartAt_source q
  open_target := isOpen_extChartAt_target q
  continuousOn_toFun := continuousOn_extChartAt q
  continuousOn_invFun := continuousOn_extChartAt_symm q

private theorem assemble_ordinary_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace Z M] [IsManifold (𝓡 4) ∞ M]
    (U : Set Z) (hU : IsOpen U) (z₀ : Z) (hz₀U : z₀ ∈ U)
    (f : OpenPartialHomeomorph Z M) (hz₀f : z₀ ∈ f.source)
    (q : M) (hq : f z₀ = q)
    (B : Set M) (hB : IsOpen B) (hqB : q ∈ B)
    (hf : ∀ z ∈ f.source ∩ U, ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ f z ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (f z)) :
    ∃ e : OpenPartialHomeomorph Z Z,
      z₀ ∈ e.source ∧ e.source ⊆ f.source ∩ U ∧
      e.target ⊆ (extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' B ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, f z ∈ (extChartAt (𝓡 4) q).source ∧ e z = extChartAt (𝓡 4) q (f z)) := by
  let c := ordinaryChart q
  let f₀ := f.restr U
  let e₀ := f₀.trans c
  let dom := c.target ∩ c.symm ⁻¹' B
  have hdom : IsOpen dom := c.isOpen_inter_preimage_symm hB
  let e := (e₀.symm.restr dom).symm
  have eForward (z : Z) : e z = c (f z) := rfl
  have eInverse (y : Z) : e.symm y = f.symm (c.symm y) := rfl
  have heTarget : e.target = e₀.target ∩ dom := by
    change (e₀.symm.restr dom).source = _
    rw [OpenPartialHomeomorph.restr_source' _ _ hdom]
    rfl
  have heSource (z : Z) (hz : z ∈ e.source) : z ∈ e₀.source := by
    have ht := e.map_source hz
    rw [heTarget] at ht
    have hs := e₀.map_target ht.1
    change e.symm (e z) ∈ e₀.source at hs
    rwa [e.left_inv hz] at hs
  have hf₀Src : f₀.source = f.source ∩ U := OpenPartialHomeomorph.restr_source' _ _ hU
  have hSource (z : Z) (hz : z ∈ e.source) : z ∈ f.source ∩ U ∧ f z ∈ c.source := by
    have h := heSource z hz
    rw [OpenPartialHomeomorph.trans_source,hf₀Src] at h
    exact h
  have hqS : q ∈ c.source := mem_extChartAt_source q
  have hz₀base : z₀ ∈ e₀.source := by
    rw [OpenPartialHomeomorph.trans_source,hf₀Src]
    exact ⟨⟨hz₀f,hz₀U⟩,show f z₀ ∈ c.source from hq.symm ▸ hqS⟩
  have hz₀dom : e₀ z₀ ∈ dom := by
    change c (f z₀) ∈ dom
    rw [hq]
    exact ⟨c.map_source hqS,show c.symm (c q) ∈ B by rw [c.left_inv hqS]; exact hqB⟩
  have hz₀e : z₀ ∈ e.source := by
    have ht : e₀ z₀ ∈ e.target := by rw [heTarget]; exact ⟨e₀.map_source hz₀base,hz₀dom⟩
    have hs := e.map_target ht
    change e₀.symm (e₀ z₀) ∈ e.source at hs
    rwa [e₀.left_inv hz₀base] at hs
  refine ⟨e,hz₀e,fun z hz => (hSource z hz).1,?_,?_,?_,?_⟩
  · rw [heTarget]
    exact inter_subset_right
  · intro z hz
    have hd := (hf z (hSource z hz).1).1
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ c (f z) :=
      contMDiffAt_extChartAt' (by
        rw [← extChartAt_source (𝓡 4) q]
        exact (hSource z hz).2)
    exact (hc.comp z hd).contDiffAt.contDiffWithinAt
  · intro y hy
    let z := e.symm y
    have hz := e.map_target hy
    have hsrc := hSource z hz
    have hyc : y ∈ c.target := by
      have hy' := hy
      rw [heTarget] at hy'
      exact hy'.2.1
    have hval : f z = c.symm y := by
      have h := (eForward z).symm.trans (e.right_inv hy)
      rw [← h,c.left_inv hsrc.2]
    have hc : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ c.symm y :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt (c.open_target.mem_nhds hyc)
    have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (c.symm y) := by
      rw [← hval]
      exact (hf z hsrc.1).2
    exact (hd.comp y hc).contDiffAt.contDiffWithinAt
  · intro z hz
    exact ⟨(hSource z hz).2,eForward z⟩

private theorem tangent_transport_model {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    {x y : M} (h : x = y) (v : TangentSpace (𝓡 4) x) :
    (show Z from Eq.mp (congrArg (fun p : M => TangentSpace (𝓡 4) p) h) v) =
      (show Z from v) := by
  subst y
  rfl

private def frameRead {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (f : W ≃ₗᵢ[ℂ] U₂) (T : ASDAdjoint.FrobeniusEnd W) : X :=
  (ASDAdjoint.FrobeniusEnd.operatorEquiv U₂).symm
    (f.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd W T).comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap))

private def realOperator : X →ₗ[ℝ] Xop where
  toFun x := (ASDAdjoint.FrobeniusEnd.toEnd U₂ x).restrictScalars ℝ
  map_add' x y := by ext v; rfl
  map_smul' r x := by ext v; rfl

private theorem realOperator_injective : Function.Injective realOperator := by
  intro x y h
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv U₂).injective
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun f : Xop => f v) h

private theorem actual_end_frame_read_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ∀ q, ASDWeightedGauge.EndFiber E q), ASDWeightedGauge.SmoothEndSection E J T →
      let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
      ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,X) ∞
        (fun z : U => frameRead (C.unitaryFrame z) (T (ASDAdjoint.coverPoint ν C.chart z))) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro ν omega C T hT
  let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  change ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,X) ∞
    (fun z : U => frameRead (C.unitaryFrame z) (T (ASDAdjoint.coverPoint ν C.chart z)))
  intro z0
  let q0 := ASDAdjoint.coverPoint ν C.chart z0
  let ι := Fin (Module.finrank ℝ SU2Model)
  let b := Module.finBasis ℝ SU2Model
  have hex (i : ι) := original_global_smooth_rank_two_section_with_value E q0
    ((C.unitaryFrame z0).symm (b i))
  choose s hs hval using hex
  let L : ∀ q : ASDGeometry.Complement G, SU2Model →L[ℝ] E.Fiber q := fun q =>
    (b.constr ℝ (fun i => s i q)).toContinuousLinearMap
  have hLval (q : ASDGeometry.Complement G) (v : SU2Model) :
      L q v = ∑ i : ι, b.equivFun v i • s i q := b.constr_apply_fintype ℝ (fun i => s i q) v
  have hLs (v : SU2Model) : ASDConfiguration.SmoothSection E (fun q => L q v) := by
    have hsum : ASDConfiguration.SmoothSection E (fun q => ∑ i : ι, b.equivFun v i • s i q) :=
      ContMDiff.sum_section (fun i _ => contMDiff_const.smul_section (hs i))
    convert hsum using 1
    funext q
    exact hLval q v
  let R : ∀ z : U, E.Fiber (ASDAdjoint.coverPoint ν C.chart z) →L[ℝ] SU2Model := fun z =>
    (C.unitaryFrame z).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Ri : ∀ z : U, SU2Model →L[ℝ] E.Fiber (ASDAdjoint.coverPoint ν C.chart z) := fun z =>
    (C.unitaryFrame z).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let A : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.FrobeniusEnd.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp (Ri z))
  let W : U → SU2Model →L[ℝ] SU2Model := fun z => (R z).comp (L (ASDAdjoint.coverPoint ν C.chart z))
  let Bop : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.FrobeniusEnd.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp
      (L (ASDAdjoint.coverPoint ν C.chart z)))
  have hW : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ W z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    exact (C.frame_evaluation_smooth (fun q => L q v) (hLs v)).contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ Bop z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    have hTv : ASDConfiguration.SmoothSection E
        (fun q => ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (L q v)) := by
      exact (J.inclusion_smooth.comp hT).clm_bundle_apply (hLs v)
    exact (C.frame_evaluation_smooth _ hTv).contMDiffAt
  have hL0 : (L q0).toLinearMap = (Ri z0).toLinearMap := by
    apply b.ext
    intro i
    change (b.constr ℝ (fun i => s i q0)) (b i) = (C.unitaryFrame z0).symm (b i)
    simpa only [Module.Basis.constr_basis] using hval i
  have hW0 : W z0 = ContinuousLinearMap.id ℝ SU2Model := by
    apply ContinuousLinearMap.ext
    intro v
    change (C.unitaryFrame z0) (L q0 v) = v
    have hLv : L q0 v = Ri z0 v := congrArg (fun f : SU2Model →ₗ[ℝ] E.Fiber q0 => f v) hL0
    rw [hLv]
    exact (C.unitaryFrame z0).apply_symm_apply v
  have hi0 : (W z0).IsInvertible := by
    rw [hW0]
    exact ⟨ContinuousLinearEquiv.refl ℝ SU2Model,rfl⟩
  have hInv := hi0.contDiffAt_map_inverse.comp_contMDiffAt hW
  have hNear : ∀ᶠ z in 𝓝 z0, (W z).IsInvertible :=
    hW.continuousAt.tendsto.eventually hi0.eventually_nhds
  have hA : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ A z0 := by
    apply (hZ.clm_comp hInv).congr_of_eventuallyEq
    filter_upwards [hNear] with z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : W z ((W z).inverse v) = v := (hz.inverse_apply_eq.mp rfl).symm
    have hAW (w : SU2Model) : A z (W z w)  = Bop z w := by
      change (C.unitaryFrame z) (ASDAdjoint.FrobeniusEnd.toEnd _ (T _)
        ((C.unitaryFrame z).symm ((C.unitaryFrame z) (L _ w)))) = _
      rw [(C.unitaryFrame z).symm_apply_apply]
      rfl
    change A z v  = Bop z ((W z).inverse v)
    exact (congrArg (A z) hv.symm).trans (hAW ((W z).inverse v))
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective
    (f := realOperator) (LinearMap.ker_eq_bot.mpr realOperator_injective)
  let RR : Xop →L[ℝ] X := R.toContinuousLinearMap
  apply (RR.contDiff.contMDiff.contMDiffAt.comp z0 hA).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  have hReal : realOperator
      (frameRead (C.unitaryFrame z) (T (ASDAdjoint.coverPoint ν C.chart z))) = A z := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : U₂ →L[ℂ] U₂ => f v)
      ((ASDAdjoint.FrobeniusEnd.operatorEquiv U₂).apply_symm_apply _)
  change frameRead (C.unitaryFrame z) (T (ASDAdjoint.coverPoint ν C.chart z)) = RR (A z)
  rw [← hReal]
  exact (congrArg (fun f : X →ₗ[ℝ] X => f _) hR).symm

private def frameReadLinear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (f : W ≃ₗᵢ[ℂ] U₂) : ASDAdjoint.FrobeniusEnd W →ₗ[ℝ] X where
  toFun := frameRead f
  map_add' T S := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv U₂).injective
    apply ContinuousLinearMap.ext
    intro v
    change f (ASDAdjoint.FrobeniusEnd.toEnd W (T + S) (f.symm v)) =
      f (ASDAdjoint.FrobeniusEnd.toEnd W T (f.symm v)) +
      f (ASDAdjoint.FrobeniusEnd.toEnd W S (f.symm v))
    exact f.map_add _ _
  map_smul' c T := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv U₂).injective
    apply ContinuousLinearMap.ext
    intro v
    change f (ASDAdjoint.FrobeniusEnd.toEnd W (c • T) (f.symm v)) =
      c • f (ASDAdjoint.FrobeniusEnd.toEnd W T (f.symm v))
    exact (f.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul c _

private def transportLinear {M : Type*} (Y : M → Type*)
    [∀ q, AddCommGroup (Y q)] [∀ q, Module ℝ (Y q)] {x y : M} (h : x = y) : Y x →ₗ[ℝ] Y y where
  toFun := Eq.mp (congrArg Y h)
  map_add' a b := by subst y; rfl
  map_smul' c a := by subst y; rfl

private theorem transportLinear_section {M : Type*} (Y : M → Type*)
    [∀ q, AddCommGroup (Y q)] [∀ q, Module ℝ (Y q)] {x y : M} (h : x = y) (v : ∀ q, Y q) :
    transportLinear Y h (v x) = v y := by
  subst y
  rfl

private theorem transported_tensor_value {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    {Y : M → Type*} [∀ q, NormedAddCommGroup (Y q)] [∀ q, InnerProductSpace ℝ (Y q)]
    {p : ℕ} (a : CovariantSobolev.Tensor (n := 4) (V := Y) p) {x y : M} (h : x = y)
    (v : Fin p → TangentSpace (𝓡 4) x) :
    a y (fun j => Eq.mp (congrArg (fun q : M => TangentSpace (𝓡 4) q) h) (v j)) =
      transportLinear Y h (a x v) := by
  subst y
  rfl

private theorem chart_direction_expansion {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
    (q : M) (y w : Z) :
    mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w) =
      ∑ i : Fin 4, w i • chartFrame q y i := by
  let D := (mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  calc
    D w = D (∑ i : Fin 4, w i • b i) := by
      apply congrArg D
      exact (b.toBasis.sum_repr w).symm
    _ = _ := by simp only [map_sum,map_smul]; rfl

private abbrev Coefficients (p r : ℕ) := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r)

private def coord {p r : ℕ} (γ : (Fin p → Fin 4) × Fin r) : Coefficients p r →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : (Fin p → Fin 4) × Fin r => ℝ) γ

private def tensorRecode {p r : ℕ} (e : Z → Z) (word : Fin p → Fin 4)
    (R : Fin r → Z → X) (z : Z) : Coefficients p r →L[ℝ] X :=
  ∑ γ : (Fin p → Fin 4) × Fin r, (coord γ).smulRight
    ((∏ j : Fin p, fderiv ℝ e z (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) • R γ.2 z)

private theorem tensorRecode_smooth {p r : ℕ} {W : Set Z} (hW : IsOpen W)
    {e : Z → Z} (hE : ContDiffOn ℝ ∞ e W) (word : Fin p → Fin 4)
    (R : Fin r → Z → X) (hR : ∀ l, ContDiffOn ℝ ∞ (R l) W) :
    ContDiffOn ℝ ∞ (tensorRecode e word R) W := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) W := by
    intro z hz
    exact ((hE.contDiffAt (hW.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  unfold tensorRecode
  apply ContDiffOn.sum
  intro γ _
  apply (((ContinuousLinearMap.smulRightL ℝ (Coefficients p r) X) (coord γ)).contDiff).comp_contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun x : Z => ∏ j : Fin p, fderiv ℝ e x
      (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) W := by
    apply contDiffOn_prod
    intro j _
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (γ.1 j)).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  exact hc.smul (hR γ.2)

private theorem tensorRecode_apply {p r : ℕ} (e : Z → Z) (word : Fin p → Fin 4)
    (R : Fin r → Z → X) (z : Z) (c : (Fin p → Fin 4) × Fin r → ℝ) :
    tensorRecode e word R z (WithLp.toLp 2 c) =
      ∑ β : Fin p → Fin 4, (∏ j : Fin p, fderiv ℝ e z
        (EuclideanSpace.single (word j) (1 : ℝ)) (β j)) • (∑ l : Fin r, c (β,l) • R l z) := by
  classical
  simp only [tensorRecode, sum_apply, ContinuousLinearMap.smulRight_apply,
    Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro l _
  have hmul (k : ℝ) : (c (β,l) * k) • R l z = (k * c (β,l)) • R l z := by rw [mul_comm]
  exact hmul _

theorem each_actual_end_cover_point_has_the_same_ordinary_coordinate_and_tensor_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let b := ASDWeightedGauge.endCoefficientBasis;
  ν ≠ 0 →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ z₀ : U,
      let q := ASDAdjoint.coverPoint ν C.chart z₀;
      let dom := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q;
      ∃ (e : OpenPartialHomeomorph Z Z) (hs : e.source ⊆ U),
        z₀.val ∈ e.source ∧ e.target ⊆ dom ∧
        ContDiffOn ℝ ∞ (fun z : Z => e z) e.source ∧
        ContDiffOn ℝ ∞ (fun y : Z => e.symm y) e.target ∧
        (∀ (z : Z) (hz : z ∈ e.source),
          e z = extChartAt (𝓡 4) q (ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩)) ∧
        (∀ (z : Z) (hz : z ∈ e.source) (v : Z),
          ∃ hbase : (extChartAt (𝓡 4) q).symm (e z) = ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩,
            ASDAdjoint.coverTangent ν C.chart ⟨z,hs hz⟩ v =
              Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) hbase)
                (mfderiv 𝓘(ℝ, Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm
                    (fderiv ℝ (fun x : Z => e x) z v)))) ∧
        ∀ (p : ℕ) (word : Fin p → Fin 4),
          let P := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
          ∃ A : Z → P →L[ℝ] X,
            ContDiffOn ℝ ∞ A e.source ∧
            ∀ (a : CovariantSobolev.Tensor (n := 4) (V := Y) p)
              (z : Z) (hz : z ∈ e.source),
              let y : U := ⟨z,hs hz⟩;
              let Q := ASDAdjoint.coverPoint ν C.chart y;
              let UQ := C.unitaryFrame y;
              let T := a Q (fun j => ASDAdjoint.coverTangent ν C.chart y
                (EuclideanSpace.single (word j) (1 : ℝ)));
              let op := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber Q) T;
              A z (WithLp.toLp 2 (fun γ =>
                CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
                (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
                  (UQ.toContinuousLinearEquiv.toContinuousLinearMap.comp
                    (op.comp UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap))
:= by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro Z r b hν s C U z₀ q dom
  let t := trivializationAt X Y q
  obtain ⟨f,hf₀,hfVal,_,_⟩ := original_complement_uniformizing_map_smooth_local_inverse G hν C.chart z₀
  have hfSmooth := actual_cover_chart_smooth G hν C.chart U C.offAxis_open rfl f hfVal
  obtain ⟨e,he₀,hsF,hdom,hE,hEi,heForm⟩ :=
    assemble_ordinary_chart U C.offAxis_open z₀.val z₀.property f hf₀ q (hfVal z₀ hf₀)
      t.baseSet t.open_baseSet (mem_baseSet_trivializationAt X Y q) hfSmooth
  have hs : e.source ⊆ U := fun z hz => (hsF hz).2
  have hEq (z : Z) (hz : z ∈ e.source) :
      e z = extChartAt (𝓡 4) q (ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩) := by
    rw [(heForm z hz).2,hfVal ⟨z,hs hz⟩ (hsF hz).1]
  have hbase (z : Z) (hz : z ∈ e.source) :
      (extChartAt (𝓡 4) q).symm (e z) = ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩ := by
    rw [(heForm z hz).2,(extChartAt (𝓡 4) q).left_inv (heForm z hz).1]
    exact hfVal ⟨z,hs hz⟩ (hsF hz).1
  have hTan (z : Z) (hz : z ∈ e.source) (v : Z) :
      ASDAdjoint.coverTangent ν C.chart ⟨z,hs hz⟩ v =
        Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) (hbase z hz))
          (mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (fderiv ℝ (fun x : Z => e x) z v))) := by
    let fcoord := (extChartAt (𝓡 4) q).symm ∘ (e : Z → Z)
    have hEc := hE.contDiffAt (e.open_source.mem_nhds hz)
    have hC : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ (extChartAt (𝓡 4) q).symm (e z) :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hdom (e.map_source hz)).1)
    have hF : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ fcoord z := hC.comp z hEc.contMDiffAt
    have hGerm : (Subtype.val ∘ fcoord : Z → Completion.Ambient disk) =ᶠ[𝓝 z]
        ASDGeometry.uniformizingMap G ν C.chart := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact congrArg Subtype.val (hbase w hw)
    have ht := original_complement_cover_mfderiv_eq_native_coverTangent
      G ν C.chart ⟨z,hs hz⟩ fcoord hF hGerm v
    have hcomp := mfderiv_comp z (hC.mdifferentiableAt (by simp))
      (hEc.contMDiffAt.mdifferentiableAt (by simp))
    have hcompv := congrArg
      (fun op => op ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hcomp
    rw [← ht]
    let w := mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (fderiv ℝ (fun x : Z => e x) z v))
    have hw : (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) fcoord z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = (show Z from w) := by
      have hd :
          mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (e : Z → Z) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm
            (fderiv ℝ (e : Z → Z) z v) := by
        rw [mfderiv_eq_fderiv]
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl
      calc
        _ = (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
            (mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (e : Z → Z) z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) := hcompv
        _ = _ := congrArg (fun u => (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4)
          (extChartAt (𝓡 4) q).symm (e z) u)) hd
    exact hw.trans (tangent_transport_model (hbase z hz) w).symm
  refine ⟨e,hs,he₀,hdom,hE,hEi,hEq,fun z hz v => ⟨hbase z hz,hTan z hz v⟩,?_⟩
  let τ (l : Fin r) (x : M) : Y x := t.symmL ℝ x (b l)
  let R (l : Fin r) (z : Z) : X :=
    if hz : z ∈ U then frameRead (C.unitaryFrame ⟨z,hz⟩)
      (τ l (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)) else 0
  have hτ (l : Fin r) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,X)) ∞
      (fun x => (⟨x,τ l x⟩ : TotalSpace X Y)) t.baseSet := by
    apply t.contMDiffOn_section_baseSet_iff.mpr
    apply contMDiffOn_const.congr
    intro x hx
    change (t ⟨x,t.symmL ℝ x (b l)⟩).2 = b l
    rw [t.symmL_apply hx]
    exact congrArg Prod.snd (t.apply_mk_symm hx (b l))
  have hR (l : Fin r) : ContDiffOn ℝ ∞ (R l) e.source := by
    intro z hz
    let Uo : TopologicalSpace.Opens Z := ⟨U,C.offAxis_open⟩
    let y : Uo := ⟨z,hs hz⟩
    let Q : Uo → M := fun w => ASDAdjoint.coverPoint ν C.chart w
    have hQ : ContMDiff 𝓘(ℝ,Z) (𝓡 4) ∞ Q :=
      original_actual_off_axis_cover_point_is_smooth G ν C.chart
    have hB : Q y ∈ t.baseSet := by
      change ASDAdjoint.coverPoint ν C.chart ⟨z,hs hz⟩ ∈ t.baseSet
      rw [← hbase z hz]
      exact (hdom (e.map_source hz)).2
    obtain ⟨T,hT,hTgerm⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_local_smooth_section_has_global_germ
        (F := X) (V := Y) t.baseSet t.open_baseSet (Q y) hB (τ l) (hτ l)
    have hRAt : ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,X) ∞ (fun w : Uo => R l w.val) y := by
      apply (actual_end_frame_read_smooth E H C T hT).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hQ.continuous.continuousAt.tendsto.eventually hTgerm] with w hw
      have hwU : w.val ∈ U := w.property
      rw [show R l w.val = frameRead (C.unitaryFrame w) (τ l (Q w)) by
        unfold R
        rw [dite_eq_left hwU]
        rfl]
      exact congrArg (frameRead (C.unitaryFrame w)) hw.symm
    exact ((contMDiffAt_subtype_iff (x := y)).mp hRAt).contDiffAt.contDiffWithinAt
  intro p word
  refine ⟨tensorRecode e word R,tensorRecode_smooth e.open_source hE word R hR,?_⟩
  intro a z hz
  dsimp only
  let y : U := ⟨z,hs hz⟩
  let Q := ASDAdjoint.coverPoint ν C.chart y
  let P := (extChartAt (𝓡 4) q).symm (e z)
  let D (j : Fin p) : Z := fderiv ℝ (fun x : Z => e x) z (EuclideanSpace.single (word j) (1 : ℝ))
  let w (j : Fin p) : TangentSpace (𝓡 4) P :=
    mfderiv 𝓘(ℝ,Z) (𝓡 4) (extChartAt (𝓡 4) q).symm (e z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm (D j))
  let F : Y P →ₗ[ℝ] X :=
    (frameReadLinear (C.unitaryFrame y)).comp (transportLinear Y (hbase z hz))
  have hraw (j : Fin p) : ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ)) =
      Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) (hbase z hz)) (w j) :=
    hTan z hz _
  change tensorRecode e word R z
      (WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
    frameRead (C.unitaryFrame y)
      (a Q (fun j => ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ))))
  rw [funext hraw, transported_tensor_value a (hbase z hz) w, tensorRecode_apply]
  change _ = F (a P w)
  have hw (j : Fin p) : w j = ∑ i : Fin 4, D j i • chartFrame q (e z) i :=
    chart_direction_expansion q (e z) (D j)
  have hP : P ∈ t.baseSet := (hdom (e.map_source hz)).2
  have hframe (l : Fin r) : F (τ l P) = R l z := by
    change frameRead (C.unitaryFrame y) (transportLinear Y (hbase z hz) (τ l P)) = R l z
    rw [transportLinear_section]
    unfold R
    rw [dite_eq_left (hs hz)]
  have hcoeff (β : Fin p → Fin 4) :
      F (a P (fun j => chartFrame q (e z) (β j))) =
        ∑ l : Fin r, CovariantWeakSobolev.tensorCoefficient X b a q β l (e z) • R l z := by
    let T := a P (fun j => chartFrame q (e z) (β j))
    let c := t.continuousLinearMapAt ℝ P T
    have hc : c = (t ⟨P,T⟩).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hP T
    have hTc : T = t.symmL ℝ P c := (t.symmL_continuousLinearMapAt hP T).symm
    change F T = _
    rw [hTc,← b.sum_repr c, map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,map_smul]
    change b.repr c l • F (τ l P) = _
    rw [hframe l,hc]
    rfl
  rw [funext hw]
  change _ = F ((a P).toMultilinearMap (fun j => ∑ i : Fin 4, D j i • chartFrame q (e z) i))
  rw [MultilinearMap.map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [(a P).toMultilinearMap.map_smul_univ,map_smul]
  exact congrArg ((∏ j : Fin p, D j (β j)) • ·) (hcoeff β).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
