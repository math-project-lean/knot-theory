import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
universe u

private abbrev Coord := EuclideanSpace ℝ (Fin 4)

private abbrev AxisTensor (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A

private abbrev AxisIndex (rank p : ℕ) := TensorHSReadout.Index 4 rank p

private abbrev axisBasis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axisCoord_surjective {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank p : ℕ} (b : OrthonormalBasis (Fin rank) ℝ A) :
    Function.Surjective (TensorHSReadout.coord (p := p) axisBasis b) := by
  classical
  intro z
  let value (a : Fin p → Fin 4) := b.repr.symm (WithLp.toLp 2 (fun j => z (a, j)))
  let coord (i : Fin 4) : Coord →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (axisBasis.toBasis.coord i)
  let T : AxisTensor A p :=
    ∑ a : Fin p → Fin 4, (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (value a)).compContinuousLinearMap (fun j => coord (a j))
  have hcoord (i j : Fin 4) : coord i (axisBasis j) = if j = i then 1 else 0 := by
    simp [coord, Module.Basis.coord_apply, eq_comm]
  have hT (a : Fin p → Fin 4) : T (fun j => axisBasis (a j)) = value a := by
    simp only [T, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, hcoord]
    calc
      _ = (∏ j : Fin p, if a j = a j then (1 : ℝ) else 0) • value a := by
        apply Finset.sum_eq_single a
        · intro c _ hca
          have hn : ∃ j, a j ≠ c j := by
            by_contra hn
            apply hca
            funext j
            exact (not_ne_iff.mp (fun hj => hn ⟨j, hj⟩)).symm
          obtain ⟨j, hj⟩ := hn
          have hz : (∏ j : Fin p, if a j = c j then (1 : ℝ) else 0) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            simp [hj]
          rw [hz, zero_smul]
        · simp
      _ = _ := by simp
  refine ⟨T, ?_⟩
  apply PiLp.ext
  rintro ⟨a, i⟩
  rw [TensorHSReadout.coord_apply, hT, real_inner_comm, ← b.repr_apply_apply]
  simp [value]

private def axisCoordEquiv {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    AxisTensor A p ≃ₗ[ℝ] EuclideanSpace ℝ (AxisIndex rank p) :=
  LinearEquiv.ofBijective (TensorHSReadout.coord (p := p) axisBasis b)
    ⟨TensorHSReadout.coord_injective axisBasis b, axisCoord_surjective b⟩

private def originalAxisTensorLift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) : AxisTensor ASDAdjoint.AdjointModel p :=
  (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (ASDAdjoint.coverPoint ν C.chart z)).compContinuousLinearMap
      (fun _ => ASDAdjoint.coverTangent ν C.chart z))

private theorem originalAxisTensorLift_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Coord) :
    originalAxisTensorLift E C T z v =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := rfl

section NativeAdjointChart

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent
    original_actual_off_axis_cover_point_is_smooth
    original_actual_cover_adjoint_coefficient_of_smooth_native_section)

private abbrev Z := Model 4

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

private def chartCoefficientProjection {p r : ℕ} (γ : (Fin p → Fin 4) × Fin r) : Coefficients p r →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : (Fin p → Fin 4) × Fin r => ℝ) γ

private def adjointTensorRecode {p r : ℕ} (e : Coord → Coord) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (z : Coord) : Coefficients p r →L[ℝ] ASDAdjoint.AdjointModel :=
  ∑ γ : (Fin p → Fin 4) × Fin r, (chartCoefficientProjection γ).smulRight
    ((∏ j : Fin p, fderiv ℝ e z (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) • R γ.2 z)

private theorem adjointTensorRecode_smooth {p r : ℕ} {W : Set Coord} (hW : IsOpen W)
    {e : Coord → Coord} (hE : ContDiffOn ℝ ∞ e W) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (hR : ∀ l, ContDiffOn ℝ ∞ (R l) W) :
    ContDiffOn ℝ ∞ (adjointTensorRecode e word R) W := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) W := by
    intro z hz
    exact ((hE.contDiffAt (hW.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  unfold adjointTensorRecode
  apply ContDiffOn.sum
  intro γ _
  apply (((ContinuousLinearMap.smulRightL ℝ (Coefficients p r) ASDAdjoint.AdjointModel) (chartCoefficientProjection γ)).contDiff).comp_contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun x : Coord => ∏ j : Fin p, fderiv ℝ e x
      (EuclideanSpace.single (word j) (1 : ℝ)) (γ.1 j)) W := by
    apply contDiffOn_prod
    intro j _
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (γ.1 j)).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  exact hc.smul (hR γ.2)

private theorem adjointTensorRecode_apply {p r : ℕ} (e : Coord → Coord) (word : Fin p → Fin 4)
    (R : Fin r → Coord → ASDAdjoint.AdjointModel) (z : Coord) (c : (Fin p → Fin 4) × Fin r → ℝ) :
    adjointTensorRecode e word R z (WithLp.toLp 2 c) =
      ∑ β : Fin p → Fin 4, (∏ j : Fin p, fderiv ℝ e z
        (EuclideanSpace.single (word j) (1 : ℝ)) (β j)) • (∑ l : Fin r, c (β,l) • R l z) := by
  classical
  simp only [adjointTensorRecode, sum_apply, ContinuousLinearMap.smulRight_apply,
    Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro l _
  have hmul (k : ℝ) : (c (β,l) * k) • R l z = (k * c (β,l)) • R l z := by rw [mul_comm]
  exact hmul _


private theorem actual_adjoint_cover_chart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  let X := ASDAdjoint.AdjointModel;
  let Y := ASDAdjoint.Fiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Z := Model 4;
  let r := Module.finrank ℝ ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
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
              let T := a Q (fun j => ASDAdjoint.coverTangent ν C.chart y
                (EuclideanSpace.single (word j) (1 : ℝ)));
              A z (WithLp.toLp 2 (fun γ =>
                CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
                C.fiberIsometry y T := by
  classical
  intro K disk ν omega S G M E J X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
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
    if hz : z ∈ U then (C.fiberIsometry ⟨z,hz⟩)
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
      apply (original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C T hT).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hQ.continuous.continuousAt.tendsto.eventually hTgerm] with w hw
      have hwU : w.val ∈ U := w.property
      rw [show R l w.val = (C.fiberIsometry w) (τ l (Q w)) by
        unfold R
        rw [dite_eq_left hwU]
        rfl]
      exact congrArg ((C.fiberIsometry w)) hw.symm
    exact ((contMDiffAt_subtype_iff (x := y)).mp hRAt).contDiffAt.contDiffWithinAt
  intro p word
  refine ⟨adjointTensorRecode e word R,adjointTensorRecode_smooth e.open_source hE word R hR,?_⟩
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
    ((C.fiberIsometry y).toLinearEquiv.toLinearMap).comp (transportLinear Y (hbase z hz))
  have hraw (j : Fin p) : ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ)) =
      Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) (hbase z hz)) (w j) :=
    hTan z hz _
  change adjointTensorRecode e word R z
      (WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 (e z))) =
    (C.fiberIsometry y)
      (a Q (fun j => ASDAdjoint.coverTangent ν C.chart y (EuclideanSpace.single (word j) (1 : ℝ))))
  rw [funext hraw, transported_tensor_value a (hbase z hz) w, adjointTensorRecode_apply]
  change _ = F (a P w)
  have hw (j : Fin p) : w j = ∑ i : Fin 4, D j i • chartFrame q (e z) i :=
    chart_direction_expansion q (e z) (D j)
  have hP : P ∈ t.baseSet := (hdom (e.map_source hz)).2
  have hframe (l : Fin r) : F (τ l P) = R l z := by
    change (C.fiberIsometry y) (transportLinear Y (hbase z hz) (τ l P)) = R l z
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

end NativeAdjointChart

namespace NativeAdjointRawCoordinates

open CovariantSobolev KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

private abbrev CoefficientIndex (r p : ℕ) := (Fin p → Fin 4) × Fin r

private def tensorCoefficientArray :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G), Model 4 → EuclideanSpace ℝ (CoefficientIndex r p) := by
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := J.fiberBundle; let _ := J.vectorBundle; let _ := J.smoothBundle
  intro r p b T a z
  exact WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient
    ASDAdjoint.AdjointModel b T a γ.1 γ.2 z)

end NativeAdjointRawCoordinates

namespace NativeAxisTensorDescent

private def nativeTensorFromOffAxis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ}
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (e : Coord ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
    (f : AxisTensor ASDAdjoint.AdjointModel p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
      (ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :=
  (C.fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (f.compContinuousLinearMap (fun _ => e.symm.toContinuousLinearMap))

end NativeAxisTensorDescent


namespace NativeAxisTensorSmooth

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev

open private tensorEvaluation_eventually from
  KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev nr := Module.finrank ℝ Adj
private abbrev FArray (p : ℕ) := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin nr)
private abbrev b := ASDDomains.coefficientBasis

private theorem smooth_of_native_center_components
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let Y := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
      (∀ (q : M) (β : Fin p → Fin 4),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
          (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) q (axisBasis (β j)) x)⟩ :
            TotalSpace Adj Y)) q) →
      SmoothTensor Adj T := by
  intro G M E J Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro p T hComponent
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mpr
  intro U hU Yvec hY q hq
  classical
  let e := extChartAt (𝓡 4) q
  let c (β : Fin p → Fin 4) (x : M) :=
    ∏ j : Fin p, (chartVector q (Yvec j) (e x)) (β j)
  let s (β : Fin p → Fin 4) (x : M) :=
    T x (fun j => nativeChartCoordinateField (𝓡 4) q (axisBasis (β j)) x)
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Coord) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source Coord q)
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hqu : e.symm (e q) ∈ U := by simpa only [e, extChartAt_to_inv] using hq
  have hc (β : Fin p → Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (c β) q := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
      (fun x => ∏ j : Fin p, (chartVector q (Yvec j) (e x)) (β j)) q
    apply ContMDiffAt.prod (t := Finset.univ)
    intro j hj
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
      (LeviCivitaSmooth.chartVector_smoothAt q (Yvec j) U hU (hY j) hz hqu)
    exact hv.contMDiffAt.comp q he
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ : TotalSpace Adj Y)) q := by
    apply ContMDiffAt.sum_section
    intro β _
    exact (hc β).smul_section (hComponent q β)
  apply ((hsum.congr_of_eventuallyEq ?_).contMDiffWithinAt)
  filter_upwards [tensorEvaluation_eventually E J T q Yvec] with x hx
  exact congrArg (fun a : Y x => (⟨x,a⟩ : TotalSpace Adj Y)) hx

private theorem all_native_recoders_smooth_inverse
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ {p : ℕ} (q : M) (e : OpenPartialHomeomorph Coord Coord) (hs : e.source ⊆ U₀),
    (∀ z : U₀, ∃ L : Coord ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z),
      ∀ v, L v = ASDAdjoint.coverTangent ν C.chart z v) →
    (∀ (a : Fin p → Fin 4), ∃ A : Coord → FArray p →L[ℝ] Adj,
      ContDiffOn ℝ ∞ A e.source ∧ ∀ (T : ASDAdjoint.CovariantTensor E p) (z : Coord)
        (hz : z ∈ e.source),
        A z (NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z)) =
          originalAxisTensorLift E C T (⟨z,hs hz⟩ : U₀) (axisBasis ∘ a)) →
    ∃ I : Coord → FArray p →L[ℝ] FArray p,
      ContDiffOn ℝ ∞ I e.source ∧
      ∀ (T : ASDAdjoint.CovariantTensor E p) (z : Coord) (hz : z ∈ e.source),
        I z ((axisCoordEquiv p (stdOrthonormalBasis ℝ Adj)) (originalAxisTensorLift E C T ⟨z,hs hz⟩)) =
          NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z) := by
  classical
  intro G M E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro s C U₀ p q e hs hTangent hR
  choose R hRs hRval using hR
  let ob := stdOrthonormalBasis ℝ Adj
  let embed (γ : (Fin p → Fin 4) × Fin nr) : Adj →L[ℝ] FArray p :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin nr => ℝ) γ.2).comp ob.repr.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
      (EuclideanSpace.single γ 1)
  let A (z : Coord) : FArray p →L[ℝ] FArray p := ∑ γ, (embed γ).comp (R γ.1 z)
  have hAs : ContDiffOn ℝ ∞ A e.source := by
    apply ContDiffOn.sum
    intro γ _
    exact contDiffOn_const.clm_comp (hRs γ.1)
  have hValue (T : ASDAdjoint.CovariantTensor E p) (z : Coord) (hz : z ∈ e.source) :
      A z (NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z)) =
        axisCoordEquiv p ob (originalAxisTensorLift E C T ⟨z,hs hz⟩) := by
    let out := axisCoordEquiv p ob (originalAxisTensorLift E C T ⟨z,hs hz⟩)
    change (∑ δ, (embed δ).comp (R δ.1 z))
      (NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z)) = out
    rw [sum_apply, ← (EuclideanSpace.basisFun ((Fin p → Fin 4) × Fin nr) ℝ).sum_repr out]
    apply Finset.sum_congr rfl
    intro δ _
    simp only [ContinuousLinearMap.comp_apply, embed, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.proj_apply, hRval _ T z hz,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change ((ob.repr (originalAxisTensorLift E C T ⟨z,hs hz⟩ (axisBasis ∘ δ.1))).ofLp δ.2) •
        (EuclideanSpace.single δ 1 : FArray p) =
      (TensorHSReadout.coord axisBasis ob (originalAxisTensorLift E C T ⟨z,hs hz⟩) δ) •
        (EuclideanSpace.single δ 1 : FArray p)
    rw [TensorHSReadout.coord_apply, ob.repr_apply_apply, real_inner_comm]; rfl

  have hInv (z : Coord) (hz : z ∈ e.source) : (A z).IsInvertible := by
    let za : U₀ := ⟨z,hs hz⟩
    obtain ⟨L,hL⟩ := hTangent za
    let pz := ASDAdjoint.coverPoint ν C.chart za
    have hSurj : Function.Surjective (A z) := by
      intro v
      let F := (axisCoordEquiv p ob).symm v
      let T0 := NativeAxisTensorDescent.nativeTensorFromOffAxis E C za L F
      let T (x : M) : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) x) (ASDAdjoint.Fiber E x) :=
        if h : pz = x then Eq.mp (congrArg (fun x : M =>
          ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) x) (ASDAdjoint.Fiber E x)) h) T0
        else 0
      have hT : T pz = T0 := dite_eq_left rfl
      have hF : originalAxisTensorLift E C T za = F := by
        ext1 u
        rw [originalAxisTensorLift_value, hT]
        change C.fiberIsometry za ((C.fiberIsometry za).symm
          (F (fun j => L.symm (ASDAdjoint.coverTangent ν C.chart za (u j))))) = _
        simp only [LinearIsometryEquiv.apply_symm_apply, ← hL, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z),?_⟩
      rw [hValue T z hz, hF, LinearEquiv.apply_symm_apply]
    have hInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A z).toLinearMap) rfl).mpr hSurj
    let L := (LinearEquiv.ofBijective (A z).toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv
    exact ⟨L,rfl⟩
  refine ⟨fun z => (A z).inverse,?_,?_⟩
  · intro z hz
    exact (((hInv z hz).contDiffAt_map_inverse (n := ∞)).comp z
      (hAs.contDiffAt (e.open_source.mem_nhds hz))).contDiffWithinAt
  · intro T z hz
    rw [← hValue T z hz]
    exact ((hInv z hz).inverse_apply_eq.mpr rfl)


private theorem actual_descended_tensor_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let Y := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    ∀ {p : ℕ} (f : Coord → AxisTensor Adj p) (hf : ContDiff ℝ ∞ f)
      (Kf : Set (Completion.Ambient disk)), IsClosed Kf → Kf ⊆ Φ '' U →
      ∀ (T : ASDAdjoint.CovariantTensor E p),
      (∀ q : M, q.val ∉ Kf → T q = 0) →
      (∀ z, originalAxisTensorLift E C T z = f z.val) →
      SmoothTensor Adj T := by
  classical
  intro G M E J Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro s C U Φ p f hf Kf hKf hImage T hZero hRead
  apply smooth_of_native_center_components S T
  let ComponentSmooth (q : M) (β : Fin p → Fin 4) : Prop :=
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 4) q (axisBasis (β j)) x)⟩ :
        TotalSpace Adj Y)) q
  have hAtCover (z₀ : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (β : Fin p → Fin 4) : ComponentSmooth (ASDAdjoint.coverPoint ν C.chart z₀) β := by
    let q := ASDAdjoint.coverPoint ν C.chart z₀
    change ComponentSmooth q β
    unfold ComponentSmooth
    obtain ⟨e,hs,he₀,heDomain,he,heInv,heVal,_,hRec⟩ := actual_adjoint_cover_chart S hν.ne' s z₀
    have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
    rw [← hS.atlasReduction.1 s] at hTangent
    obtain ⟨I,hIs,hI⟩ := all_native_recoders_smooth_inverse S s (p := p) q e hs hTangent (by
      intro word
      obtain ⟨R, hRSmooth, hRValue⟩ := hRec p word
      refine ⟨R, hRSmooth, ?_⟩
      intro T' z hz
      simpa only [NativeAdjointRawCoordinates.tensorCoefficientArray, originalAxisTensorLift_value,
        Function.comp_apply, EuclideanSpace.basisFun_apply] using hRValue T' z hz)
    let a := extChartAt (𝓡 4) q
    let τ := trivializationAt Adj Y q
    let _ : FiniteDimensional ℝ (AxisTensor Adj p) :=
      FiniteDimensional.of_injective (axisCoordEquiv p (stdOrthonormalBasis ℝ Adj)).toLinearMap
        (axisCoordEquiv p (stdOrthonormalBasis ℝ Adj)).injective
    let CML := (axisCoordEquiv p (stdOrthonormalBasis ℝ Adj)).toContinuousLinearEquiv.toContinuousLinearMap
    let g (z : Coord) : FArray p := I z (CML (f z))
    have hg : ContDiffOn ℝ ∞ g e.source := hIs.clm_apply (CML.contDiff.comp_contDiffOn hf.contDiffOn)
    have hgAt (z' : Coord) (hz' : z' ∈ e.source) :
        g z' = NativeAdjointRawCoordinates.tensorCoefficientArray E J b T q (e z') := by
      let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z', hs hz'⟩
      change I z' (CML (f z')) = _
      rw [show f z' = originalAxisTensorLift E C T w from (hRead w).symm]
      exact hI T z' hz'
    let get (l : Fin nr) : FArray p →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : (Fin p → Fin 4) × Fin nr => ℝ) (β,l)
    let reconstruct (v : FArray p) : Adj := ∑ l, get l v • b l
    have hReconstruct : ContDiff ℝ ∞ reconstruct :=
      ContDiff.sum (fun l _ => (get l).contDiff.smul contDiff_const)
    have ha₀ : e z₀.val = a q := by simpa only [q] using heVal z₀.val he₀
    have hae : a q ∈ e.target := ha₀ ▸ e.map_source he₀
    have hBaseC : ContMDiffAt (𝓡 4) 𝓘(ℝ,Coord) ∞ a q := contMDiffAt_extChartAt
    have hSmooth : ContMDiffAt (𝓡 4) 𝓘(ℝ,Adj) ∞
        (fun x => reconstruct (g (e.symm (a x)))) q := by
      have haInv := heInv.contDiffAt (e.open_target.mem_nhds hae)
      have hp : e.symm (a q) ∈ e.source := e.map_target hae
      have hloc := (hReconstruct.comp_contDiffOn hg).contDiffAt (e.open_source.mem_nhds hp)
      exact ((hloc.comp (a q) haInv).contMDiffAt.comp q hBaseC)
    apply (τ.contMDiffAt_section_iff (mem_baseSet_trivializationAt Adj Y q)).mpr
    apply hSmooth.congr_of_eventuallyEq
    have hNearSource : a.source ∈ 𝓝 q :=
      (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source (I := 𝓡 4) q)
    filter_upwards [hBaseC.continuousAt.tendsto.eventually (e.open_target.mem_nhds hae),
      hNearSource] with x hx hxSrc
    have heX : e.symm (a x) ∈ e.source := e.map_target hx
    have hy : a x ∈ a.target := a.map_source hxSrc
    have hxy : a.symm (a x) = x := a.left_inv hxSrc
    have hArgs (j : Fin p) : nativeChartCoordinateField (𝓡 4) q (axisBasis (β j))
        (a.symm (a x)) = chartFrame q (a x) (β j) :=
      nativeChartCoordinateField_inverseChart (𝓡 4) q _ hy
    symm
    change reconstruct (g (e.symm (a x))) =
      (τ ⟨x,T x (fun j => nativeChartCoordinateField (𝓡 4) q (axisBasis (β j)) x)⟩).2
    rw [hgAt _ heX, e.right_inv hx]
    conv_rhs => rw [← hxy]
    simp only [reconstruct, get, PiLp.proj_apply, NativeAdjointRawCoordinates.tensorCoefficientArray,
      CovariantWeakSobolev.tensorCoefficient, hArgs]
    exact b.sum_repr _
  intro q β
  by_cases hq : q.val ∈ Kf
  · obtain ⟨z,hz,hzq⟩ := hImage hq
    let z₀ : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hz,by
      change Φ z ∉ Set.range (Completion.surfaceMap disk)
      rw [hzq]
      exact q.property⟩
    have hBase : ASDAdjoint.coverPoint ν C.chart z₀ = q := Subtype.ext hzq
    exact Eq.mp (congrArg (fun x => ComponentSmooth x β) hBase) (hAtCover z₀ β)
  · have hNear : ∀ᶠ x : M in 𝓝 q, x.val ∉ Kf :=
      continuous_subtype_val.continuousAt.tendsto.eventually (hKf.isOpen_compl.mem_nhds hq)
    apply (Bundle.contMDiffAt_zeroSection ℝ Y).congr_of_eventuallyEq
    filter_upwards [hNear] with x hx
    rw [hZero x hx]; rfl


end NativeAxisTensorSmooth

theorem the_same_original_descended_axis_tensor_is_natively_smooth :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  0 < ν → S.GeometryConditions →
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    ∀ {p : ℕ} (f : Model 4 → ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      ContDiff ℝ ∞ f →
      ∀ Kf : Set (Completion.Ambient disk), IsClosed Kf → Kf ⊆ Φ '' U →
      ∀ T : ASDAdjoint.CovariantTensor E p,
        (∀ q : M, q.val ∉ Kf → T q = 0) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (a : Fin p → Model 4),
          f z.val a = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (a i)))) →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
  intro K disk ν omega S hν hS G M E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro s C U Φ p f hf Kf hKf hImage T hZero hPointRead
  have hRead (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      originalAxisTensorLift E C T z = f z.val := by
    ext1 a
    rw [originalAxisTensorLift_value]
    exact (hPointRead z a).symm
  exact NativeAxisTensorSmooth.actual_descended_tensor_is_smooth
    S hν hS s f hf Kf hKf hImage T hZero hRead

end KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
