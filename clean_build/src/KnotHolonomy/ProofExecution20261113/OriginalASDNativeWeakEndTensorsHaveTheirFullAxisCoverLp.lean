import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
universe u

private def expectedType : Prop :=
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
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let g := S.metricData.metric;
  let μ := S.measure;
  let modelOp := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let detPair := fun v w : V => v 0 * w 1 - v 1 * w 0;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (q₀ : M) (Q : Set Z),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    IsCompact Q → Q ⊆ U →
    let dx := (volume : Measure Z).restrict Q;
    let ρ := OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
      ν (S.metricData.surfaceMetrics s);
    let μQ := dx.withDensity (fun z => ENNReal.ofReal (ρ z));
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let read := fun (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : Z) =>
      if hz : z ∈ U₀ then
        let a : U₀ := ⟨z,hz⟩;
        let q := ASDAdjoint.coverPoint ν C.chart a;
        let t := T q (fun j => ASDAdjoint.coverTangent ν C.chart a (dir (w j)));
        let e := C.unitaryFrame a;
        ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      else 0;
    (∀ (u : ASDWeightedGauge.ContinuousGauge E),
      let f := read 0 (ASDWeightedGauge.gaugeTensor E u) (fun i => Fin.elim0 i);
      MemLp f 2 dx ∧ MemLp f 2 μQ ∧
      ∀ z ∈ U₀, ‖f z‖ = 1 ∧ ∀ v w : V,
        inner ℂ (modelOp (f z) v) (modelOp (f z) w) = inner ℂ v w ∧
        detPair (modelOp (f z) v) (modelOp (f z) w) = detPair v w) ∧
    ∀ p : ℕ, ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ T : CovariantSobolev.Tensor (n := 4) (V := Y) p,
        (∀ (q : M) (w : Fin p → Fin 4) (l : Fin r),
          CovariantWeakSobolev.LocallyL2
            (CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q)
            (CovariantWeakSobolev.tensorCoefficient X b T q w l)) →
        let t := CovariantWeakSobolev.weightedTensor X g b (fun _ => 1) T;
        MemLp t 2 μ →
        ∀ w : Fin p → Fin 4,
          MemLp (read p T w) 2 dx ∧ MemLp (read p T w) 2 μQ ∧
          eLpNorm (read p T w) 2 dx ≤ ENNReal.ofReal K₀ * eLpNorm t 2 μ ∧
          eLpNorm (read p T w) 2 μQ ≤ ENNReal.ofReal K₀ * eLpNorm t 2 μ


open OriginalASDDataToCoulombQuotient
open PhysicalTangentMetric
open scoped ComplexConjugate

private abbrev End := ASDWeightedGauge.EndModel
private abbrev Dir := Model 4
private abbrev ModelOp := SU2Model →L[ℂ] SU2Model
private abbrev basisSU := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
private abbrev basisDir := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm

private def frameEnd {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model) :
    ASDAdjoint.FrobeniusEnd W →ₗ[ℝ] End :=
  ((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv SU2Model).symm.restrictScalars ℝ).comp
    ((e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.operatorLinearEquiv W).restrictScalars ℝ).toLinearMap)

private theorem frameEnd_value {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (A : ASDAdjoint.FrobeniusEnd W) : frameEnd e A =
      (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd W A).comp
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem frameEnd_norm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (A : ASDAdjoint.FrobeniusEnd W) : ‖frameEnd e A‖ = ‖A‖ := by
  let F := ASDAdjoint.FrobeniusEnd.toEnd W A
  let P := e.conjStarAlgEquiv F
  have he : ASDAdjoint.FrobeniusEnd.toEnd SU2Model (frameEnd e A) = P := rfl
  have hstar : P.adjoint = e.conjStarAlgEquiv F.adjoint := by
    simpa only [P, ContinuousLinearMap.star_eq_adjoint] using
      (map_star e.conjStarAlgEquiv F).symm
  have hcomp : P.adjoint.comp P = e.conjStarAlgEquiv (F.adjoint.comp F) := by
    rw [hstar]
    simpa only [P, ContinuousLinearMap.mul_def] using
      (map_mul e.conjStarAlgEquiv F.adjoint F).symm
  have htrace : LinearMap.trace ℂ SU2Model ((P.adjoint.comp P).toLinearMap) =
      LinearMap.trace ℂ W ((F.adjoint.comp F).toLinearMap) := by
    rw [hcomp]
    have hc : (e.conjStarAlgEquiv (F.adjoint.comp F)).toLinearMap =
        e.toLinearEquiv.conj ((F.adjoint.comp F).toLinearMap) := by
      ext v
      rfl
    rw [hc, LinearMap.trace_conj']
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace, he, htrace]

private theorem unitary_frobenius_norm (A : End)
    (h : ∀ v w : SU2Model, inner ℂ (ASDAdjoint.FrobeniusEnd.toEnd SU2Model A v)
      (ASDAdjoint.FrobeniusEnd.toEnd SU2Model A w) = inner ℂ v w) : ‖A‖ = 1 := by
  let F := ASDAdjoint.FrobeniusEnd.toEnd SU2Model A
  have hAdj (v : SU2Model) : F.adjoint (F v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact h w v
  have hTrace : LinearMap.trace ℂ SU2Model (F.adjoint.comp F).toLinearMap = 2 := by
    have he : (F.adjoint.comp F).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact hAdj v
    rw [he, LinearMap.trace_id]
    simp
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ SU2Model (F.adjoint.comp F).toLinearMap).re = _
  rw [hTrace]
  norm_num

private theorem original_norm_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    Continuous (fun z : ASDWeightedGauge.OriginalTotal E => ‖z.snd‖) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hLift : Continuous (fun z : ASDWeightedGauge.OriginalTotal E =>
      (⟨z.proj.val, z.snd⟩ : TotalSpace SU2Model E.AmbientFiber)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(continuous_subtype_val.comp (FiberBundle.continuous_proj SU2Model E.Fiber)).continuousAt, ?_⟩
    exact ((trivializationAt SU2Model E.Fiber z₀.proj).continuousAt
      FiberBundle.mem_trivializationAt_proj_source).snd
  have hSq : Continuous (fun z : ASDWeightedGauge.OriginalTotal E => ‖z.snd‖ ^ 2) :=
    E.bundle.normSquare_smooth.continuous.comp hLift
  exact (Real.continuous_sqrt.comp hSq).congr fun z => Real.sqrt_sq (norm_nonneg _)

private theorem original_sub_total_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {D : Type*} [TopologicalSpace D]
    (q : D → ASDGeometry.Complement G) (v w : (x : D) → E.Fiber (q x))
    (hv : Continuous (fun x => (⟨q x,v x⟩ : ASDWeightedGauge.OriginalTotal E)))
    (hw : Continuous (fun x => (⟨q x,w x⟩ : ASDWeightedGauge.OriginalTotal E))) :
    Continuous (fun x => (⟨q x,v x - w x⟩ : ASDWeightedGauge.OriginalTotal E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  let e := trivializationAt SU2Model E.Fiber (q x)
  have hq : Continuous q := (FiberBundle.continuous_proj SU2Model E.Fiber).comp hv
  have hmem : q x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv' : ContinuousAt (fun y => (e ⟨q y,v y⟩).2) x :=
    ((e.continuousAt (e.mem_source.mpr hmem)).comp hv.continuousAt).snd
  have hw' : ContinuousAt (fun y => (e ⟨q y,w y⟩).2) x :=
    ((e.continuousAt (e.mem_source.mpr hmem)).comp hw.continuousAt).snd
  refine ⟨hq.continuousAt, (hv'.sub hw').congr_of_eventuallyEq ?_⟩
  filter_upwards [hq.continuousAt.eventually_mem (e.open_baseSet.mem_nhds hmem)] with y hy
  exact (e.toPretrivialization.linear ℂ hy).map_sub (v y) (w y)

private theorem native_frame_apply_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {D : Type*} [TopologicalSpace D]
    (q : D → ASDGeometry.Complement G) (e : (x : D) → E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model)
    (v : (x : D) → E.Fiber (q x))
    (hinv : ∀ b : SU2Model,
      Continuous (fun x => (⟨q x,(e x).symm b⟩ : ASDWeightedGauge.OriginalTotal E)))
    (h : Continuous (fun x => (⟨q x,v x⟩ : ASDWeightedGauge.OriginalTotal E))) :
    Continuous (fun x => e x (v x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := e x (v x)
  let f := fun y => ‖v y - (e y).symm b‖
  have hnorm : Continuous f := (original_norm_continuous E).comp
    (original_sub_total_continuous E q v (fun y => (e y).symm b) h (hinv b))
  have hzero : f x = 0 := by simp [f,b]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hf : Tendsto f (𝓝 x) (𝓝 0) := hzero ▸ hnorm.continuousAt
  convert hf using 1
  ext y
  change ‖e y (v y) - b‖ = ‖v y - (e y).symm b‖
  simpa only [map_sub, LinearIsometryEquiv.apply_symm_apply] using
    (e y).norm_map (v y - (e y).symm b)

private def fromColumn (i : Fin 2) : SU2Model →L[ℂ] ModelOp :=
  ContinuousLinearMap.smulRightL ℂ SU2Model SU2Model (basisSU.coord i).toContinuousLinearMap

private theorem rebuild_operator (F : ModelOp) :
    (∑ i : Fin 2, fromColumn i (F (basisSU i))) = F := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  change (∑ i : Fin 2, basisSU.repr v i • F (basisSU i)) = F v
  simp_rw [← map_smul]
  rw [← map_sum, basisSU.sum_repr]

private theorem frameEnd_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {D : Type*} [TopologicalSpace D]
    (q : D → ASDGeometry.Complement G) (e : (x : D) → E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model)
    (A : (x : D) → ASDWeightedGauge.EndFiber E (q x))
    (hinv : ∀ b : SU2Model,
      Continuous (fun x => (⟨q x,(e x).symm b⟩ : ASDWeightedGauge.OriginalTotal E)))
    (hA : ∀ b : SU2Model, Continuous (fun x => (⟨q x,ASDAdjoint.FrobeniusEnd.toEnd
      (E.Fiber (q x)) (A x) ((e x).symm b)⟩ : ASDWeightedGauge.OriginalTotal E))) :
    Continuous (fun x => frameEnd (e x) (A x)) := by
  let col (i : Fin 2) (x : D) := e x (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (q x)) (A x) ((e x).symm (basisSU i)))
  have hc (i : Fin 2) : Continuous (col i) :=
    native_frame_apply_continuous E q e _ hinv (hA (basisSU i))
  have hSum : Continuous (fun x => ∑ i : Fin 2, fromColumn i (col i x)) := by
    simp only [Fin.sum_univ_two]
    exact ((fromColumn 0).continuous.comp (hc 0)).add ((fromColumn 1).continuous.comp (hc 1))
  refine ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.continuous.comp hSum).congr ?_
  intro x
  rw [Function.comp_apply]
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact rebuild_operator ((e x).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd _ (A x)))

private theorem extend_off_axis_aestronglyMeasurable {A : Type*}
    [NormedAddCommGroup A] {U : Set Dir} (hU : IsOpen U) {f : Dir → A}
    (h : AEStronglyMeasurable f ((volume : Measure Dir).restrict U))
    (hz : ∀ z ∉ U, f z = 0) : AEStronglyMeasurable f volume := by
  have hE : U.indicator f = f := by
    funext z
    by_cases h : z ∈ U
    · simp [h]
    · simp [h,hz z h]
  rw [← hE]
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2 h

set_option linter.style.haveILetI false in
private theorem restrict_aestronglyMeasurable_of_local {A : Type*}
    [NormedAddCommGroup A] (U : Set Dir) (f : Dir → A)
    (h : ∀ z ∈ U, ∃ W : Set Dir, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      AEStronglyMeasurable f ((volume : Measure Dir).restrict W)) :
    AEStronglyMeasurable f ((volume : Measure Dir).restrict U) := by
  classical
  choose W hW hzW hWU hfm using fun z : U => h z.val z.property
  obtain ⟨s, hs, hc⟩ := (IsLindelof.of_coe (s := U)).elim_countable_subcover W hW
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hzW ⟨z,hz⟩⟩)
  letI : Countable s := hs.to_subtype
  have he : U = ⋃ i : s, W i.val := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hz)
      obtain ⟨hiS,hzi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,hiS⟩,hzi⟩
    · exact iUnion_subset fun i => hWU i.val
  rw [he,aestronglyMeasurable_iUnion_iff]
  exact fun i => hfm i.val


private theorem source_to_chart_ae {A : Type*} [NormedAddCommGroup A]
    (W B : Set Dir) (hW : IsOpen W) (τ : Dir → Dir) (hτ : ContDiffOn ℝ 1 τ W)
    (hInj : InjOn τ W) (hB : MapsTo τ W B)
    (hDet : ∀ z ∈ W, (fderiv ℝ τ z).det ≠ 0)
    {f : Dir → A} (hf : AEStronglyMeasurable f ((volume : Measure Dir).restrict B)) :
    AEStronglyMeasurable (f ∘ τ) ((volume : Measure Dir).restrict W) := by
  let dx := (volume : Measure Dir).restrict W
  let J := fun z => ENNReal.ofReal |(fderiv ℝ τ z).det|
  let dJ := dx.withDensity J
  have hJD : ContinuousOn J W := ENNReal.continuous_ofReal.comp_continuousOn
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hτ.continuousOn_fderiv_of_isOpen hW le_rfl)).abs)
  have hPos : ∀ᵐ z ∂dx, J z ≠ 0 := (ae_restrict_mem hW.measurableSet).mono fun z hz =>
    ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hDet z hz)))
  have hd : dx ≪ dJ := withDensity_absolutelyContinuous' (hJD.aemeasurable hW.measurableSet) hPos
  have hτAE : AEMeasurable τ dx := hτ.continuousOn.aemeasurable hW.measurableSet
  have hτJ : AEMeasurable τ dJ := hτAE.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : Measure.map τ dJ = (volume : Measure Dir).restrict (τ '' W) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hW.measurableSet.nullMeasurableSet
      (fun z hz => ((hτ.differentiableOn (by norm_num)).differentiableAt
        (hW.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt) hInj
  have hAC : Measure.map τ dx ≪ Measure.map τ dJ := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hZero
    rw [Measure.map_apply_of_aemeasurable hτJ hA] at hZero
    rw [Measure.map_apply_of_aemeasurable hτAE hA]
    exact hd hZero
  rw [hmap] at hAC
  exact ((hf.mono_measure (Measure.restrict_mono (image_subset_iff.mpr hB) le_rfl)).mono_ac
    hAC).comp_aemeasurable hτAE

private theorem det_of_injective (A : Dir →L[ℝ] Dir) (hA : Injective A) : A.det ≠ 0 := by
  have hker : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hA
  have hunit := (LinearMap.isUnit_iff_ker_eq_bot A.toLinearMap).mpr hker
  exact (LinearMap.isUnit_det _ hunit).ne_zero

private theorem norm_of_slot_bound
    {n p r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : M → Type*}
    [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℝ (Y x)]
    [TopologicalSpace (TotalSpace F Y)] [FiberBundle F Y] [VectorBundle ℝ F Y]
    [ContMDiffVectorBundle ∞ F Y (𝓡 n)]
    (g : SmoothMetric (n := n) M) (q : M) (b : Module.Basis (Fin r) ℝ F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (Y q))
    (v : Fin p → TangentSpace (𝓡 n) q) :
    ‖T v‖ ≤ (Fintype.card (Fin p → Fin n) : ℝ) *
      ‖CFCMetricReadout.originalTensorReadout F g q b T‖ *
      ∏ j, ‖(PhysicalTangent.toNative g q).symm (v j)‖ := by
  let B := CFCMetricReadout.originalMetricONB g q
  let Tp := PhysicalTangent.physicalTensor g q T
  let R := ‖CFCMetricReadout.originalTensorReadout F g q b T‖
  have hSq : (∑ a : Fin p → Fin n, ‖Tp (fun j => B (a j))‖ ^ 2) = R ^ 2 :=
    (CFCMetricReadout.originalTensorReadout_norm_sq F g q b B T).symm
  exact original_multilinear_value_le_full_frame_square_sum B Tp R (norm_nonneg _) hSq
    (fun j => (PhysicalTangent.toNative g q).symm (v j))

private theorem expand_tensor_slots {p : ℕ} {D A : Type*}
    [AddCommMonoid D] [Module ℝ D] [TopologicalSpace D]
    [AddCommMonoid A] [Module ℝ A] [TopologicalSpace A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => D) A)
    (c : Fin p → Fin 4 → ℝ) (B : Fin 4 → D) :
    T (fun j => ∑ i : Fin 4, c j i • B i) =
      ∑ k : Fin p → Fin 4, (∏ j, c j (k j)) • T (fun j => B (k j)) := by
  change T.toMultilinearMap (fun j => ∑ i : Fin 4, c j i • B i) =
    ∑ k : Fin p → Fin 4, (∏ j, c j (k j)) • T.toMultilinearMap (fun j => B (k j))
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]





set_option maxHeartbeats 500000 in
private theorem cover_frame_inverse_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {ν : ℕ} {omega : ℝ} (E : FramedSU2Bundle.{u} disk G)
    (C : ASDAdjoint.OrbifoldChart E ν omega) (v : SU2Model) :
    Continuous (fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      (⟨ASDAdjoint.coverPoint ν C.chart z,(C.unitaryFrame z).symm v⟩ :
        ASDWeightedGauge.OriginalTotal E)) := by
  let U : TopologicalSpace.Opens Dir := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  let pull : U × SU2Model → ASDWeightedGauge.OriginalTotal E :=
    fun z => ⟨ASDAdjoint.coverPoint ν C.chart z.1,(C.unitaryFrame z.1).symm z.2⟩
  have hs := C.frame_inverse_smooth
  have hc : Continuous pull := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (continuousWithinAt_univ _ _).1 ((hs p).1)
  let enter : U → U × SU2Model := fun z => (z,v)
  have he : Continuous enter := continuous_id.prodMk (continuous_const (y := v))
  have hcomp : Continuous (pull ∘ enter) := hc.comp he
  exact hcomp


private def slotMeasurabilityType : Prop :=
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
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let g := S.metricData.metric;
  let μ := S.measure;
  let modelOp := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let detPair := fun v w : V => v 0 * w 1 - v 1 * w 0;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (q₀ : M) (Q : Set Z),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    IsCompact Q → Q ⊆ U →
    let dx := (volume : Measure Z).restrict Q;
    let ρ := OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
      ν (S.metricData.surfaceMetrics s);
    let μQ := dx.withDensity (fun z => ENNReal.ofReal (ρ z));
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let read := fun (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : Z) =>
      if hz : z ∈ U₀ then
        let a : U₀ := ⟨z,hz⟩;
        let q := ASDAdjoint.coverPoint ν C.chart a;
        let t := T q (fun j => ASDAdjoint.coverTangent ν C.chart a (dir (w j)));
        let e := C.unitaryFrame a;
        ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      else 0;
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Y) p),
      (∀ (q : M) (w : Fin p → Fin 4) (l : Fin r),
        CovariantWeakSobolev.LocallyL2
          (CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q)
          (CovariantWeakSobolev.tensorCoefficient X b T q w l)) →
      ∀ w : Fin p → Fin 4, AEStronglyMeasurable (read p T w) volume

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2000000 in
private theorem actual_cover_slot_ae : slotMeasurabilityType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro Z b r g μ modelOp ofOp detPair hGeom s q₀ Q C U U₀
  letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro hQ hQU dx ρ μQ dir read
  let cover := ASDAdjoint.coverPoint ν C.chart
  let P : Z → M := fun z => if hz : z ∈ U₀ then cover ⟨z,hz⟩ else q₀
  have hP (z : U₀) : P z.val = cover z := dite_eq_left z.property
  have hPdiff : ContMDiffOn 𝓘(ℝ,Dir) (𝓡 4) ∞ P U₀ := by
    intro z hz
    obtain ⟨e,hze,he,hd,_⟩ := original_complement_uniformizing_map_smooth_local_inverse
      G (Nat.ne_of_gt hGeom.metric.1) C.chart ⟨z,hz⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [C.offAxis_open.mem_nhds hz, e.open_source.mem_nhds hze] with y hy hye
    exact (hP ⟨y,hy⟩).trans (he ⟨y,hy⟩ hye).symm
  have hTangent (z : U₀) (v : Dir) :
      mfderiv 𝓘(ℝ,Dir) (𝓡 4) P z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        ASDAdjoint.coverTangent ν C.chart z v := by
    apply original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart z P
      ((hPdiff z.val z.property).contMDiffAt (C.offAxis_open.mem_nhds z.property))
    filter_upwards [C.offAxis_open.mem_nhds z.property] with y hy
    change (P y).val = _
    rw [hP ⟨y,hy⟩]
    rfl
  have hRead {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : U₀) :
      read p T w z.val = frameEnd (C.unitaryFrame z)
        (T (cover z) (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (w j)))) := by
    rw [frameEnd_value]
    simp only [read, dite_eq_left z.property]
    rfl
  have hReadOff {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : Z) (hz : z ∉ U₀) : read p T w z = 0 := by
    simp only [read, dite_eq_right hz]
  have hInv (v : V) : Continuous (fun z : U₀ => (⟨cover z,(C.unitaryFrame z).symm v⟩ :
      ASDWeightedGauge.OriginalTotal E)) :=
    cover_frame_inverse_continuous E C v
  have hCover : Continuous cover :=
    (FiberBundle.continuous_proj V E.Fiber).comp (hInv 0)
  intro p T hLocal w
  let f := read p T w
  have hTanInj (z : U₀) : Injective (ASDAdjoint.coverTangent ν C.chart z) := by
    have h := same_original_normal_cover_tangent_injective G ν S.metricData hGeom.metric s
    rw [← hGeom.atlasReduction.1 s] at h
    exact h z
  have hfR : AEStronglyMeasurable f ((volume : Measure Z).restrict U₀) := by
    apply restrict_aestronglyMeasurable_of_local U₀ f
    intro z₀ hz₀
    obtain ⟨e,he₀,he,_,_⟩ := original_complement_uniformizing_map_smooth_local_inverse
      G (Nat.ne_of_gt hGeom.metric.1) C.chart ⟨z₀,hz₀⟩
    let a := P z₀
    let χ := extChartAt (𝓡 4) a
    let τ := (χ : M → Z) ∘ P
    let tr := trivializationAt X Y a
    have hBase : a ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ _
    have hχ₀ : a ∈ χ.source := mem_extChartAt_source a
    have hTar : χ a ∈ χ.target := χ.map_source hχ₀
    have hInvχ : ContinuousAt χ.symm (χ a) :=
      ((continuousOn_extChartAt_symm a) (χ a) hTar).continuousAt
        ((isOpen_extChartAt_target a).mem_nhds hTar)
    have hdom₀ : CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a ∈ 𝓝 (χ a) := by
      refine inter_mem ((isOpen_extChartAt_target a).mem_nhds hTar) ?_
      apply hInvχ
      rw [χ.left_inv hχ₀]
      exact tr.open_baseSet.mem_nhds hBase
    obtain ⟨δ,hδ,hδSub⟩ := Metric.mem_nhds_iff.mp hdom₀
    let Qloc := Metric.closedBall (χ a) (δ/2)
    have hQloc : IsCompact Qloc := isCompact_closedBall _ _
    have hsmall : δ / 2 < δ := by linarith
    have hQlocSub : Qloc ⊆ CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a :=
      (Metric.closedBall_subset_ball hsmall).trans hδSub
    have hP₀ : ContinuousAt P z₀ :=
      (hPdiff.continuousOn z₀ hz₀).continuousAt (C.offAxis_open.mem_nhds hz₀)
    have hχC : ContinuousAt (χ : M → Z) a :=
      ((continuousOn_extChartAt a) a hχ₀).continuousAt
        ((isOpen_extChartAt_source a).mem_nhds hχ₀)
    have hτC : ContinuousAt τ z₀ := hχC.comp hP₀
    have hSmall : {z : Z | z ∈ U₀ ∧ z ∈ e.source ∧ P z ∈ χ.source ∧
        P z ∈ tr.baseSet ∧ τ z ∈ Metric.ball (χ a) (δ/2)} ∈ 𝓝 z₀ := by
      exact inter_mem (C.offAxis_open.mem_nhds hz₀)
        (inter_mem (e.open_source.mem_nhds he₀)
          (inter_mem (hP₀ ((isOpen_extChartAt_source a).mem_nhds hχ₀))
            (inter_mem (hP₀ (tr.open_baseSet.mem_nhds hBase))
              (hτC (Metric.ball_mem_nhds _ (by linarith : 0 < δ/2))))))
    obtain ⟨ε,hε,hSmallSub⟩ := Metric.mem_nhds_iff.mp hSmall
    let W := Metric.ball z₀ ε
    have hW : IsOpen W := Metric.isOpen_ball
    have hWoff (z : W) : z.val ∈ U₀ := (hSmallSub z.property).1
    let oz (z : W) : U₀ := ⟨z.val,hWoff z⟩
    have hzE (z : W) : z.val ∈ e.source := (hSmallSub z.property).2.1
    have hzχ (z : W) : P z.val ∈ χ.source := (hSmallSub z.property).2.2.1
    have hzTr (z : W) : cover (oz z) ∈ tr.baseSet := by
      rw [← hP (oz z)]
      exact (hSmallSub z.property).2.2.2.1
    have hzQ (z : W) : τ z.val ∈ Qloc :=
      Metric.ball_subset_closedBall (hSmallSub z.property).2.2.2.2
    have hζ (z : W) : χ.symm (τ z.val) = cover (oz z) :=
      (χ.left_inv (hzχ z)).trans (hP (oz z))
    have hDiffPW := hPdiff.mono (fun z hz => hWoff ⟨z,hz⟩)
    have hτDiff : ContDiffOn ℝ ∞ τ W := by
      have hχD : ContMDiffOn (𝓡 4) (𝓡 4) ∞ χ χ.source := by
        simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := a))
      exact (hχD.comp hDiffPW (fun z hz => hzχ ⟨z,hz⟩)).contDiffOn
    have hτInj : InjOn τ W := by
      intro y hy z hz h
      have hPyz : P y = P z := χ.injOn (hzχ ⟨y,hy⟩) (hzχ ⟨z,hz⟩) h
      apply e.injOn (hzE ⟨y,hy⟩) (hzE ⟨z,hz⟩)
      rw [he (oz ⟨y,hy⟩) (hzE ⟨y,hy⟩),he (oz ⟨z,hz⟩) (hzE ⟨z,hz⟩)]
      exact (hP (oz ⟨y,hy⟩)).symm.trans (hPyz.trans (hP (oz ⟨z,hz⟩)))
    have hDerivative (z : W) (v : Z) : ASDAdjoint.coverTangent ν C.chart (oz z) v =
        mfderiv 𝓘(ℝ,Dir) (𝓡 4) χ.symm (τ z.val)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z.val)).symm (fderiv ℝ τ z.val v)) := by
      rw [← hTangent (oz z) v]
      exact original_model_map_derivative_through_preferred_chart P W hW hDiffPW a
        (fun y hy => hzχ ⟨y,hy⟩) z.val z.property
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
    have hτDet (z : Z) (hz : z ∈ W) : (fderiv ℝ τ z).det ≠ 0 := by
      apply det_of_injective
      intro v u h
      apply hTanInj (oz ⟨z,hz⟩)
      rw [hDerivative ⟨z,hz⟩ v,hDerivative ⟨z,hz⟩ u,h]
    let α (j : Fin p) (i : Fin 4) (z : Z) :=
      basisDir.repr (fderiv ℝ τ z (dir (w j))) i
    have hα (j : Fin p) (i : Fin 4) : ContinuousOn (α j i) W := by
      exact (basisDir.coord i).toContinuousLinearMap.continuous.comp_continuousOn
        ((hτDiff.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const)
    have hSlot (z : W) (j : Fin p) :
        ASDAdjoint.coverTangent ν C.chart (oz z) (dir (w j)) =
          ∑ i : Fin 4, α j i z.val • chartFrame a (τ z.val) i := by
      rw [hDerivative z (dir (w j))]
      have hrep := basisDir.sum_repr (fderiv ℝ τ z.val (dir (w j)))
      have h := congrArg (fun u : Z => mfderiv 𝓘(ℝ,Dir) (𝓡 4) χ.symm (τ z.val)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z.val)).symm u)) hrep
      simpa only [map_sum,map_smul,α,chartFrame,basisDir,OrthonormalBasis.coe_toBasis] using h.symm
    let coeff (k : Fin p → Fin 4) (l : Fin r) (z : Z) :=
      CovariantWeakSobolev.tensorCoefficient X b T a k l (τ z)
    let dxW := (volume : Measure Z).restrict W
    have hCoeff (k : Fin p → Fin 4) (l : Fin r) : AEStronglyMeasurable (coeff k l) dxW :=
      source_to_chart_ae W Qloc hW τ (hτDiff.of_le (by simp)) hτInj
        (fun z hz => hzQ ⟨z,hz⟩) hτDet ((hLocal a k l Qloc hQloc hQlocSub).aestronglyMeasurable)
    let basisLocal (l : Fin r) (z : W) := tr.symmL ℝ (cover (oz z)) (b l)
    have hOz : Continuous oz := continuous_subtype_val.subtype_mk _
    have hBasisTotal (l : Fin r) : Continuous (fun z : W =>
        (⟨cover (oz z),basisLocal l z⟩ : TotalSpace X Y)) := by
      apply continuousOn_univ.mp
      have hPair : Continuous (fun z : W => (cover (oz z),b l)) :=
        (hCover.comp hOz).prodMk (continuous_const (y := b l))
      have hC : ContinuousOn (fun z : W => (⟨cover (oz z),tr.symm (cover (oz z)) (b l)⟩ :
          TotalSpace X Y)) univ :=
        tr.continuousOn_symm.comp hPair.continuousOn (fun z _ => ⟨hzTr z,mem_univ _⟩)
      refine hC.congr fun z _ => ?_
      rw [show basisLocal l z = tr.symm (cover (oz z)) (b l) from tr.symmL_apply (hzTr z) (b l)]
    have hBasisOp (l : Fin r) : Continuous (fun z : W =>
        (⟨cover (oz z), ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (cover (oz z))) (basisLocal l z)⟩ :
          TotalSpace ModelOp (fun q : M => E.Fiber q →L[ℂ] E.Fiber q))) :=
      continuous_induced_rng.mp (hBasisTotal l)
    let frameBasis (l : Fin r) (z : Z) : End :=
      if hz : z ∈ W then frameEnd (C.unitaryFrame (oz ⟨z,hz⟩)) (basisLocal l ⟨z,hz⟩) else 0
    have hFrameBasis (l : Fin r) : AEStronglyMeasurable (frameBasis l) dxW := by
      apply ContinuousOn.aestronglyMeasurable _ hW.measurableSet
      apply continuousOn_iff_continuous_domRestrict.mpr
      refine (frameEnd_continuous E (cover ∘ oz) (fun z => C.unitaryFrame (oz z))
        (basisLocal l) (fun v => (hInv v).comp hOz)
        (fun v => (hBasisOp l).clm_bundle_apply ((hInv v).comp hOz))).congr ?_
      intro z
      change _ = frameBasis l z.val
      simp only [frameBasis,dite_eq_left z.property]
      rfl
    let localValue (z : Z) : End :=
      ∑ k : Fin p → Fin 4, (∏ j, α j (k j) z) •
        ∑ l : Fin r, coeff k l z • frameBasis l z
    have hMeasV : AEStronglyMeasurable localValue dxW := by
      apply Finset.aestronglyMeasurable_fun_sum
      intro k _
      apply AEStronglyMeasurable.smul (𝕜 := ℝ)
      · exact Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
          (hα j (k j)).aestronglyMeasurable hW.measurableSet
      · exact Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
          AEStronglyMeasurable.smul (𝕜 := ℝ) (hCoeff k l) (hFrameBasis l)
    refine ⟨W,hW,Metric.mem_ball_self hε,fun z hz => hWoff ⟨z,hz⟩,?_⟩
    apply hMeasV.congr
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    let z' : W := ⟨z,hz⟩
    let o := oz z'
    let equiv := tr.continuousLinearEquivAt ℝ (cover o) (hzTr z')
    have hSection (k : Fin p → Fin 4) :
        T (cover o) (fun j => chartFrame a (τ z) (k j)) =
          ∑ l : Fin r, coeff k l z • basisLocal l z' := by
      let v := T (cover o) (fun j => chartFrame a (τ z) (k j))
      have hcoord (l : Fin r) : coeff k l z = b.repr (equiv v) l := by
        change coeff k l z = b.repr (tr ⟨cover o,v⟩).2 l
        have heq : χ.symm (τ z) = cover o := hζ z'
        exact congrArg (fun q : M => b.repr (tr ⟨q,T q (fun j =>
          (show TangentSpace (𝓡 4) q from chartFrame a (τ z) (k j)))⟩).2 l) heq
      change v = _
      simp_rw [hcoord]
      have hv := congrArg equiv.symm (b.sum_repr (equiv v))
      simp only [map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] at hv
      have hBasisEq : (⇑equiv.symm : X → Y (cover o)) = tr.symmL ℝ (cover o) :=
        tr.symm_continuousLinearEquivAt_eq (hzTr z')
      simpa only [hBasisEq,basisLocal] using hv.symm
    let B : Fin 4 → TangentSpace (𝓡 4) (cover o) := fun i => chartFrame a (τ z) i
    have hs (j : Fin p) : ASDAdjoint.coverTangent ν C.chart o (dir (w j)) =
        ∑ i : Fin 4, α j i z • B i := hSlot z' j
    have hv := congrArg (T (cover o)) (funext hs)
    have hExpand := expand_tensor_slots (T (cover o)) (fun j i => α j i z) B
    have hFz := hRead T w o
    change localValue z = read p T w z
    rw [show read p T w z = _ from hFz, hv, hExpand]
    simp only [map_sum, map_smul, localValue]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (fun x : End => (∏ j, α j (k j) z) • x)
    rw [hSection k, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, show frameBasis l z = frameEnd (C.unitaryFrame o) (basisLocal l z') from
      dite_eq_left hz]
  have hfFull := extend_off_axis_aestronglyMeasurable C.offAxis_open hfR (hReadOff T w)
  exact hfFull

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2000000 in
theorem the_same_actual_native_weak_end_tensors_have_their_local_physical_frobenius_L2_slots :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro Z b r g μ modelOp ofOp detPair hGeom s q₀ Q C U U₀
  letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro hQ hQU dx ρ μQ dir read
  let cover := ASDAdjoint.coverPoint ν C.chart
  have hDir (i : Fin 4) : dir i = basisDir i := by
    simp [dir, basisDir, EuclideanSpace.basisFun_apply]
  have hDirNorm (i : Fin 4) : ‖dir i‖ = 1 := by
    rw [hDir]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i
  have hRead {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : U₀) :
      read p T w z.val = frameEnd (C.unitaryFrame z)
        (T (cover z) (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (w j)))) := by
    rw [frameEnd_value]
    simp only [read, dite_eq_left z.property]
    rfl
  have hReadOff {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := Y) p)
      (w : Fin p → Fin 4) (z : Z) (hz : z ∉ U₀) : read p T w z = 0 := by
    simp only [read, dite_eq_right hz]
  have hInv (v : V) : Continuous (fun z : U₀ => (⟨cover z,(C.unitaryFrame z).symm v⟩ :
      ASDWeightedGauge.OriginalTotal E)) :=
    cover_frame_inverse_continuous E C v
  have hCover : Continuous cover :=
    (FiberBundle.continuous_proj V E.Fiber).comp (hInv 0)
  have hρ : Continuous ρ := original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)
  have hDens : Measurable (fun z => ENNReal.ofReal (ρ z)) := hρ.measurable.ennreal_ofReal
  have hAC : μQ ≪ dx := withDensity_absolutelyContinuous _ _
  haveI : IsFiniteMeasure dx := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  obtain ⟨d, hd⟩ := hQ.bddAbove_image hρ.continuousOn
  have hμBound : μQ ≤ ENNReal.ofReal d • dx := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hd ⟨z,hz,rfl⟩)
  haveI : IsFiniteMeasure μQ := ⟨by
    refine (hμBound univ).trans_lt ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top dx univ)⟩
  constructor
  · intro u f
    have hfOn : ContinuousOn f U₀ := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hg (z : U₀) : f z.val = frameEnd (C.unitaryFrame z)
          (show Y (cover z) from (u.map (cover z)).toContinuousLinearMap) := by
        rw [show f = read 0 (ASDWeightedGauge.gaugeTensor E u) (fun i => Fin.elim0 i) from rfl,
          hRead]
        rfl
      refine (frameEnd_continuous E cover C.unitaryFrame
        (fun z => (show Y (cover z) from (u.map (cover z)).toContinuousLinearMap)) hInv
        (fun v => u.continuous.comp (hInv v))).congr ?_
      intro z
      exact (hg z).symm
    have hfM : AEStronglyMeasurable f volume := extend_off_axis_aestronglyMeasurable C.offAxis_open
      (hfOn.aestronglyMeasurable C.offAxis_open.measurableSet) (hReadOff _ _)
    have hSU (z : U₀) (v : V) :
        modelOp (f z.val) v = C.unitaryFrame z (u.map (cover z) ((C.unitaryFrame z).symm v)) := by
      have h := hRead (ASDWeightedGauge.gaugeTensor E u) (fun i => Fin.elim0 i) z
      rw [frameEnd_value] at h
      change modelOp (read 0 (ASDWeightedGauge.gaugeTensor E u) (fun i => Fin.elim0 i) z.val) v = _
      rw [h]
      rfl
    have hProps (z : U₀) : ‖f z.val‖ = 1 ∧ ∀ v w : V,
        inner ℂ (modelOp (f z.val) v) (modelOp (f z.val) w) = inner ℂ v w ∧
        detPair (modelOp (f z.val) v) (modelOp (f z.val) w) = detPair v w := by
      have h := actual_su_in_unitary_frame (C.unitaryFrame z) (E.bundle.determinant (cover z).val)
        (E.bundle.determinant_nonzero (cover z).val) (u.map (cover z))
        (u.hermitian (cover z)) (u.determinant (cover z))
      have hH (v w : V) : inner ℂ (modelOp (f z.val) v) (modelOp (f z.val) w) =
          inner ℂ v w := by rw [hSU z v,hSU z w]; exact h.1 v w
      refine ⟨unitary_frobenius_norm (f z.val) hH,fun v w => ⟨hH v w,?_⟩⟩
      rw [hSU z v,hSU z w]
      exact h.2 v w
    have hOne (z : Z) : ‖f z‖ ≤ 1 := by
      by_cases hz : z ∈ U₀
      · exact (hProps ⟨z,hz⟩).1.le
      · rw [show f z = 0 from hReadOff _ _ z hz, norm_zero]
        norm_num
    have hfm := hfM.mono_measure (Measure.restrict_le_self (s := Q))
    refine ⟨(memLp_const (1 : ℝ)).of_le hfm (Eventually.of_forall (by simpa using hOne)),
      (memLp_const (1 : ℝ)).of_le (hfm.mono_ac hAC) (Eventually.of_forall (by simpa using hOne)),
      fun z hz => hProps ⟨z,hz⟩⟩
  · intro p
    obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
    obtain ⟨A,hA,hAb⟩ := original_cover_metric_coordinates_bounded_on_compact gc Q hQ
    let Bnd : ℝ := (Fintype.card (Fin p → Fin 4) : ℝ) * A ^ p
    have hBnd : 0 < Bnd := mul_pos (by exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (Fin p → Fin 4))) (pow_pos hA _)
    have hNormal : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
    have hQD : Q ⊆ ASDGeometry.uniformizingSource G ν (S.metricData.normalCharts s) := by
      rw [← hNormal]
      exact hQU
    obtain ⟨c,hc,hDom⟩ := original_cover_compact_integral_le_same_native_measure G ν hGeom.metric.1
      S.metricData hGeom.metric.2.1 S.measure hGeom.volume s q₀ Q hQ hQD
    let K₀ := max (Bnd / Real.sqrt c) Bnd
    refine ⟨K₀,hBnd.trans_le (le_max_right _ _),?_⟩
    intro T hLocal t ht w
    let f := read p T w
    have hPoint (z : U₀) (hz : z.val ∈ Q) : ‖f z.val‖ ≤ Bnd * ‖t (cover z)‖ := by
      let v := fun j => ASDAdjoint.coverTangent ν C.chart z (dir (w j))
      have hV (j : Fin p) : ‖(PhysicalTangent.toNative g (cover z)).symm (v j)‖ ≤ A := by
        have hSq : ‖(PhysicalTangent.toNative g (cover z)).symm (v j)‖ ^ 2 ≤ A ^ 2 := by
          rw [PhysicalTangent.norm_sq_eq_g]
          change g.tensor (cover z) (v j) (v j) ≤ A ^ 2
          rw [show g.tensor (cover z) (v j) (v j) = _ from hgc z (dir (w j)) (dir (w j))]
          simpa only [hDirNorm, one_pow, mul_one] using hAb z.val hz (dir (w j))
        nlinarith [norm_nonneg ((PhysicalTangent.toNative g (cover z)).symm (v j))]
      have hProd : (∏ j, ‖(PhysicalTangent.toNative g (cover z)).symm (v j)‖) ≤ A ^ p := by
        calc
          _ ≤ ∏ _j : Fin p, A := Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hV j)
          _ = _ := by simp
      have hT : t (cover z) = CFCMetricReadout.originalTensorReadout X g (cover z) b (T (cover z)) := by
        ext i
        simp only [t, CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value,
          one_mul]
      rw [show f z.val = frameEnd (C.unitaryFrame z) (T (cover z) v) from hRead T w z, frameEnd_norm]
      calc
        _ ≤ (Fintype.card (Fin p → Fin 4) : ℝ) * ‖t (cover z)‖ *
            ∏ j, ‖(PhysicalTangent.toNative g (cover z)).symm (v j)‖ := by
          rw [hT]
          exact norm_of_slot_bound X g (cover z) b (T (cover z)) v
        _ ≤ (Fintype.card (Fin p → Fin 4) : ℝ) * ‖t (cover z)‖ * A ^ p :=
          mul_le_mul_of_nonneg_left hProd (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ = _ := by dsimp [Bnd]; ring


    have hfFull : AEStronglyMeasurable f volume :=
      actual_cover_slot_ae S hGeom s q₀ Q hQ hQU p T hLocal w
    have hfx : AEStronglyMeasurable f dx := hfFull.mono_measure Measure.restrict_le_self
    have hfy : AEStronglyMeasurable f μQ := hfx.mono_ac hAC
    let N := eLpNorm t 2 μ
    let F : M → ℝ≥0∞ := fun q => ENNReal.ofReal (Bnd ^ 2 * ‖t q‖ ^ 2)
    let Fcover : Z → ℝ≥0∞ := fun z => if hz : z ∈ U₀ then F (cover ⟨z,hz⟩) else 0
    let Fslot : Z → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z‖ ^ 2)
    have hF : AEMeasurable F μ :=
      ((ht.aestronglyMeasurable.norm.aemeasurable.pow_const 2).const_mul (Bnd ^ 2)).ennreal_ofReal
    have hFcover (z : U₀) : Fcover z.val = F (cover z) := dite_eq_left z.property
    have hFle (z : Z) (hz : z ∈ Q) : Fslot z ≤ Fcover z := by
      by_cases ho : z ∈ U₀
      · rw [show Fcover z = _ from hFcover ⟨z,ho⟩]
        exact ENNReal.ofReal_le_ofReal (by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (f z)) (hPoint ⟨z,ho⟩ hz) 2)
      · change ENNReal.ofReal (‖f z‖ ^ 2) ≤ Fcover z
        rw [show f z = 0 from hReadOff T w z ho,norm_zero]
        norm_num
    have hNative : (∫⁻ q, F q ∂μ) = ENNReal.ofReal (Bnd ^ 2) * N ^ 2 := by
      change (∫⁻ q, ENNReal.ofReal (Bnd ^ 2 * ‖t q‖ ^ 2) ∂μ) = _
      simp_rw [ENNReal.ofReal_mul (sq_nonneg Bnd)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ t ht.aestronglyMeasurable]
    have hSquareX : ENNReal.ofReal c * (∫⁻ z, Fslot z ∂dx) ≤
        ENNReal.ofReal (Bnd ^ 2) * N ^ 2 := by
      calc
        _ ≤ ENNReal.ofReal c * (∫⁻ z, Fcover z ∂dx) := by
          exact mul_le_mul_of_nonneg_left (lintegral_mono_ae ((ae_restrict_mem hQ.measurableSet).mono hFle)) zero_le
        _ ≤ ∫⁻ q, F q ∂μ := by
          rw [← hNormal] at hDom
          exact hDom F hF Fcover hFcover
        _ = _ := hNative
    have hSquareY : ENNReal.ofReal 1 * (∫⁻ z, Fslot z ∂μQ) ≤
        ENNReal.ofReal (Bnd ^ 2) * N ^ 2 := by
      have hFS : AEMeasurable Fslot μQ := (hfy.norm.aemeasurable.pow_const 2).ennreal_ofReal
      have hInt := original_cover_same_native_weighted_lintegral G ν hGeom.metric.1 S.metricData
        hGeom.metric.2.1 S.measure hGeom.volume s q₀
      rw [← hNormal] at hInt
      simp only [ENNReal.ofReal_one,one_mul]
      calc
        _ = ∫⁻ z in Q, ENNReal.ofReal (ρ z) * Fslot z :=
          lintegral_withDensity_eq_lintegral_mul₀' hDens.aemeasurable hFS
        _ ≤ ∫⁻ z in Q, ENNReal.ofReal (ρ z) * Fcover z := by
          exact setLIntegral_mono' hQ.measurableSet fun z hz => mul_le_mul_of_nonneg_left (hFle z hz) zero_le
        _ ≤ ∫⁻ z in U, ENNReal.ofReal (ρ z) * Fcover z := lintegral_mono_set hQU
        _ = ∫⁻ q in (originalComplementAdaptedChart G C.chart q₀).target, F q ∂μ :=
          hInt F hF Fcover hFcover
        _ ≤ ∫⁻ q, F q ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := hNative
    have hxLp : eLpNorm f 2 dx ≤ ENNReal.ofReal K₀ * N := by
      apply (original_positive_weighted_L2_square_finite_constant dx f hfx c Bnd
        hc hBnd.le N hSquareX).trans
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le
    have hyLp : eLpNorm f 2 μQ ≤ ENNReal.ofReal K₀ * N := by
      have hy := original_positive_weighted_L2_square_finite_constant μQ f hfy 1 Bnd
        one_pos hBnd.le N hSquareY
      apply hy.trans
      simp only [Real.sqrt_one,div_one]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le
    have hFin : ENNReal.ofReal K₀ * N < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht.eLpNorm_lt_top
    exact ⟨hxLp.trans_lt hFin,hyLp.trans_lt hFin,hxLp,hyLp⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
