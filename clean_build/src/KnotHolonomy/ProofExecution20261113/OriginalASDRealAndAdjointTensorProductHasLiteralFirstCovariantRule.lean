import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1487:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bc819c070d8f_B1487_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def leftBlock {W : Type*} {p r : ℕ} (v : Fin (p+r) → W) : Fin p → W :=
  fun i => v (Fin.castAdd r i)

private def rightBlock {W : Type*} {p r : ℕ} (v : Fin (p+r) → W) : Fin r → W :=
  fun i => v (Fin.natAdd p i)

private theorem left_append {W : Type*} {p r : ℕ} (v : Fin p → W) (w : Fin r → W) :
    leftBlock (Fin.append v w) = v := funext (Fin.append_left v w)

private theorem right_append {W : Type*} {p r : ℕ} (v : Fin p → W) (w : Fin r → W) :
    rightBlock (Fin.append v w) = w := funext (Fin.append_right v w)

private theorem castAdd_ne_natAdd {p r : ℕ} (i : Fin p) (j : Fin r) :
    Fin.castAdd r i ≠ Fin.natAdd p j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = p + j.val at hv
  omega

private theorem left_update_left {W : Type*} {p r : ℕ}
    [DecidableEq (Fin (p+r))] (v : Fin (p+r) → W) (i : Fin p) (x : W) :
    leftBlock (Function.update v (Fin.castAdd r i) x) =
      Function.update (leftBlock v) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [leftBlock]
  · have hn : Fin.castAdd r j ≠ Fin.castAdd r i :=
      fun h' => h (Fin.ext (congrArg (fun z : Fin (p+r) => z.val) h'))
    simp only [leftBlock, Function.update_of_ne hn, Function.update_of_ne h]

private theorem right_update_left {W : Type*} {p r : ℕ}
    [DecidableEq (Fin (p+r))] (v : Fin (p+r) → W) (i : Fin p) (x : W) :
    rightBlock (Function.update v (Fin.castAdd r i) x) = rightBlock v := by
  funext j
  simp only [rightBlock, Function.update_of_ne (Ne.symm (castAdd_ne_natAdd i j))]

private theorem left_update_right {W : Type*} {p r : ℕ}
    [DecidableEq (Fin (p+r))] (v : Fin (p+r) → W) (i : Fin r) (x : W) :
    leftBlock (Function.update v (Fin.natAdd p i) x) = leftBlock v := by
  funext j
  simp only [leftBlock, Function.update_of_ne (castAdd_ne_natAdd j i)]

private theorem right_update_right {W : Type*} {p r : ℕ}
    [DecidableEq (Fin (p+r))] (v : Fin (p+r) → W) (i : Fin r) (x : W) :
    rightBlock (Function.update v (Fin.natAdd p i) x) =
      Function.update (rightBlock v) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rightBlock]
  · have hn : Fin.natAdd p j ≠ Fin.natAdd p i :=
      fun h' => h ((Fin.natAdd_inj p).mp h')
    simp only [rightBlock, Function.update_of_ne hn, Function.update_of_ne h]

private def productMultilinear
    {W V : Type*} [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V) :
    MultilinearMap ℝ (fun _ : Fin (p+r) => W) V where
  toFun v := a (leftBlock v) • b (rightBlock v)
  map_update_add' := by
    intro dec v i x y
    change a (leftBlock (Function.update v i (x+y))) • b (rightBlock (Function.update v i (x+y))) =
      a (leftBlock (Function.update v i x)) • b (rightBlock (Function.update v i x)) +
      a (leftBlock (Function.update v i y)) • b (rightBlock (Function.update v i y))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [left_update_left, right_update_left, a.map_update_add, add_smul]
    · simp only [left_update_right, right_update_right, b.map_update_add, smul_add]
  map_update_smul' := by
    intro dec v i c x
    change a (leftBlock (Function.update v i (c • x))) • b (rightBlock (Function.update v i (c • x))) =
      c • (a (leftBlock (Function.update v i x)) • b (rightBlock (Function.update v i x)))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [left_update_left, right_update_left, a.map_update_smul]
      exact mul_smul c _ _
    · simp only [left_update_right, right_update_right, b.map_update_smul]
      exact smul_comm _ _ _

private theorem productMultilinear_bound
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V) (v : Fin (p+r) → W) :
    ‖productMultilinear a b v‖ ≤ (‖a‖*‖b‖) * ∏ i, ‖v i‖ := by
  change ‖a (leftBlock v) • b (rightBlock v)‖ ≤ _
  rw [norm_smul, Fin.prod_univ_add]
  calc
    _ ≤ (‖a‖ * ∏ i, ‖leftBlock v i‖) * (‖b‖ * ∏ i, ‖rightBlock v i‖) :=
      mul_le_mul (a.le_opNorm _) (b.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by
      change (‖a‖ * ∏ i : Fin p, ‖v (Fin.castAdd r i)‖) *
        (‖b‖ * ∏ j : Fin r, ‖v (Fin.natAdd p j)‖) = _
      ring

private def tensorProduct
    {W V : Type*} [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] [ContinuousSMul ℝ V] {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => W) V where
  toMultilinearMap := productMultilinear a b
  cont := (a.cont.comp (continuous_pi fun i => continuous_apply (Fin.castAdd r i))).smul
    (b.cont.comp (continuous_pi fun j => continuous_apply (Fin.natAdd p j)))

private theorem tensorProduct_apply
    {W V : Type*} [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] [ContinuousSMul ℝ V] {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V) (v : Fin (p+r) → W) :
    tensorProduct a b v = a (leftBlock v) • b (rightBlock v) := rfl

private def tensorProductCLM
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (p r : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => W) V :=
  (LinearMap.mk₂ ℝ (fun a b => tensorProduct a b)
    (by
      intro a a' b
      ext v
      simp only [tensorProduct_apply, add_apply, add_smul])
    (by
      intro c a b
      ext v
      simp only [tensorProduct_apply, smul_apply]
      exact mul_smul c _ _)
    (by
      intro a b b'
      ext v
      simp only [tensorProduct_apply, add_apply, smul_add])
    (by
      intro c a b
      ext v
      simp only [tensorProduct_apply, smul_apply]
      exact smul_comm _ _ _)).mkContinuous₂ 1 (by
        intro a b
        rw [one_mul]
        exact ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (productMultilinear_bound a b))

private theorem tensorProduct_contDiffOn
    {D W V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p r : ℕ} {s : Set D}
    (a : D → ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (b : D → ContinuousMultilinearMap ℝ (fun _ : Fin r => W) V)
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun x => tensorProduct (a x) (b x)) s :=
  (tensorProductCLM (W := W) (V := V) p r).isBoundedBilinearMap.contDiff.comp₂_contDiffOn ha hb

run_cmd recordBoundary "FIXED_CONTIGUOUS_MULTILINEAR_PRODUCT_AND_CONTINUOUS_PARAMETER_MAP"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let RealTensor := CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ);
  let Dr := trivialNativeCovariantDerivative (𝓡 4) ℝ;
  let LiftReal := fun (p : ℕ) (a : RealTensor p) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
          F z.val v = a (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i));
  ∀ (p r : ℕ) (a : RealTensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ℝ a →
    CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r),
      CovariantSobolev.SmoothTensor ad c ∧
      (LiftReal p a → ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c) ∧
      (∀ (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q),
        c q (Fin.append v w) = (a q v) • (b q w)) ∧
      ∀ (q : P) (t : Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
          (CovariantSobolev.jetAt ℝ g Dr a 1 q (Fin.cons t v)) • (b q w) +
          (a q v) • (CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Tan Tensor RealTensor Dr LiftReal p r a b ha hb
  let c : Tensor (p+r) := fun q => tensorProduct (a q) (b q)
  have hVal (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      c q (Fin.append v w) = a q v • b q w := by
    change tensorProduct (a q) (b q) (Fin.append v w) = _
    rw [tensorProduct_apply, left_append, right_append]
  have hSmooth : CovariantSobolev.SmoothTensor ad c := by
    intro q β
    let e := extChartAt (𝓡 4) q
    let τ := trivializationAt ad (ASDAdjoint.Fiber E) q
    let U := e.target ∩ e.symm ⁻¹' τ.baseSet
    have hA := (KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ a).mp ha q
      (leftBlock β)
    have hB := hb q (rightBlock β)
    have h := (hA.mono (show U ⊆ e.target from Set.inter_subset_left)).smul hB
    apply h.congr
    intro z hz
    have hτ : e.symm z ∈ τ.baseSet := hz.2
    change (τ ⟨e.symm z, c (e.symm z) (fun i => chartFrame q z (β i))⟩).2 = _
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hτ]
    change τ.continuousLinearMapAt ℝ (e.symm z)
      (tensorProduct (a (e.symm z)) (b (e.symm z))
        (fun i => chartFrame q z (β i))) = _
    rw [tensorProduct_apply, map_smul, Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hτ]
    rfl
  have hOrb (haL : LiftReal p a) (hbL : ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨Fa,hFa,ra⟩ := haL s
    obtain ⟨Fb,hFb,rb,_⟩ := hbL s
    let F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => Model 4) ad :=
      fun x => tensorProduct (Fa x) (Fb x)
    have hF : ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart) :=
      tensorProduct_contDiffOn (W := Model 4) (V := ASDAdjoint.AdjointModel) Fa Fb hFa hFb
    apply original_smooth_native_tensor_lift_is_orbifold E C (p+r) c F hF
    intro z v
    change tensorProduct (Fa z.val) (Fb z.val) v = C.fiberIsometry z
      (tensorProduct (a (ASDAdjoint.coverPoint ν C.chart z)) (b (ASDAdjoint.coverPoint ν C.chart z))
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
    rw [tensorProduct_apply, ra, rb, tensorProduct_apply, map_smul]
    rfl
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_CHART_SMOOTHNESS_AND_FULL_AXIS_PRODUCT_LIFT")
  refine ⟨c,hSmooth,hOrb,hVal,?_⟩
  intro q t v w
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  let X : Field := FiberBundle.extend (Model 4) t
  let Y : Fin p → Field := fun i => FiberBundle.extend (Model 4) (v i)
  let W : Fin r → Field := fun i => FiberBundle.extend (Model 4) (w i)
  let U : Fin (p+r) → Field := Fin.append Y W
  let φ : P → ℝ := fun x => a x (fun i => Y i x)
  let σ : ∀ x : P, ASDAdjoint.Fiber E x := fun x => b x (fun i => W i x)
  let lc := CovariantSobolev.leviCivitaFormula g
  have hYext (i : Fin p) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i)
  choose N hN hNY using hYext
  obtain ⟨O,hON,hO,hqO⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hN)
  have hY : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) O := by
    intro i
    exact (hNY i).mono fun x hx => (mem_iInter.mp (hON hx)) i
  have hφsmooth := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ a ha O hO Y hY
  have hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ q :=
    (mdifferentiableAt_trivial_section_iff (𝓡 4) ℝ φ q).mp
      (((hφsmooth q hqO).contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp))
  have hW (i : Fin r) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,W i x⟩ : TangentBundle (𝓡 4) P)) q :=
    (FiberBundle.contMDiffAt_extend (I := 𝓡 4) (k := ∞) (Model 4) (w i)).mdifferentiableAt (by simp)
  have hσ := KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J b hb q W hW
  have hLeib := Dref.val.isCovariantDerivativeOnUniv.leibniz hσ hφ
  have hDer : Dref.val (fun x => φ x • σ x) q (X q) =
      φ q • Dref.val σ q (X q) + (Dr φ q (X q)) • σ q := by
    have h := congrArg (fun L : Tan q →L[ℝ] ASDAdjoint.Fiber E q => L (X q)) hLeib
    change Dref.val (fun x => φ x • σ x) q (X q) =
      (φ q • Dref.val σ q + (mvfderiv (𝓡 4) φ q).smulRight (σ q)) (X q) at h
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
    exact h
  have hExtend : (fun i => FiberBundle.extend (Model 4) (Fin.append v w i)) = U := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, U, Y]
    · simp only [Fin.append_right, U, W]
  have hEval (V : Fin (p+r) → Field) (x : P) :
      c x (fun i => V i x) =
        a x (fun i => leftBlock V i x) • b x (fun i => rightBlock V i x) := rfl
  have hEvalU : (fun x => c x (fun i => U i x)) = fun x => φ x • σ x := by
    funext x
    rw [hEval, show leftBlock U = Y from left_append Y W, show rightBlock U = W from right_append Y W]
  have hSum :
      (∑ i : Fin (p+r), c q (fun j => (Function.update U i (lc (U i) X)) j q)) =
        (∑ i : Fin p, a q (fun j => (Function.update Y i (lc (Y i) X)) j q)) • σ q +
        φ q • (∑ i : Fin r, b q (fun j => (Function.update W i (lc (W i) X)) j q)) := by
    rw [Fin.sum_univ_add, Finset.sum_smul, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hEval, left_update_left, right_update_left,
        show leftBlock U = Y from left_append Y W, show rightBlock U = W from right_append Y W]
      rw [show U (Fin.castAdd r i) = Y i from Fin.append_left Y W i]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hEval, left_update_right, right_update_right,
        show leftBlock U = Y from left_append Y W, show rightBlock U = W from right_append Y W]
      rw [show U (Fin.natAdd p i) = W i from Fin.append_right Y W i]
  have hCjet : CovariantSobolev.jetAt ad g Dref.val c 1 q (Fin.cons t (Fin.append v w)) =
      Dref.val (fun x => c x (fun i => U i x)) q (X q) -
        ∑ i : Fin (p+r), c q (fun j => (Function.update U i (lc (U i) X)) j q) := by
    let step (V : Fin (p+r) → Field) :=
      Dref.val (fun x => c x (fun i => V i x)) q (X q) -
        ∑ i : Fin (p+r), c q (fun j => (Function.update V i (lc (V i) X)) j q)
    change _ = step U
    rw [← hExtend]
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.covariantStep, Fin.cons_zero, Fin.cons_succ, step, X, lc]
    rfl
  have hAjet : CovariantSobolev.jetAt ℝ g Dr a 1 q (Fin.cons t v) =
      Dr φ q (X q) - ∑ i : Fin p, a q (fun j => (Function.update Y i (lc (Y i) X)) j q) := by
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.covariantStep, Fin.cons_zero, Fin.cons_succ, φ, Y, X, lc]
    rfl
  have hBjet : CovariantSobolev.jetAt ad g Dref.val b 1 q (Fin.cons t w) =
      Dref.val σ q (X q) - ∑ i : Fin r, b q (fun j => (Function.update W i (lc (W i) X)) j q) := by
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.covariantStep, Fin.cons_zero, Fin.cons_succ, σ, W, X, lc]
    rfl
  have hEqY : φ q = a q v := by
    simp only [φ, Y, FiberBundle.extend_apply_self]
  have hEqW : σ q = b q w := by
    simp only [σ, W, FiberBundle.extend_apply_self]
  rw [hCjet,hAjet,hBjet,← hEqY,← hEqW,hEvalU,hDer,hSum,sub_smul,smul_sub]
  abel

run_cmd recordBoundary "LITERAL_NATIVE_FIRST_LEIBNIZ_AND_BOTH_LEVI_CIVITA_BLOCKS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule
