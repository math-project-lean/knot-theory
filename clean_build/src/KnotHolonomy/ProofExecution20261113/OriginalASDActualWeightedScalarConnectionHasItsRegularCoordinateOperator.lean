import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1411:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ad67be2493f8_B1411_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

elab "bodyChart1411% " name:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod.str name.getString))

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_scalar_connection_has_its_conjugate_regular_coordinate_normal_form :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (ψ : P → ℝ),
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
  (∀ p : P, 0 < ψ p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let locWeight := ψ ∘ c.symm;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g A.val.val DA a bF k;
    let tr := fun (v : W 2) => (WithLp.toLp 2 (fun j : I 0 =>
      -(∑ l : Fin 4, v (![l,l], j.2))) : W 0);
    let N := fun (f : V → W 0) (z : V) =>
      (locWeight z)⁻¹ • tr (op 1 (op 0 (fun x => locWeight x • f x)) z);
    let C := fun (i j : Fin 4) (x : V) => (ChartSmoothMetricFrame.frameCoeff g a x i).ofLp j;
    let K := fun x : V => ((fun i j : Fin 4 =>
      ∑ l : Fin 4, C l i x * C l j x) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen U ∧ c a ∈ U ∧ ContDiffOn ℝ ∞ locWeight U ∧ (∀ x ∈ U, 0 < locWeight x) ∧
    ContDiffOn ℝ ∞ (fun x => (K x : Matrix (Fin 4) (Fin 4) ℝ)) U ∧
    (∀ z ∈ U, Matrix.PosDef (K z : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (∀ T : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad T →
      ∀ z ∈ U,
        N (read0 T) z =
          (locWeight z)⁻¹ • read0 (scalarNativeDeltaCore E J g A.val.val DA
            (fun q => ψ q • T q)) z) ∧
    ∃ (lower : Fin 4 → V → W 0 →L[ℝ] W 0) (zero : V → W 0 →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        N f z = -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro _hGeom A DA ψ hw hwPos a V I Wd c U locWeight d bF read0 op tr N C Kmat
  run_tac liftM (recordBoundary "ACTUAL_ORDINARY_CHART_AND_NATIVE_INPUTS_TYPED")
  let r := ASDDomains.coefficientDimension
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have ha : a ∈ c.source := mem_extChartAt_source a
  have hCenter : c a ∈ U := by
    refine ⟨c.map_source ha, ?_⟩
    change c.symm (c a) ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a).baseSet
    rw [c.left_inv ha]
    exact FiberBundle.mem_baseSet_trivializationAt ad (ASDAdjoint.Fiber E) a
  have hWeight : ContDiffOn ℝ ∞ locWeight U :=
    (hw.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := 𝓡 4) a).mono (fun _ hx => hx.1))).contDiffOn
  have hPos : ∀ z ∈ U, 0 < locWeight z := fun z _ => hwPos (c.symm z)
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞ (C i j) U :=
    (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a i j).mono (fun _ hx => hx.1)
  have hKs : ContDiffOn ℝ ∞ Kmat U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    change ContDiffOn ℝ ∞ (fun z => ∑ l : Fin 4, C l i z * C l j z) U
    exact ContDiffOn.sum (fun l _ => (hC l i).mul (hC l j))
  have hKP (z : V) (hz : z ∈ U) : Matrix.PosDef (Kmat z) := by
    let F : Mat4 := fun i j => C i j z
    apply (bodyChart1411% "orthogonal_rows_gram_positive") F (CovariantSobolev.chartMetric g a z)
    intro i j
    exact VaryingMetricGramSchmidt.normalizedFrame_pair c.target
      (CovariantSobolev.chartMetric g a) (ChartSmoothMetricFrame.actual_sym g a)
      (ChartSmoothMetricFrame.actual_pos g a) z hz.1 i j
  run_tac liftM (recordBoundary "SAME_OPEN_CHART_WEIGHT_AND_POSITIVE_GRAM")
  refine ⟨hU, hCenter, hWeight, hPos, hKs, hKP, ?_, ?_⟩
  · intro T hT z hz
    change (locWeight z)⁻¹ • (bodyChart1411% "negTrace") r (op 1 (op 0 (fun x => locWeight x • read0 T x)) z) = _
    exact congrArg (fun v : Wd 0 => (locWeight z)⁻¹ • v)
      ((bodyChart1411% "actual_core_trace_read") E J g A.val.val DA a bF ψ hw T hT z hz)
  run_tac liftM (recordBoundary "SAME_ACTUAL_WEIGHTED_CONNECTION_AND_NATIVE_TRACE")
  let X := Wd 0
  let Y := Wd 1
  let Z := Wd 2
  let Pcoef (p : ℕ) (i : Fin 4) (z : V) : Wd p →L[ℝ] Wd (p + 1) :=
    (bodyChart1411% "matrixLift") (AdjointTensorLocalOperator.principalMatrix G g a r p i z)
  let Bcoef (p : ℕ) (z : V) : Wd p →L[ℝ] Wd (p + 1) :=
    (bodyChart1411% "matrixLift") (AdjointTensorLocalOperator.zeroOrderMatrix E J g A.val.val DA a bF p z)
  have hPcoef (p : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (Pcoef p i) U :=
    (bodyChart1411% "matrixLift_smooth") (fun γ δ => AdjointTensorLocalOperator.principalMatrix_contDiffOn
      E J g a r p i γ δ)
  have hBcoef (p : ℕ) : ContDiffOn ℝ ∞ (Bcoef p) U :=
    (bodyChart1411% "matrixLift_smooth") (fun γ δ => AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn
      E J g A.val.val DA a bF p γ δ)
  have hOp (p : ℕ) : op p = (bodyChart1411% "firstOrder") (Pcoef p) (Bcoef p) := by
    funext f z
    change AdjointTensorLocalOperator.tensorOperator E J g A.val.val DA a bF p f z = _
    rw [AdjointTensorLocalOperator.tensorOperator_full_value]
    simp only [Pcoef, Bcoef, EuclideanSpace.basisFun_apply]
    rfl
  have hPrincipal (i j : Fin 4) (z : V) (v : X) :
      (bodyChart1411% "negTrace") r (Pcoef 1 i z (Pcoef 0 j z v)) = -(Kmat z i j • v) := by
    change (bodyChart1411% "negTrace") r
      ((bodyChart1411% "matrixLift") (AdjointTensorLocalOperator.principalMatrix G g a r 1 i z)
        ((bodyChart1411% "matrixLift") (AdjointTensorLocalOperator.principalMatrix G g a r 0 j z) v)) = _
    rw [AdjointTensorLocalOperator.principalMatrix_full_value]
    have h := (bodyChart1411% "leading_trace") r (fun l => C l i z) (fun l => C l j z) v
    exact h.trans (neg_smul _ _)
  run_tac liftM (recordBoundary "ACTUAL_CHART_COEFFICIENTS_AND_HIGHEST_TRACE_TYPED")
  have hExp := (bodyChart1411% "weighted_second_expansion") (X := X) (Y := Y) (Z := Z) hU hWeight hPos
    (Pcoef 0) (Bcoef 0) (Pcoef 1) (Bcoef 1)
    (hPcoef 0) (hBcoef 0) (hPcoef 1) (hBcoef 1) ((bodyChart1411% "negTrace") r) Kmat hPrincipal
  obtain ⟨lower, zero, hLower, hZero, hEval⟩ := hExp
  refine ⟨lower, zero, hLower, hZero, ?_⟩
  intro f hf z hz
  change (locWeight z)⁻¹ • (bodyChart1411% "negTrace") r (op 1 (op 0 (fun x => locWeight x • f x)) z) = _
  rw [hOp 1, hOp 0]
  exact hEval f hf z hz

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator
