import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartBoundsItsActualForwardCovariantJets

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1235:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8bb6c99e8453_B1235_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  ∀ a : P,
    let V := Model 4;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let bF := stdOrthonormalBasis ℝ ad;
    let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k;
    let D := fun k : ℕ => W k × (Fin 4 → W k);
    let Jets := W 0 × ((Fin 4 → W 0) × (Fin 4 → Fin 4 → W 0));
    let principal := fun k i z =>
      AdjointTensorLocalOperator.principalMatrix G g a ASDDomains.coefficientDimension k i z;
    let lower := fun k z => AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref a bF k z;
    let Eval := fun (k : ℕ) (z : V) (x : D k) =>
      ((∑ i : Fin 4, WithLp.toLp 2 ((principal k i z).mulVec (WithLp.ofLp (x.2 i)))) +
        WithLp.toLp 2 ((lower k z).mulVec (WithLp.ofLp x.1)) : W (k+1));
    IsOpen U ∧
    ∃ (L0 : V → D 0 →L[ℝ] W 1) (L1 : V → D 1 →L[ℝ] W 2)
      (H : V → Jets →L[ℝ] W 2),
      ContDiffOn ℝ ∞ L0 U ∧ ContDiffOn ℝ ∞ L1 U ∧ ContDiffOn ℝ ∞ H U ∧
      (∀ z ∈ U, (∀ x : D 0, L0 z x = Eval 0 z x) ∧
        (∀ x : D 1, L1 z x = Eval 1 z x)) ∧
      (∀ z ∈ U, ∀ x : Jets,
        H z x = L1 z
          (L0 z (x.1,x.2.1),
           fun j => (fderiv ℝ L0 z (b j)) (x.1,x.2.1) +
             L0 z (x.2.1 j,x.2.2 j))) ∧
      (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U →
        let df := fun i z => fderiv ℝ f z (b i);
        let ddf := fun i j z => fderiv ℝ (df j) z (b i);
        ContDiffOn ℝ ∞ (op 0 f) U ∧
        ∀ z ∈ U, L0 z (f z,fun i => df i z) = op 0 f z ∧
          H z (f z,(fun i => df i z,fun i j => ddf i j z)) =
            op 1 (op 0 f) z) ∧
      ∀ Q : Set V, IsCompact Q → Q ⊆ U →
        ∃ M > (0 : ℝ), ∀ z ∈ Q, ‖L0 z‖ ≤ M ∧ ‖L1 z‖ ≤ M ∧ ‖H z‖ ≤ M


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev FirstJet (A : Type*) := A × (Fin 4 → A)
private abbrev SecondJet (A : Type*) := A × ((Fin 4 → A) × (Fin 4 → Fin 4 → A))

private def matrixOperator {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] :
    Matrix κ ι ℝ →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := κ) (n := ι)).trans
      LinearMap.toContinuousLinearMap).toLinearMap

private theorem matrixOperator_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixOperator M x = WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) := rfl

private def matrixJetOperator {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (P : Fin 4 → Matrix κ ι ℝ) (Z : Matrix κ ι ℝ) :
    FirstJet (EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ κ :=
  (∑ i : Fin 4,
    (matrixOperator (P i)).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (Fin 4 → EuclideanSpace ℝ ι)))) +
  (matrixOperator Z).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (Fin 4 → EuclideanSpace ℝ ι))

private theorem matrixJetOperator_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (P : Fin 4 → Matrix κ ι ℝ) (Z : Matrix κ ι ℝ)
    (x : FirstJet (EuclideanSpace ℝ ι)) :
    matrixJetOperator P Z x =
      (∑ i : Fin 4, WithLp.toLp 2 ((P i).mulVec (WithLp.ofLp (x.2 i)))) +
        WithLp.toLp 2 (Z.mulVec (WithLp.ofLp x.1)) := by
  simp only [matrixJetOperator, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    matrixOperator_apply]

private theorem matrixJetOperator_smooth {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (U : Set X)
    (P : Fin 4 → X → Matrix κ ι ℝ) (Z : X → Matrix κ ι ℝ)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U) (hZ : ContDiffOn ℝ ∞ Z U) :
    ContDiffOn ℝ ∞ (fun z => matrixJetOperator (fun i => P i z) (Z z)) U := by
  unfold matrixJetOperator
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro i _hi
    exact ((matrixOperator (ι := ι) (κ := κ)).contDiff.comp_contDiffOn (hP i)).clm_comp contDiffOn_const
  · exact ((matrixOperator (ι := ι) (κ := κ)).contDiff.comp_contDiffOn hZ).clm_comp contDiffOn_const

run_cmd recordBoundary "FINITE_MATRIX_ACTION_AND_ORDINARY_FIRST_JET_CLM"

section PackSecondJet
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def jetFirst : SecondJet A →L[ℝ] FirstJet A :=
  (ContinuousLinearMap.fst ℝ A ((Fin 4 → A) × (Fin 4 → Fin 4 → A))).prod
    ((ContinuousLinearMap.fst ℝ (Fin 4 → A) (Fin 4 → Fin 4 → A)).comp
      (ContinuousLinearMap.snd ℝ A ((Fin 4 → A) × (Fin 4 → Fin 4 → A))))

private def jetRow (i : Fin 4) : SecondJet A →L[ℝ] FirstJet A :=
  ((ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin 4 → A) (Fin 4 → Fin 4 → A)).comp
      (ContinuousLinearMap.snd ℝ A ((Fin 4 → A) × (Fin 4 → Fin 4 → A))))).prod
    ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (Fin 4 → A) (Fin 4 → Fin 4 → A)).comp
        (ContinuousLinearMap.snd ℝ A ((Fin 4 → A) × (Fin 4 → Fin 4 → A)))))

private def secondJetAssembly (L : FirstJet A →L[ℝ] B)
    (dL : Fin 4 → FirstJet A →L[ℝ] B) :
    SecondJet A →L[ℝ] FirstJet B :=
  (ContinuousLinearMap.inl ℝ B (Fin 4 → B)).comp (L.comp jetFirst) +
  ∑ j : Fin 4, (ContinuousLinearMap.inr ℝ B (Fin 4 → B)).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => B) j).comp
      ((dL j).comp jetFirst + L.comp (jetRow j)))

private theorem secondJetAssembly_apply (L : FirstJet A →L[ℝ] B)
    (dL : Fin 4 → FirstJet A →L[ℝ] B) (x : SecondJet A) :
    secondJetAssembly L dL x =
      (L (x.1, x.2.1), fun j => dL j (x.1, x.2.1) + L (x.2.1 j, x.2.2 j)) := by
  apply Prod.ext
  · simp [secondJetAssembly, jetFirst, Prod.fst_sum]
  · funext i
    simp [secondJetAssembly, jetFirst, jetRow, Prod.snd_sum, Pi.single_apply, Finset.sum_add_distrib]

private theorem secondJetAssembly_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (L : X → FirstJet A →L[ℝ] B)
    (dL : Fin 4 → X → FirstJet A →L[ℝ] B)
    (hL : ContDiffOn ℝ ∞ L U) (hD : ∀ i, ContDiffOn ℝ ∞ (dL i) U) :
    ContDiffOn ℝ ∞ (fun z => secondJetAssembly (L z) (fun i => dL i z)) U := by
  unfold secondJetAssembly
  apply ContDiffOn.add
  · exact contDiffOn_const.clm_comp (hL.clm_comp contDiffOn_const)
  · apply ContDiffOn.sum
    intro i _hi
    exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
      (((hD i).clm_comp contDiffOn_const).add (hL.clm_comp contDiffOn_const)))

end PackSecondJet

run_cmd recordBoundary "ACTUAL_SECOND_JET_CLM_ASSEMBLY_AND_SMOOTH_DEPENDENCE"

private theorem local_evaluated_first_jet
    {V A B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U : Set V) (hU : IsOpen U) (b : Fin 4 → V)
    (L : V → FirstJet A →L[ℝ] B) (hL : ContDiffOn ℝ ∞ L U)
    (f : V → A) (hf : ContDiffOn ℝ ∞ f U) :
    let df := fun i z => fderiv ℝ f z (b i)
    let J := fun z => (f z, fun i => df i z)
    let out := fun z => L z (J z)
    ContDiffOn ℝ ∞ out U ∧ ∀ z ∈ U, ∀ i : Fin 4,
      fderiv ℝ out z (b i) =
        (fderiv ℝ L z (b i)) (J z) +
          L z (df i z, fun j => fderiv ℝ (df j) z (b i)) := by
  intro df J out
  have hDf (i : Fin 4) : ContDiffOn ℝ ∞ (df i) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hPi : ContDiffOn ℝ ∞ (fun z i => df i z) U := contDiffOn_pi.mpr hDf
  have hJ : ContDiffOn ℝ ∞ J U := hf.prodMk hPi
  refine ⟨hL.clm_apply hJ, ?_⟩
  intro z hz i
  have hF0 : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hRows : HasFDerivAt (fun z j => df j z)
      (ContinuousLinearMap.pi fun j => fderiv ℝ (df j) z) z := by
    apply hasFDerivAt_pi.mpr
    intro j
    exact (((hDf j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hDerivL : HasFDerivAt L (fderiv ℝ L z) z :=
    ((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt out
      ((L z).comp ((fderiv ℝ f z).prod (ContinuousLinearMap.pi fun j => fderiv ℝ (df j) z)) +
        (fderiv ℝ L z).flip (J z)) z := hDerivL.clm_apply (hF0.prodMk hRows)
  rw [he.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_pi', ContinuousLinearMap.flip_apply, df, add_comm]

private theorem compact_common_bound {X A B C : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] [SeminormedAddCommGroup C]
    (U Q : Set X) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (f : X → A) (g : X → B) (h : X → C)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hh : ContinuousOn h U) :
    ∃ M > (0 : ℝ), ∀ z ∈ Q, ‖f z‖ ≤ M ∧ ‖g z‖ ≤ M ∧ ‖h z‖ ≤ M := by
  obtain ⟨A₀, hA₀⟩ := (hQ.image_of_continuousOn (hf.norm.mono hQU)).bddAbove
  obtain ⟨A₁, hA₁⟩ := (hQ.image_of_continuousOn (hg.norm.mono hQU)).bddAbove
  obtain ⟨A₂, hA₂⟩ := (hQ.image_of_continuousOn (hh.norm.mono hQU)).bddAbove
  let M := max 1 (max A₀ (max A₁ A₂))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have h₀ : A₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : A₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : A₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨M, hM, fun z hz => ⟨(hA₀ ⟨z, hz, rfl⟩).trans h₀,
    (hA₁ ⟨z, hz, rfl⟩).trans h₁, (hA₂ ⟨z, hz, rfl⟩).trans h₂⟩⟩

run_cmd recordBoundary "ACTUAL_CLM_EVALUATION_DERIVATIVE_AND_COMPACT_BOUNDS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_actual_regular_chart_has_its_forward_covariant_jet_maps : literalOriginalJudgment.{u} := by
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
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro _hGeom a V U I W bF b op D Jets principal lower Eval
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hPrincipal (k : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (principal k i) U := by
    apply contDiffOn_pi.mpr
    intro row
    apply contDiffOn_pi.mpr
    intro col
    exact AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a
      ASDDomains.coefficientDimension k i row col
  have hLower (k : ℕ) : ContDiffOn ℝ ∞ (lower k) U := by
    apply contDiffOn_pi.mpr
    intro row
    apply contDiffOn_pi.mpr
    intro col
    exact AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g Aref Dref a bF k row col
  run_tac liftM (recordBoundary "SAME_REGULAR_CHART_AND_NATIVE_MATRIX_COEFFICIENTS")
  let L (k : ℕ) (z : V) : D k →L[ℝ] W (k + 1) :=
    matrixJetOperator (fun i => principal k i z) (lower k z)
  have hL (k : ℕ) : ContDiffOn ℝ ∞ (L k) U :=
    matrixJetOperator_smooth U (principal k) (lower k) (hPrincipal k) (hLower k)
  have hLVal (k : ℕ) (z : V) (x : D k) : L k z x = Eval k z x :=
    matrixJetOperator_apply (fun i => principal k i z) (lower k z) x
  let derivativeL (i : Fin 4) (z : V) : D 0 →L[ℝ] W 1 := fderiv ℝ (L 0) z (b i)
  have hDerL (i : Fin 4) : ContDiffOn ℝ ∞ (derivativeL i) U :=
    ((hL 0).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let H (z : V) : Jets →L[ℝ] W 2 :=
    (L 1 z).comp (secondJetAssembly (L 0 z) (fun i => derivativeL i z))
  have hH : ContDiffOn ℝ ∞ H U :=
    (hL 1).clm_comp (secondJetAssembly_smooth U (L 0) derivativeL (hL 0) hDerL)
  have hHVal (z : V) (x : Jets) :
      H z x = L 1 z
        (L 0 z (x.1,x.2.1),
         fun j => (fderiv ℝ (L 0) z (b j)) (x.1,x.2.1) + L 0 z (x.2.1 j,x.2.2 j)) := by
    change L 1 z (secondJetAssembly (L 0 z) (fun i => derivativeL i z) x) = _
    rw [secondJetAssembly_apply]
  run_tac liftM (recordBoundary "EXACT_FORWARD_CLM_VALUES_AND_SMOOTH_SECOND_JET")
  have hOp (k : ℕ) (f : V → W k) (z : V) :
      L k z (f z, fun i => fderiv ℝ f z (b i)) = op k f z := by
    rw [hLVal]
    have hExact := congrFun (congrFun
      (AdjointTensorLocalOperator.tensorOperator_full_value E J g Aref Dref a bF k) f) z
    simpa only [EuclideanSpace.basisFun_apply] using hExact.symm
  refine ⟨hU, L 0, L 1, H, hL 0, hL 1, hH,
    fun z _ => ⟨hLVal 0 z, hLVal 1 z⟩, fun z _ => hHVal z, ?_, ?_⟩
  · intro f hf df ddf
    let lf := fun z : V => L 0 z (f z, fun i => df i z)
    have hEq : EqOn lf (op 0 f) U := fun z _ => hOp 0 f z
    obtain ⟨hSmooth, hDerivative⟩ := local_evaluated_first_jet U hU b (L 0) (hL 0) f hf
    refine ⟨hSmooth.congr hEq.symm, ?_⟩
    intro z hz
    have hMem : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hz
    have hGerm : lf =ᶠ[𝓝 z] op 0 f := hMem.mono (fun _ hy => hEq hy)
    have hRead (i : Fin 4) : fderiv ℝ (op 0 f) z (b i) =
        (fderiv ℝ (L 0) z (b i)) (f z, fun j => df j z) +
          L 0 z (df i z, fun j => ddf i j z) :=
      (congrArg (fun p : V →L[ℝ] W 1 => p (b i)) hGerm.fderiv_eq.symm).trans
        (hDerivative z hz i)
    refine ⟨hEq hz, ?_⟩
    calc
      H z (f z,(fun i => df i z,fun i j => ddf i j z)) =
          L 1 z (L 0 z (f z,fun i => df i z), fun i =>
            (fderiv ℝ (L 0) z (b i)) (f z,fun j => df j z) +
               L 0 z (df i z,fun j => ddf i j z)) := hHVal _ _
      _ = L 1 z (op 0 f z, fun i => fderiv ℝ (op 0 f) z (b i)) :=
        congrArg (L 1 z) (Prod.ext (hEq hz) (funext fun i => (hRead i).symm))
      _ = op 1 (op 0 f) z := hOp 1 (op 0 f) z
  · intro Q hQ hQU
    exact compact_common_bound U Q hQ hQU (L 0) (L 1) H
      (hL 0).continuousOn (hL 1).continuousOn hH.continuousOn

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_actual_regular_chart_has_its_forward_covariant_jet_maps

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartBoundsItsActualForwardCovariantJets
