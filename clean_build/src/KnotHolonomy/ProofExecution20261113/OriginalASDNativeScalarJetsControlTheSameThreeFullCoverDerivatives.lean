import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarJetsControlTheSameThreeFullCoverDerivatives

universe u

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorFiniteDimensional

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1178:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def oneCut (_ : Model 4) : ℝ := 1

private theorem oneCut_smooth (U : Set (Model 4)) : ContDiffOn ℝ ∞ oneCut U :=
  contDiffOn_const

private theorem oneCut_value (θ : Model 4 → OriginalCoverTensorSpace 0) :
    (fun x => oneCut x • θ x) = θ := by
  funext x
  exact one_smul ℝ (θ x)

private theorem sum_first_le_three (N : ℕ → ℝ) (hN : ∀ j, 0 ≤ N j) :
    (∑ j : Fin 1, N j.val) ≤ ∑ j : Fin 3, N j.val := by
  rw [Fin.sum_univ_one, Fin.sum_univ_three]
  change N 0 ≤ N 0 + N 1 + N 2
  linarith [hN 1, hN 2]

private theorem sum_first_two_le_three (N : ℕ → ℝ) (hN : ∀ j, 0 ≤ N j) :
    (∑ j : Fin 2, N j.val) ≤ ∑ j : Fin 3, N j.val := by
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  change N 0 + N 1 ≤ N 0 + N 1 + N 2
  exact le_add_of_nonneg_right (hN 2)

private theorem iterate_zero (θ : Model 4 → OriginalCoverTensorSpace 0) (x : Model 4) :
    originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) (fun _ => 0)
      (fun y => oneCut y • θ y) 0 x = θ x := by
  rw [oneCut_value]
  rfl

private theorem iterate_one (θ : Model 4 → OriginalCoverTensorSpace 0) (x d : Model 4) :
    originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) (fun _ => d)
      (fun y => oneCut y • θ y) 1 x = fderiv ℝ θ x d := by
  rw [oneCut_value]
  rfl

private theorem iterate_two (θ : Model 4 → OriginalCoverTensorSpace 0) (x d e : Model 4) :
    originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) (fun n => if n = 0 then e else d)
      (fun y => oneCut y • θ y) 2 x = fderiv ℝ (fun y => fderiv ℝ θ y e) x d := by
  rw [oneCut_value]
  rfl

run_cmd recordBoundary "EXACT_ORIGINAL_ORDERED_DIRECTIONAL_ITERATES"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem actual_native_three_scalar_jets_bound_the_same_full_cover_derivatives :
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    ∃ A : ℝ, 0 < A ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0)
        (θ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ASDAdjoint.AdjointModel),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
          θ z.val v = C.fiberIsometry z
            (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ Q →
          ‖θ z.val‖ + (∑ i : Fin 4, ‖fderiv ℝ θ z.val (dir i)‖) +
            (∑ i : Fin 4, ∑ k : Fin 4,
              ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z.val (dir i)‖) ≤
            A * ∑ j : Fin 3, ‖CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j.val
              (ASDAdjoint.coverPoint ν C.chart z)‖ := by
  classical
  intro K disk ν omega S
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  intro hS s Q hQ hQU
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  obtain ⟨A0, hA0, hzero⟩ := same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
    S hS s 0 (fun _ => 0) oneCut (oneCut_smooth U) 0 Q hQ hQU
  have hex1 (i : Fin 4) := same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
    S hS s 0 (fun _ => EuclideanSpace.single i (1 : ℝ)) oneCut (oneCut_smooth U) 1 Q hQ hQU
  have hex2 (i k : Fin 4) := same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
    S hS s 0 (fun n => if n = 0 then EuclideanSpace.single k (1 : ℝ) else EuclideanSpace.single i 1)
      oneCut (oneCut_smooth U) 2 Q hQ hQU
  choose A1 hA1 hone using hex1
  choose A2 hA2 htwo using hex2
  let A := A0 + (∑ i : Fin 4, A1 i) + ∑ i : Fin 4, ∑ k : Fin 4, A2 i k
  have hsum1 : 0 ≤ ∑ i : Fin 4, A1 i := Finset.sum_nonneg fun i _ => (hA1 i).le
  have hsum2 : 0 ≤ ∑ i : Fin 4, ∑ k : Fin 4, A2 i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => (hA2 i k).le
  have hA : 0 < A := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hA0 hsum1) hsum2
  run_tac liftM (recordBoundary "SAME_COMPACT_AND_UNIFORM_NATIVE_DIRECTION_BOUNDS")
  refine ⟨A, hA, ?_⟩
  intro T θ hT hθ hread z hz
  let q := ASDAdjoint.coverPoint ν C.chart z
  let N (j : ℕ) : ℝ := ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q‖
  have hN (j : ℕ) : 0 ≤ N j := norm_nonneg _
  have heq (j : ℕ) : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hT j q) := by
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    ext a
    simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j q)
      (fun i => CovariantSobolev.metricFrame S.metricData.metric q (a.1 i))
    rw [← he]
  let nativeCFC (j : ℕ) : ℝ :=
    ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j q)‖
  have hCFCsum (n : ℕ) : (∑ j : Fin n, nativeCFC j.val) = ∑ j : Fin n, N j.val :=
    Finset.sum_congr rfl fun j _ => congrArg norm (heq j.val).symm
  let R := ∑ j : Fin 3, N j.val
  have hd0 : ‖θ z.val‖ ≤ A0 * R := by
    have h := hzero T hT θ hθ hread z hz
    have hsmall : ‖θ z.val‖ ≤ A0 * ∑ j : Fin 1, nativeCFC j.val := by
      simpa only [iterate_zero] using h
    rw [hCFCsum 1] at hsmall
    exact hsmall.trans (mul_le_mul_of_nonneg_left (sum_first_le_three N hN) hA0.le)
  have hd1 (i : Fin 4) : ‖fderiv ℝ θ z.val (EuclideanSpace.single i (1 : ℝ))‖ ≤ A1 i * R := by
    have h := hone i T hT θ hθ hread z hz
    have hsmall : ‖fderiv ℝ θ z.val (EuclideanSpace.single i (1 : ℝ))‖ ≤
        A1 i * ∑ j : Fin 2, nativeCFC j.val := by
      simpa only [iterate_one] using h
    rw [hCFCsum 2] at hsmall
    exact hsmall.trans (mul_le_mul_of_nonneg_left (sum_first_two_le_three N hN) (hA1 i).le)
  have hd2 (i k : Fin 4) :
      ‖fderiv ℝ (fun x => fderiv ℝ θ x (EuclideanSpace.single k (1 : ℝ))) z.val
        (EuclideanSpace.single i (1 : ℝ))‖ ≤ A2 i k * R := by
    have h := htwo i k T hT θ hθ hread z hz
    have hsmall : ‖fderiv ℝ (fun x => fderiv ℝ θ x (EuclideanSpace.single k (1 : ℝ))) z.val
        (EuclideanSpace.single i (1 : ℝ))‖ ≤ A2 i k * ∑ j : Fin 3, nativeCFC j.val := by
      simpa only [iterate_two] using h
    rw [hCFCsum 3] at hsmall
    exact hsmall
  calc
    _ ≤ A0 * R + (∑ i : Fin 4, A1 i * R) + ∑ i : Fin 4, ∑ k : Fin 4, A2 i k * R :=
      add_le_add (add_le_add hd0 (Finset.sum_le_sum fun i _ => hd1 i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hd2 i k)
    _ = A * R := by simp only [A, add_mul, Finset.sum_mul]

run_cmd recordBoundary "SAME_NATIVE_WEIGHT_ONE_THREE_FULL_COVER_DERIVATIVES"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarJetsControlTheSameThreeFullCoverDerivatives
