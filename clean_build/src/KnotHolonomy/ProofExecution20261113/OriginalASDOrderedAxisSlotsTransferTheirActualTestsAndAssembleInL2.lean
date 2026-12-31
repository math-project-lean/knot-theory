import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2

open private Test weightedDir weightedDir_test pair_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart

private abbrev Coord := EuclideanSpace ℝ (Fin 4)

private theorem linear_pullback_test
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : F →L[ℝ] E) {Ω : Set Coord} {v : Coord → F} (hv : Test Ω v) :
    Test Ω (fun z => M (v z)) := by
  have hSupport : tsupport (fun z => M (v z)) ⊆ tsupport v := by
    apply closure_mono
    intro z hz
    change v z ≠ 0
    intro h
    exact hz (by change M (v z) = 0; rw [h, map_zero])
  exact ⟨M.contDiff.comp hv.1,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport, hSupport.trans hv.2.2⟩

private theorem weightedDir_linear_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : F →L[ℝ] E) (ρ : Coord → ℝ) (i : Fin 4)
    {v : Coord → F} (hv : ContDiff ℝ ∞ v) :
    weightedDir ρ i (fun z => M (v z)) = fun z => M (weightedDir ρ i v z) := by
  funext z
  have hDeriv : fderiv ℝ (fun x => M (v x)) z = M.comp (fderiv ℝ v z) :=
    (M.hasFDerivAt.comp z (hv.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold weightedDir
  rw [hDeriv, ContinuousLinearMap.comp_apply, map_add, map_smul]

private theorem integral_inner_sum_rows
    {Row E F : Type*} [Fintype Row]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : Measure Coord} (A : Row → E →L[ℝ] F) (Y : Row → Coord → E)
    (v : Coord → F) (hY : ∀ a, MemLp (Y a) 2 μ)
    (hTest : ∀ a, MemLp (fun z => (A a).adjoint (v z)) 2 μ) :
    (∫ z, inner ℝ (∑ a, A a (Y a z)) (v z) ∂μ) =
      ∑ a, ∫ z, inner ℝ (Y a z) ((A a).adjoint (v z)) ∂μ := by
  calc
    _ = ∫ z, ∑ a, inner ℝ (Y a z) ((A a).adjoint (v z)) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change inner ℝ (∑ a, A a (Y a z)) (v z) =
        ∑ a, inner ℝ (Y a z) ((A a).adjoint (v z))
      rw [sum_inner]
      exact Finset.sum_congr rfl fun a _ => ((A a).adjoint_inner_right _ _).symm
    _ = _ := integral_finsetSum _ (fun a _ => pair_integrable (hY a) (hTest a))

/-- The adjoints of the same finite rows transfer each compact weighted test. -/
theorem the_original_ordered_weak_tests_pack_with_the_same_finite_rows :
∀ (p d : ℕ),
  let Coord := EuclideanSpace ℝ (Fin 4);
  let Adj := ASDAdjoint.AdjointModel;
  let Slot := EuclideanSpace ℝ (Fin d);
  let Row := Fin p → Fin 4;
  ∀ (μ : Measure Coord) [IsFiniteMeasure μ] (ρ : Coord → ℝ),
    ContDiff ℝ ∞ ρ → (∀ z, 0 < ρ z) →
    ∀ (Ω : Set Coord) (i : Fin 4),
    let dir : Coord := EuclideanSpace.single i 1;
    ∀ (A : Row → Adj →L[ℝ] Slot) (U V L : Row → Coord → Adj),
      (∀ a, MemLp (U a) 2 μ) → (∀ a, MemLp (V a) 2 μ) → (∀ a, MemLp (L a) 2 μ) →
      (∀ (a : Row) (v : Coord → Adj),
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
        (∫ z, inner ℝ (U a z) (v z) ∂μ) =
          -(∫ z, inner ℝ (V a z)
            (fderiv ℝ v z dir + (fderiv ℝ ρ z dir / ρ z) • v z) ∂μ) +
          (∫ z, inner ℝ (L a z) (v z) ∂μ)) →
      ∀ (v : Coord → Slot), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
        (∫ z, inner ℝ (∑ a, A a (U a z)) (v z) ∂μ) =
          -(∫ z, inner ℝ (∑ a, A a (V a z))
            (fderiv ℝ v z dir + (fderiv ℝ ρ z dir / ρ z) • v z) ∂μ) +
          (∫ z, inner ℝ (∑ a, A a (L a z)) (v z) ∂μ)
:= by
  intro p d Coord' Adj Slot Row μ instFinite ρ hρ hPos Ω i dir A U V L hU hV hL hRow
    v hv hCompact hSupport
  have hTest : Test Ω v := ⟨hv, hCompact, hSupport⟩
  have hWeighted : Test Ω (weightedDir ρ i v) := weightedDir_test hρ hPos i hTest
  have hPulled (a : Row) : Test Ω (fun z => (A a).adjoint (v z)) :=
    linear_pullback_test (A a).adjoint hTest
  have hPulledWeighted (a : Row) : Test Ω (fun z => (A a).adjoint (weightedDir ρ i v z)) :=
    linear_pullback_test (A a).adjoint hWeighted
  have hTestLp (a : Row) : MemLp (fun z => (A a).adjoint (v z)) 2 μ :=
    (hPulled a).1.continuous.memLp_of_hasCompactSupport (hPulled a).2.1
  have hWeightedLp (a : Row) : MemLp (fun z => (A a).adjoint (weightedDir ρ i v z)) 2 μ :=
    (hPulledWeighted a).1.continuous.memLp_of_hasCompactSupport (hPulledWeighted a).2.1
  change (∫ z, inner ℝ (∑ a, A a (U a z)) (v z) ∂μ) =
    -(∫ z, inner ℝ (∑ a, A a (V a z)) (weightedDir ρ i v z) ∂μ) +
    (∫ z, inner ℝ (∑ a, A a (L a z)) (v z) ∂μ)
  rw [integral_inner_sum_rows A U v hU hTestLp,
    integral_inner_sum_rows A V (weightedDir ρ i v) hV hWeightedLp,
    integral_inner_sum_rows A L v hL hTestLp, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h := hRow a (fun z => (A a).adjoint (v z)) (hPulled a).1
    (hPulled a).2.1 (hPulled a).2.2
  change (∫ z, inner ℝ (U a z) ((A a).adjoint (v z)) ∂μ) =
    -(∫ z, inner ℝ (V a z) (weightedDir ρ i (fun x => (A a).adjoint (v x)) z) ∂μ) +
    (∫ z, inner ℝ (L a z) ((A a).adjoint (v z)) ∂μ) at h
  rw [weightedDir_linear_pullback (A a).adjoint ρ i hv] at h
  exact h


/-- The literal sum of lifted rows has the given real L² readout. -/
theorem the_same_ordered_slot_map_assembles_the_actual_L2_classes :
∀ (p k d : ℕ),
  let Coord := EuclideanSpace ℝ (Fin 4);
  let Slot := EuclideanSpace ℝ (Fin d);
  let Word := Fin k → Fin 4;
  let Tensor := ContinuousMultilinearMap ℝ
    (fun _ : Fin (CovariantSobolev.tensorRank p k) => Coord) ASDAdjoint.AdjointModel;
  ∀ (μ : Measure Coord) (A : (Word → Slot) →L[ℝ] Tensor),
    let slotMap : Word → Slot →L[ℝ] Tensor :=
      fun w => A.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Word => Slot) w);
    let lift : (Word → Lp Slot 2 μ) → Lp Tensor 2 μ :=
      fun (T : Word → Lp Slot 2 μ) => ∑ w : Word, ContinuousLinearMap.compLp (σ := RingHom.id ℝ) (p := 2) (μ := μ) (slotMap w) (T w);
    Continuous lift ∧
      ∀ T, (fun z => lift T z) =ᵐ[μ] fun z => A (fun w => T w z)
:= by
  intro p k d Coord' Slot Word Tensor μ A slotMap lift
  let liftRow (w : Word) (X : Lp Slot 2 μ) : Lp Tensor 2 μ :=
    ContinuousLinearMap.compLp (σ := RingHom.id ℝ) (p := 2) (μ := μ) (slotMap w) X
  have hPoint (X : Word → Slot) : (∑ w : Word, slotMap w (X w)) = A X := by
    dsimp only [slotMap]
    exact ContinuousLinearMap.sum_comp_single (R := ℝ)
      (φ := fun _ : Word => Slot) A X
  have hContinuous (w : Word) : Continuous (liftRow w) := by
    dsimp only [liftRow]
    exact (ContinuousLinearMap.compLpL (E := Slot) (F := Tensor) (σ := RingHom.id ℝ) (p := 2) (μ := μ)
      (slotMap w)).continuous
  constructor
  · dsimp only [lift]
    exact continuous_finsetSum _ fun w _ => (hContinuous w).comp (continuous_apply w)
  · intro X
    dsimp only [lift]
    have hSum := Lp.coeFn_fun_finsetSum (s := Finset.univ)
      (f := fun w : Word => liftRow w (X w))
    have hEach := ae_all_iff.2 (fun w : Word =>
      ContinuousLinearMap.coeFn_compLp (E := Slot) (F := Tensor) (σ := RingHom.id ℝ)
        (p := 2) (μ := μ) (slotMap w) (X w))
    filter_upwards [hSum, hEach] with z hZ hW
    calc
      _ = ∑ w : Word, liftRow w (X w) z := hZ
      _ = ∑ w : Word, slotMap w (X w z) := Finset.sum_congr rfl fun w _ => hW w
      _ = A (fun w => X w z) := hPoint (fun w => X w z)

end KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2
