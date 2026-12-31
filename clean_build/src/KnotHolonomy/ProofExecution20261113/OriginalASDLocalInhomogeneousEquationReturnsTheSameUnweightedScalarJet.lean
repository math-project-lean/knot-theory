import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredScalarEquationGainsTwoOrdersForItsActualSource
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1408:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1408_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_8d8d6f3dc9d7_B1408_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private def orderedWordBound (n : ℕ) : ℝ :=
  1 + ∑ k : Fin (n+1), ∑ _ : Fin k.val → Fin 4, (1 : ℝ)

private theorem orderedWordBound_pos (n : ℕ) : 0 < orderedWordBound n :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one)

private theorem ordered_sum_le (n : ℕ) (f : List (Fin 4) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ n → f (List.ofFn i) ≤ a) :
    (∑ k : Fin (n+1), ∑ i : Fin k.val → Fin 4, f (List.ofFn i)) ≤ orderedWordBound n * a := by
  let N : ℝ := ∑ k : Fin (n+1), ∑ _ : Fin k.val → Fin 4, (1 : ℝ)
  calc
    _ ≤ ∑ k : Fin (n+1), ∑ _ : Fin k.val → Fin 4, (1 : ℝ)*a :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by
        rw [one_mul]
        exact h k.val i (Nat.le_of_lt_succ k.isLt)
    _ = N*a := by simp only [N,Finset.sum_mul]
    _ ≤ orderedWordBound n * a := mul_le_mul_of_nonneg_right
      (by change N ≤ 1+N; linarith) ha

run_cmd recordBoundary "FINITE_ORDERED_WORD_SUM_BOUND_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_local_scalar_solution_has_its_unweighted_ordered_jets :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let EndA := A →L[ℝ] A;
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (gram : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA) (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) → gram x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let P := fun (v : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            δ (fun y => δ v j y) i x) +
          (∑ i : Fin 4, lower i x (δ v i x)) + zero x (v x);
      ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧
        ∀ Rout : ℝ, 0 < Rout → Rout < R →
        let outerBall := Metric.ball x₀ Rout;
        let innerBall := Metric.ball x₀ (Rout / 2);
        let phys := (vol.restrict outerBall).withDensity (fun x => ENNReal.ofReal (ρ x));
        let flat := vol.restrict innerBall;
        let outerFlat := vol.restrict outerBall;
        ∀ n : ℕ, ∃ C > (0 : ℝ),
        ∀ (u g : Lp A 2 phys),
          (∀ v, Test outerBall v →
            (∫ x : E, inner ℝ (u x) (P v x) ∂phys) =
              ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
        ∀ sourceJets : List (Fin 4) → Lp A 2 outerFlat,
          (fun x : E => sourceJets [] x) =ᵐ[outerFlat] (fun x => g x) →
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
            ∀ v, Test outerBall v →
              (∫ x : E, inner ℝ (sourceJets (i :: word) x) (v x) ∂outerFlat) =
                -(∫ x : E, inner ℝ (sourceJets word x) (δ v i x) ∂outerFlat)) →
          ∃ jets : List (Fin 4) → Lp A 2 flat,
            (fun x : E => jets [] x) =ᵐ[flat] (fun x => u x) ∧
            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n + 2 →
              ∀ v, Test innerBall v →
                (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                  -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂flat)) ∧
            ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ n + 2 →
              ‖jets (List.ofFn i)‖ ≤ C * (‖u‖ + ‖g‖ +
                ∑ k : Fin (n + 1), ∑ j : Fin k.val → Fin 4, ‖sourceJets (List.ofFn j)‖)
:= by
  classical
  intro r E A EndA G openBox vol d δ Tst U x₀ hU hx₀ hBox
    gram lower zero ρ hg hPos hCenter hl hz hρ hρPos P
  obtain ⟨R,hR,hRU,hGain⟩ :=
    OriginalASDMeasuredScalarEquationGainsTwoOrdersForItsActualSource.the_same_local_scalar_equation_gains_two_ordered_weak_orders_with_a_bounded_read
      r U x₀ hU hx₀ hBox gram lower zero ρ hg hPos hCenter hl hz hρ hρPos
  refine ⟨R,hR,hRU,?_⟩
  intro Rout hRout hRoutR outerBall innerBall phys flat outerFlat n
  have hHalf : 0 < Rout/2 := half_pos hRout
  have hOuter : Metric.closedBall x₀ Rout ⊆ U :=
    (Metric.closedBall_subset_closedBall hRoutR.le).trans hRU
  have hInner : Metric.closedBall x₀ (Rout/2) ⊆ U :=
    (Metric.closedBall_subset_closedBall (half_lt_self hRout).le).trans hOuter
  let reciprocal : E → ℝ := fun x => (ρ x)⁻¹
  have hReciprocal : ContDiffOn ℝ ∞ reciprocal U :=
    hρ.inv (fun x hx => (hρPos x hx).ne')
  obtain ⟨Cρ,hCρ,hWeightSource⟩ :=
    OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar.the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound
      r U x₀ Rout hU hRout hOuter ρ hρ n
  obtain ⟨Cg,hCg,hSolve⟩ := hGain Rout hRout hRoutR n
  obtain ⟨Ci,hCi,hUnweight⟩ :=
    OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar.the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound
      r U x₀ (Rout/2) hU hHalf hInner reciprocal hReciprocal (n+2)
  let SScale := orderedWordBound n * Cρ
  let GScale := Cg * (1 + SScale)
  let C := Ci * (orderedWordBound (n+2) * GScale)
  have hSS : 0 < SScale := mul_pos (orderedWordBound_pos n) hCρ
  have hGS : 0 < GScale := mul_pos hCg (by linarith)
  have hC : 0 < C := mul_pos hCi (mul_pos (orderedWordBound_pos _) hGS)
  run_tac liftM (recordBoundary "SAME_RADIUS_AND_THREE_JET_ESTIMATES_FIXED_BEFORE_INPUT")
  refine ⟨C,hC,?_⟩
  intro u g hu sourceJets hSource0 hSourceD
  obtain ⟨weightedSource,hSourceRead,hWeightedSourceD,hSourceBound⟩ :=
    hWeightSource sourceJets hSourceD
  have hSourceRead0 : (fun x : E => weightedSource [] x) =ᵐ[outerFlat]
      (fun x => ρ x • sourceJets [] x) := by
    simpa using hSourceRead ([] : List (Fin 4)) (by simp)
  have hWeightedSource0 : (fun x : E => weightedSource [] x) =ᵐ[outerFlat]
      (fun x => ρ x • g x) :=
    hSourceRead0.trans (hSource0.mono fun x hx => congrArg (fun a : A => ρ x • a) hx)
  obtain ⟨W,hW,_,weightedJets,hWeightedJets0,hWeightedD,hGainBound⟩ :=
    hSolve u g hu weightedSource hWeightedSource0 hWeightedSourceD
  obtain ⟨jets,hRead,hJetD,hInverseBound⟩ := hUnweight weightedJets hWeightedD
  have hRead0 : (fun x : E => jets [] x) =ᵐ[flat]
      (fun x => reciprocal x • weightedJets [] x) := by
    simpa using hRead ([] : List (Fin 4)) (by simp)
  have hWeighted0 : (fun x : E => weightedJets [] x) =ᵐ[flat]
      (fun x => ρ x • u x) := by
    rw [hWeightedJets0]
    exact hW
  have hOnInner : ∀ᵐ x ∂flat, x ∈ innerBall :=
    ae_restrict_mem (μ := vol) (show MeasurableSet innerBall from Metric.isOpen_ball.measurableSet)
  refine ⟨jets,hRead0.trans ?_,hJetD,?_⟩
  · filter_upwards [hWeighted0,hOnInner] with x hx hxIn
    have hrx : ρ x ≠ 0 := (hρPos x (hInner (Metric.ball_subset_closedBall hxIn))).ne'
    rw [hx,smul_smul,show reciprocal x * ρ x = 1 from inv_mul_cancel₀ hrx,one_smul]
  · let S := ∑ k : Fin (n+1), ∑ i : Fin k.val → Fin 4, ‖sourceJets (List.ofFn i)‖
    let T := ∑ k : Fin (n+1), ∑ i : Fin k.val → Fin 4, ‖weightedSource (List.ofFn i)‖
    let J := ∑ k : Fin (n+3), ∑ i : Fin k.val → Fin 4, ‖weightedJets (List.ofFn i)‖
    let N := ‖u‖ + ‖g‖ + S
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hTS : T ≤ SScale * S := by
      calc
        _ ≤ orderedWordBound n * (Cρ*S) :=
          ordered_sum_le n (fun w => ‖weightedSource w‖) (mul_nonneg hCρ.le hS) hSourceBound
        _ = _ := by dsimp [SScale]; ring
    have hNS : S ≤ N := by dsimp [N]; linarith [norm_nonneg u,norm_nonneg g]
    have hInput : ‖u‖ + ‖g‖ + T ≤ (1+SScale)*N := by
      calc
        _ ≤ ‖u‖ + ‖g‖ + SScale*S := add_le_add le_rfl hTS
        _ ≤ N + SScale*N := add_le_add (le_add_of_nonneg_right hS)
          (mul_le_mul_of_nonneg_left hNS hSS.le)
        _ = _ := by ring
    have hEach (m : ℕ) (i : Fin m → Fin 4) (hm : m ≤ n+2) :
        ‖weightedJets (List.ofFn i)‖ ≤ GScale*N := by
      calc
        _ ≤ Cg * (‖u‖ + ‖g‖ + T) := hGainBound m i hm
        _ ≤ Cg * ((1+SScale)*N) := mul_le_mul_of_nonneg_left hInput hCg.le
        _ = _ := by dsimp [GScale]; ring
    have hJ : J ≤ orderedWordBound (n+2) * (GScale*N) :=
      ordered_sum_le (n+2) (fun w => ‖weightedJets w‖) (mul_nonneg hGS.le hN) hEach
    run_tac liftM (recordBoundary "BOTH_ORDERED_WORD_NORM_SUMS_CONTROL_THE_ACTUAL_READ")
    intro m i hm
    change ‖jets (List.ofFn i)‖ ≤ C*N
    calc
      _ ≤ Ci*J := hInverseBound m i hm
      _ ≤ Ci * (orderedWordBound (n+2) * (GScale*N)) := mul_le_mul_of_nonneg_left hJ hCi.le
      _ = _ := by dsimp [C]; ring

run_cmd recordBoundary "RECIPROCAL_DENSITY_RETURNS_THE_SAME_PHYSICAL_SOLUTION_AND_BOUND"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet
