import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1442:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_34aeee7acb24_B1442_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (dir i)
private theorem d_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem restrict_read_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure E4} (h : ν ≤ μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp F 2 ν,
      (∀ f : Lp F 2 μ, (fun x => R f x) =ᵐ[ν] fun x => f x) ∧
      ∀ f : Lp F 2 μ, ‖R f‖ ≤ ‖f‖ := by
  have h' : ν ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using h
  let R : Lp F 2 μ →L[ℝ] Lp F 2 ν := Lp.LpToLpOfMeasureLeSMul (by simp) h'
  have hR : ‖R‖ ≤ 1 := by
    simpa only [R,ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2) (by simp) h')
  refine ⟨R,fun f => Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) h' f,fun f => ?_⟩
  exact (R.le_opNorm f).trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hR (norm_nonneg f)))

run_cmd recordBoundary "ACTUAL_CONTRACTIVE_RESTRICTION_OF_THE_SAME_L2_FUNCTION"

section Pairings

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev Test (O : Set E4) (v : E4 → F) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O

private def pair (μ : Measure E4) (f v : E4 → F) : ℝ := ∫ x, inner ℝ (f x) (v x) ∂μ

private theorem pair_congr_ae {μ : Measure E4} {f g : E4 → F}
    (h : f =ᵐ[μ] g) (v : E4 → F) : pair μ f v = pair μ g v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem pair_restrict {B O : Set E4} (hOB : O ⊆ B) {f v : E4 → F}
    (hv : tsupport v ⊆ O) :
    pair (volume.restrict B) f v = pair (volume.restrict O) f v := by
  have hEq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure E4).restrict B)
    (s := O) (f := fun x => inner ℝ (f x) (v x)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv h)),inner_zero_right]
  rw [Measure.restrict_restrict_of_subset hOB] at hEq
  exact hEq.symm

private theorem pair_integrable {μ : Measure E4} {f v : E4 → F}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

private theorem test_derivative {O : Set E4} {v : E4 → F} (hv : Test O v) (i : Fin 4) :
    Test O (D i v) := by
  have hs : tsupport (D i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ (dir i)
  exact ⟨d_smooth hv.1 i,hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩

run_cmd recordBoundary "SAME_COMPACT_TEST_AND_DERIVATIVE_IN_THE_RESTRICTED_MEASURE"

private theorem ae_eq_of_forall_test_pairing_eq [CompleteSpace F] {B : Set E4} (hB : IsOpen B)
    {a b : E4 → F} (ha : MemLp a 2 ((volume : Measure E4).restrict B))
    (hb : MemLp b 2 ((volume : Measure E4).restrict B))
    (hPair : ∀ φ : E4 → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x : E4, inner ℝ (a x) (φ x) ∂(volume : Measure E4).restrict B) =
        ∫ x : E4, inner ℝ (b x) (φ x) ∂(volume : Measure E4).restrict B) :
    a =ᵐ[(volume : Measure E4).restrict B] b := by
  let μ := (volume : Measure E4).restrict B
  let diff (x : E4) : F := a x - b x
  have hDiff : MemLp diff 2 μ := ha.sub hb
  have hLocal : LocallyIntegrableOn diff B (volume : Measure E4) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDiff.locallyIntegrable (by norm_num))
  have hSeparate (g : E4 → ℝ) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
      (hgB : tsupport g ⊆ B) : (∫ x : E4, g x • diff x ∂volume) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      (f := fun x => g x • diff x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgB h)), zero_smul])]
    have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgK
    have hInt : Integrable (fun x => g x • diff x) μ :=
      memLp_one_iff_integrable.mp (hgL.smul hDiff)
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
    intro w
    let φ (x : E4) : F := g x • w
    have hφSupp : tsupport φ ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => w)
    have hφSm : ContDiff ℝ ∞ φ := hg.smul contDiff_const
    have hφK : HasCompactSupport φ := hgK.of_isClosed_subset (isClosed_tsupport _) hφSupp
    have hφB : tsupport φ ⊆ B := hφSupp.trans hgB
    have hφL : MemLp φ 2 μ := hφSm.continuous.memLp_of_hasCompactSupport hφK
    calc
      (∫ x : E4, inner ℝ w (g x • diff x) ∂μ)
          = ∫ x : E4, (inner ℝ (a x) (φ x) - inner ℝ (b x) (φ x)) ∂μ := by
            apply integral_congr_ae
            refine Eventually.of_forall fun x => ?_
            dsimp only
            rw [real_inner_comm (g x • diff x) w]
            simp only [φ, diff, real_inner_smul_left, real_inner_smul_right, inner_sub_left, mul_sub]
      _ = 0 := by
            rw [integral_sub (pair_integrable ha hφL) (pair_integrable hb hφL), hPair φ hφSm hφK hφB, sub_self]
  have hAe := (ae_restrict_iff' hB.measurableSet).mpr
    (hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hSeparate)
  exact hAe.mono fun x hx => sub_eq_zero.mp (show a x - b x = 0 from hx)

end Pairings

run_cmd recordBoundary "EQUALITY_OF_SAME_L2_SLOTS_FROM_ALL_COMPACT_TESTS"

set_option linter.unusedTactic false in
theorem the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot :
∀ d : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let A := F d;
  ∀ (B D : Set E), IsOpen B → IsOpen D → D ⊆ B →
    let μ := vol.restrict B;
    let ν := vol.restrict D;
    ∃ R : Lp A 2 μ →L[ℝ] Lp A 2 ν,
      (∀ x : Lp A 2 μ, ‖R x‖ ≤ ‖x‖) ∧
      (∀ x : Lp A 2 μ, (fun p : E => R x p) =ᵐ[ν] fun p => x p) ∧
      (∀ (m : ℕ) (x : List (Fin 4) → Lp A 2 μ), W d B m x →
        W d D m (fun i => R (x i))) ∧
      ∀ (m n : ℕ) (x : List (Fin 4) → Lp A 2 μ) (y : List (Fin 4) → Lp A 2 ν),
        W d B m x → W d D n y → R (x []) = y [] →
        ∀ word, word.length ≤ m → word.length ≤ n → R (x word) = y word := by
  intro d E F vol dir₀ δ Test₀ W A B Bsmall _ hSmall hSub μ ν
  have hμν : ν ≤ μ := Measure.restrict_mono hSub le_rfl
  obtain ⟨R,hRead,hBound⟩ := restrict_read_clm (F := A) hμν
  have hRestricted (m : ℕ) (x : Word → Lp A 2 μ) (hx : W d B m x) :
      W d Bsmall m (fun w => R (x w)) := by
    intro w i hw v hv
    have hTest : Test Bsmall v := hv
    have hTestB : Test B v := ⟨hTest.1,hTest.2.1,hTest.2.2.trans hSub⟩
    have hWeak := hx w i hw v hTestB
    change pair μ (fun p => x (i :: w) p) v = -pair μ (fun p => x w p) (D i v) at hWeak
    change pair ν (fun p => R (x (i :: w)) p) v = -pair ν (fun p => R (x w) p) (D i v)
    rw [pair_congr_ae (hRead (x (i :: w))), pair_congr_ae (hRead (x w)),
      ← pair_restrict hSub hTest.2.2, ← pair_restrict hSub (test_derivative hTest i).2.2]
    exact hWeak
  refine ⟨R,hBound,hRead,hRestricted,?_⟩
  run_tac liftM (recordBoundary "SAME_CONTRACTIVE_MAP_PRESERVES_THE_WHOLE_WEAK_GRAPH")
  intro m n x y hx hy hZero w hm hn
  have hSmaller := hRestricted m x hx
  induction w with
  | nil => exact hZero
  | cons i w ih =>
    have hm' : w.length < m := Nat.lt_of_succ_le hm
    have hn' : w.length < n := Nat.lt_of_succ_le hn
    have hPrev : R (x w) = y w := ih hm'.le hn'.le
    apply Lp.ext
    apply ae_eq_of_forall_test_pairing_eq hSmall (Lp.memLp (R (x (i :: w)))) (Lp.memLp (y (i :: w)))
    intro v hv hCompact hSupport
    have hxWeak := hSmaller w i hm' v ⟨hv,hCompact,hSupport⟩
    have hyWeak := hy w i hn' v ⟨hv,hCompact,hSupport⟩
    change pair ν (fun p => R (x (i :: w)) p) v = -pair ν (fun p => R (x w) p) (D i v) at hxWeak
    change pair ν (fun p => y (i :: w) p) v = -pair ν (fun p => y w p) (D i v) at hyWeak
    rw [hPrev] at hxWeak
    exact hxWeak.trans hyWeak.symm

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot

end KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
