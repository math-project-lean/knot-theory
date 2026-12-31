import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1473:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_877f5c87b05b_B1473_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem sum_slots_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (e a)) ≤ ∑ b, f b := by
  calc
    (∑ a, f (e a)) = ∑ b ∈ Finset.univ.map e, f b := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hf b)

private def slotsLinear {α β : Type*} {B : β → Type*} {D : α → Type*}
    [∀ b, NormedAddCommGroup (B b)] [∀ b, NormedSpace ℝ (B b)]
    [∀ a, NormedAddCommGroup (D a)] [∀ a, NormedSpace ℝ (D a)]
    (e : α ↪ β) (T : ∀ a, B (e a) →L[ℝ] D a) : PiLp 2 B →ₗ[ℝ] PiLp 2 D where
  toFun x := WithLp.toLp 2 (fun a => T a (x (e a)))
  map_add' x y := PiLp.ext fun a => map_add (T a) (x (e a)) (y (e a))
  map_smul' c x := PiLp.ext fun a => map_smul (T a) c (x (e a))

private theorem slotsLinear_bound {α β : Type*} [Fintype α] [Fintype β]
    {B : β → Type*} {D : α → Type*}
    [∀ b, NormedAddCommGroup (B b)] [∀ b, NormedSpace ℝ (B b)]
    [∀ a, NormedAddCommGroup (D a)] [∀ a, NormedSpace ℝ (D a)]
    (e : α ↪ β) (T : ∀ a, B (e a) →L[ℝ] D a) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ a, ‖T a‖ ≤ M) (x : PiLp 2 B) : ‖slotsLinear e T x‖ ≤ M * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg (slotsLinear e T x)) (mul_nonneg hM (norm_nonneg x))).mp
  rw [PiLp.norm_sq_eq_of_L2 D, mul_pow, PiLp.norm_sq_eq_of_L2 B]
  change (∑ a, ‖T a (x (e a))‖^2) ≤ M^2 * ∑ b, ‖x b‖^2
  calc
    _ ≤ ∑ a, M^2 * ‖x (e a)‖^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_pow]
      apply (sq_le_sq₀ (norm_nonneg (T a (x (e a)))) (mul_nonneg hM (norm_nonneg (x (e a))))).mpr
      exact ((T a).le_opNorm (x (e a))).trans (mul_le_mul_of_nonneg_right (hT a) (norm_nonneg _))
    _ = M^2 * ∑ a, ‖x (e a)‖^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_slots_le e (fun b => ‖x b‖^2) (fun _ => sq_nonneg _)) (sq_nonneg M)

private def slotsMap {α β : Type*} [Fintype α] [Fintype β]
    {B : β → Type*} {D : α → Type*}
    [∀ b, NormedAddCommGroup (B b)] [∀ b, NormedSpace ℝ (B b)]
    [∀ a, NormedAddCommGroup (D a)] [∀ a, NormedSpace ℝ (D a)]
    (e : α ↪ β) (T : ∀ a, B (e a) →L[ℝ] D a) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ a, ‖T a‖ ≤ M) : PiLp 2 B →L[ℝ] PiLp 2 D :=
  (slotsLinear e T).mkContinuous M (slotsLinear_bound e T M hM hT)

private theorem slotsMap_norm {α β : Type*} [Fintype α] [Fintype β]
    {B : β → Type*} {D : α → Type*}
    [∀ b, NormedAddCommGroup (B b)] [∀ b, NormedSpace ℝ (B b)]
    [∀ a, NormedAddCommGroup (D a)] [∀ a, NormedSpace ℝ (D a)]
    (e : α ↪ β) (T : ∀ a, B (e a) →L[ℝ] D a) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ a, ‖T a‖ ≤ M) : ‖slotsMap e T M hM hT‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

run_cmd recordBoundary "BOUNDED_PILP_MAP_ALONG_AN_INJECTIVE_SLOT_SELECTION"

private abbrev ScalarIndex (r j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) 0 j

private def appendIndex (r j : ℕ) (i : Fin 4) : ScalarIndex r j ↪ ScalarIndex r (j+2) where
  toFun a := (Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2) a.1 (fun _ : Fin 2 => i), a.2)
  inj' := by
    intro a b h
    refine Prod.ext ?_ (congrArg (fun c : ScalarIndex r (j+2) => c.2) h)
    funext t
    have ht := congrArg (fun c : ScalarIndex r (j+2) => c.1 (Fin.castAdd 2 t)) h
    simpa only [Fin.addCases_left] using ht

run_cmd recordBoundary "APPENDING_THE_SAME_TWO_DIRECTIONS_PRESERVES_THE_EARLIER_WORD_AND_COLOR"

private abbrev ScalarValue (r j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 0 j

private def restrictCoefficient (r j : ℕ) (i : Fin 4) :
    ScalarValue r (j+2) →L[ℝ] ScalarValue r j :=
  slotsMap (B := fun _ : ScalarIndex r (j+2) => ℝ) (D := fun _ : ScalarIndex r j => ℝ)
    (appendIndex r j i) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 zero_le_one (fun _ => ContinuousLinearMap.norm_id_le)

private theorem restrictCoefficient_norm (r j : ℕ) (i : Fin 4) :
    ‖restrictCoefficient r j i‖ ≤ 1 :=
  slotsMap_norm (B := fun _ : ScalarIndex r (j+2) => ℝ) (D := fun _ : ScalarIndex r j => ℝ)
    (appendIndex r j i) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 zero_le_one (fun _ => ContinuousLinearMap.norm_id_le)

run_cmd recordBoundary "EXACT_FOUR_CONTRACTIVE_COEFFICIENT_RESTRICTIONS"

private def negativeTrace (r j : ℕ) : ScalarValue r (j+2) →L[ℝ] ScalarValue r j :=
  -(∑ i : Fin 4, restrictCoefficient r j i)

private theorem negativeTrace_apply (r j : ℕ) (x : ScalarValue r (j+2)) (a : ScalarIndex r j) :
    negativeTrace r j x a = -(∑ i : Fin 4, x (appendIndex r j i a)) := by
  let read : ScalarValue r j →L[ℝ] ℝ := PiLp.proj _ _ a
  change read ((-(∑ i : Fin 4, restrictCoefficient r j i)) x) = _
  have hRead (i : Fin 4) : read (restrictCoefficient r j i x) = x (appendIndex r j i a) := rfl
  simp only [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum, hRead]

private theorem negativeTrace_norm (r j : ℕ) : ‖negativeTrace r j‖ ≤ 4 := calc
  ‖negativeTrace r j‖ = ‖∑ i : Fin 4, restrictCoefficient r j i‖ := norm_neg _
  _ ≤ ∑ i : Fin 4, ‖restrictCoefficient r j i‖ := norm_sum_le _ _
  _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun i _ => restrictCoefficient_norm r j i)
  _ = 4 := by simp

run_cmd recordBoundary "EXACT_NEGATIVE_FOUR_TERM_TRACE_AND_POINTWISE_NORM"

private def shiftedIndex (k : ℕ) : Fin (k+1) ↪ Fin (k+2+1) where
  toFun j := ⟨j.val+2, by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private abbrev ScalarJet {P : Type*} [MeasurableSpace P] (μ : Measure P) (r k : ℕ) :=
  PiLp 2 (fun j : Fin (k+1) => Lp (ScalarValue r j.val) 2 μ)

private def liftSlot {P : Type*} [MeasurableSpace P] (μ : Measure P) (r k : ℕ) (j : Fin (k+1)) :
    Lp (ScalarValue r (shiftedIndex k j).val) 2 μ →L[ℝ] Lp (ScalarValue r j.val) 2 μ :=
  (negativeTrace r j.val).compLpL 2 μ

private theorem liftSlot_norm {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r k : ℕ) (j : Fin (k+1)) : ‖liftSlot μ r k j‖ ≤ 4 :=
  ((negativeTrace r j.val).norm_compLpL_le (p := 2) (μ := μ)).trans (negativeTrace_norm r j.val)

private def measuredTrace {P : Type*} [MeasurableSpace P] (μ : Measure P) (r k : ℕ) :
    ScalarJet μ r (k+2) →L[ℝ] ScalarJet μ r k :=
  slotsMap
    (B := fun j : Fin (k+2+1) => Lp (ScalarValue r j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (ScalarValue r j.val) 2 μ)
    (shiftedIndex k) (liftSlot μ r k) 4 (by norm_num) (liftSlot_norm μ r k)

private theorem measuredTrace_norm {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r k : ℕ) : ‖measuredTrace μ r k‖ ≤ 4 :=
  slotsMap_norm
    (B := fun j : Fin (k+2+1) => Lp (ScalarValue r j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (ScalarValue r j.val) 2 μ)
    (shiftedIndex k) (liftSlot μ r k) 4 (by norm_num) (liftSlot_norm μ r k)

private theorem measuredTrace_read {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r k : ℕ) (x : ScalarJet μ r (k+2)) (j : Fin (k+1)) :
    (fun q : P => (measuredTrace μ r k x).ofLp j q) =ᵐ[μ]
      fun q => negativeTrace r j.val (x.ofLp (shiftedIndex k j) q) := by
  exact (negativeTrace r j.val).coeFn_compLpL (x.ofLp (shiftedIndex k j))

run_cmd recordBoundary "SAME_LP_TRACE_AND_INJECTIVE_TWO_ORDER_SHIFT"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_negative_trace_on_the_last_two_covariant_slots_is_bounded_at_every_order :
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
  let μ := S.measure;
  let r := ASDDomains.coefficientDimension;
  let I := fun j : ℕ => CovariantSobolev.JetIndex (n := 4) (r := r) 0 j;
  let Z := fun j : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) 0 j;
  let J := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
  let src := fun (k : ℕ) (j : Fin (k+1)) => (⟨j.val+2, by omega⟩ : Fin (k+2+1));
  ∃ (trc : ∀ j : ℕ, Z (j+2) →L[ℝ] Z j)
    (Delta : ∀ k : ℕ, J (k+2) →L[ℝ] J k),
    (∀ (j : ℕ) (x : Z (j+2)) (a : I j),
      trc j x a = -(∑ i : Fin 4, x (Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2) a.1 (fun _ : Fin 2 => i), a.2))) ∧
    (∀ j, ‖trc j‖ ≤ 4) ∧ (∀ k, ‖Delta k‖ ≤ 4) ∧
    ∀ (k : ℕ) (x : J (k+2)) (j : Fin (k+1)),
      (fun q : P => (Delta k x).ofLp j q) =ᵐ[μ]
        fun q => trc j.val (x.ofLp (src k j) q)
:= by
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
  intro μ r I Z J src
  exact ⟨negativeTrace r, measuredTrace μ r, negativeTrace_apply r, negativeTrace_norm r,
    measuredTrace_norm μ r, measuredTrace_read μ r⟩

run_cmd recordBoundary "ORIGINAL_LP_JETS_KEEP_THE_SAME_AE_TRACE_AND_UNIFORM_NORM_FOUR"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots
