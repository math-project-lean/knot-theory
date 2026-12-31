import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedCartanCorrectionHasAllItsSameWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1449:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aafd2df08e3f_B1449_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
open OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
open OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev Color (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev mu (O : Set E4) : Measure E4 := (volume : Measure E4).restrict O
private abbrev Tower (d : ℕ) (O : Set E4) := Word → Lp (Color d) 2 (mu O)
private abbrev End (d : ℕ) := Color d →L[ℝ] Color d
private abbrev Axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev OpenBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : E4 → F) (x : E4) : F := fderiv ℝ v x (Axis i)
private abbrev Test (d : ℕ) (O : Set E4) (v : E4 → Color d) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O
private def pairing {d : ℕ} (O : Set E4) (f v : E4 → Color d) : ℝ :=
  ∫ x, inner ℝ (f x) (v x) ∂(mu O)
private abbrev WeakJet (d : ℕ) (O : Set E4) (m : ℕ) (y : Tower d O) :=
  ∀ (w : Word) (i : Fin 4), w.length < m → ∀ v, Test d O v →
    pairing O (fun x => y (i :: w) x) v = -pairing O (fun x => y w x) (deriv i v)

private def wordMass (n : ℕ) (f : Word → ℝ) : ℝ :=
  ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, f (List.ofFn j)

private theorem wordMass_nonneg (n : ℕ) {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ wordMass n f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _

private theorem word_le_mass (n : ℕ) (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : Word) (hw : w.length ≤ n) : f w ≤ wordMass n f := by
  let k : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le hw⟩
  have h₁ : f (List.ofFn w.get) ≤ ∑ j : Fin k.val → Fin 4, f (List.ofFn j) :=
    Finset.single_le_sum (f := fun j : Fin k.val → Fin 4 => f (List.ofFn j))
      (fun j _ => hf _) (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h₁
  exact h₁.trans (Finset.single_le_sum
    (f := fun k : Fin (n+1) => ∑ j : Fin k.val → Fin 4, f (List.ofFn j))
    (fun k _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ k))

private theorem wordMass_bound (n : ℕ) {f : Word → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ w, w.length ≤ n → f w ≤ M) :
    wordMass n f ≤ (1 + wordMass n (fun _ => 1)) * M := by
  have hs : wordMass n f ≤ wordMass n (fun _ => M) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      h _ (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)
  have he : wordMass n (fun _ => M) = wordMass n (fun _ => 1) * M := by
    simp only [wordMass,Finset.sum_mul,one_mul]
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)

private abbrev Mass {d : ℕ} {O : Set E4} (m : ℕ) (y : Tower d O) : ℝ :=
  wordMass m (fun w => ‖y w‖)
private abbrev countWords (m : ℕ) : ℝ := 1 + wordMass m (fun _ => 1)
private theorem mass_nonneg {d : ℕ} {O : Set E4} (m : ℕ) (y : Tower d O) : 0 ≤ Mass m y :=
  wordMass_nonneg _ (fun _ => norm_nonneg _)
private theorem countWords_pos (m : ℕ) : 0 < countWords m :=
  add_pos_of_pos_of_nonneg zero_lt_one (wordMass_nonneg _ (fun _ => zero_le_one))

private theorem weak_mono {d m n : ℕ} {O : Set E4} {y : Tower d O}
    (h : WeakJet d O n y) (hm : m ≤ n) : WeakJet d O m y :=
  fun w i hw => h w i (hw.trans_le hm)

private theorem test_derivative {d : ℕ} {O : Set E4} {v : E4 → Color d}
    (hv : Test d O v) (i : Fin 4) : Test d O (deriv i v) := by
  have hSub : tsupport (deriv i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ (Axis i)
  exact ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSub, hSub.trans hv.2.2⟩

private theorem test_memLp {d : ℕ} {O : Set E4} {v : E4 → Color d}
    (hv : Test d O v) : MemLp v 2 (mu O) :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

private theorem pair_ae {d : ℕ} {O : Set E4} {f g : E4 → Color d}
    (h : f =ᵐ[mu O] g) (v : E4 → Color d) : pairing O f v = pairing O g v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem pair_integrable {d : ℕ} {O : Set E4} {f v : E4 → Color d}
    (hf : MemLp f 2 (mu O)) (hv : MemLp v 2 (mu O)) :
    Integrable (fun x => inner ℝ (f x) (v x)) (mu O) :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

private theorem pair_lp_add {d : ℕ} {O : Set E4} (f g : Lp (Color d) 2 (mu O))
    {v : E4 → Color d} (hv : MemLp v 2 (mu O)) :
    pairing O (fun x => (f + g) x) v = pairing O f v + pairing O g v := by
  calc
    _ = pairing O (fun x => f x + g x) v := pair_ae (Lp.coeFn_add f g) v
    _ = _ := by
      unfold pairing
      simp only [inner_add_left]
      exact integral_add (pair_integrable (Lp.memLp f) hv) (pair_integrable (Lp.memLp g) hv)

private theorem pair_lp_neg {d : ℕ} {O : Set E4} (f : Lp (Color d) 2 (mu O))
    (v : E4 → Color d) : pairing O (fun x => (-f) x) v = -pairing O f v := by
  calc
    _ = pairing O (fun x => -(f x)) v := pair_ae (Lp.coeFn_neg f) v
    _ = _ := by simp only [pairing, inner_neg_left, integral_neg]

private theorem pair_lp_zero {d : ℕ} {O : Set E4} (v : E4 → Color d) :
    pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) v = 0 := by
  have h : pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x)
      v = pairing O (fun _ => 0) v := pair_ae (Lp.coeFn_zero (Color d) 2 (mu O)) v
  rw [h]
  simp [pairing]

private theorem weak_add {d m : ℕ} {O : Set E4} {y z : Tower d O}
    (hy : WeakJet d O m y) (hz : WeakJet d O m z) : WeakJet d O m (y + z) := by
  intro w i hw v hv
  change pairing O (fun x => (y (i :: w) + z (i :: w)) x) v =
    -pairing O (fun x => (y w + z w) x) (deriv i v)
  rw [pair_lp_add _ _ (test_memLp hv),pair_lp_add _ _ (test_memLp (test_derivative hv i)),
    hy w i hw v hv,hz w i hw v hv]
  ring

private theorem weak_neg {d m : ℕ} {O : Set E4} {y : Tower d O}
    (hy : WeakJet d O m y) : WeakJet d O m (-y) := by
  intro w i hw v hv
  change pairing O (fun x => (-y (i :: w)) x) v =
    -pairing O (fun x => (-y w) x) (deriv i v)
  rw [pair_lp_neg,pair_lp_neg,hy w i hw v hv]

private theorem weak_smul {d m : ℕ} {O : Set E4} (c : ℝ) {y : Tower d O}
    (hy : WeakJet d O m y) : WeakJet d O m (c • y) := by
  have hp (f : Lp (Color d) 2 (mu O)) (v : E4 → Color d) :
      pairing O (fun x => (c • f) x) v = c * pairing O f v := by
    calc
      _ = pairing O (fun x => c • f x) v := pair_ae (Lp.coeFn_smul c f) v
      _ = _ := by
        unfold pairing
        simp only [real_inner_smul_left]
        exact integral_const_mul c _
  intro word i hw v hv
  change pairing O (fun x => (c • y (i :: word)) x) v =
    -pairing O (fun x => (c • y word) x) (deriv i v)
  rw [hp, hp, hy word i hw v hv, mul_neg]

private def BoundedJet (d : ℕ) (O : Set E4) (m : ℕ) (f : E4 → Color d) (C : ℝ) : Prop :=
  ∃ y : Tower d O, WeakJet d O m y ∧ (fun x : E4 => y [] x) =ᵐ[mu O] f ∧
    ∀ word : Word, word.length ≤ m → ‖y word‖ ≤ C

private theorem word_bound {d m : ℕ} {O : Set E4} {y : Tower d O} {C : ℝ}
    (h : ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m → ‖y (List.ofFn i)‖ ≤ C)
    (word : Word) (hw : word.length ≤ m) : ‖y word‖ ≤ C := by
  simpa only [List.ofFn_get] using h word.length word.get hw

private theorem bounded_ae {d m : ℕ} {O : Set E4} {f g : E4 → Color d} {C : ℝ}
    (h : BoundedJet d O m f C) (he : f =ᵐ[mu O] g) : BoundedJet d O m g C := by
  obtain ⟨y, hW, hval, hB⟩ := h
  exact ⟨y, hW, hval.trans he, hB⟩

private theorem bounded_mono {d m : ℕ} {O : Set E4} {f : E4 → Color d} {C D : ℝ}
    (h : BoundedJet d O m f C) (he : C ≤ D) : BoundedJet d O m f D := by
  obtain ⟨y, hW, hval, hB⟩ := h
  exact ⟨y, hW, hval, fun word hw => (hB word hw).trans he⟩

private theorem bounded_zero {d m : ℕ} {O : Set E4} : BoundedJet d O m 0 0 := by
  refine ⟨0, ?_, Lp.coeFn_zero (Color d) 2 (mu O), fun _ _ => by simp⟩
  intro word i hw v hv
  change pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) v =
    - pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) (deriv i v)
  rw [pair_lp_zero, pair_lp_zero, neg_zero]

private theorem bounded_add {d m : ℕ} {O : Set E4} {f g : E4 → Color d} {C D : ℝ}
    (hf : BoundedJet d O m f C) (hg : BoundedJet d O m g D) :
    BoundedJet d O m (f+g) (C+D) := by
  obtain ⟨y, hy, hy0, hyB⟩ := hf
  obtain ⟨z, hz, hz0, hzB⟩ := hg
  refine ⟨y+z, weak_add hy hz, (Lp.coeFn_add (y []) (z [])).trans (hy0.add hz0), ?_⟩
  intro word hw
  exact (norm_add_le (y word) (z word)).trans (add_le_add (hyB word hw) (hzB word hw))

private theorem bounded_neg {d m : ℕ} {O : Set E4} {f : E4 → Color d} {C : ℝ}
    (hf : BoundedJet d O m f C) : BoundedJet d O m (-f) C := by
  obtain ⟨y, hy, hy0, hyB⟩ := hf
  refine ⟨-y, weak_neg hy, (Lp.coeFn_neg (y [])).trans hy0.neg, ?_⟩
  intro word hw
  simpa only [Pi.neg_apply, norm_neg] using hyB word hw

private theorem bounded_sub {d m : ℕ} {O : Set E4} {f g : E4 → Color d} {C D : ℝ}
    (hf : BoundedJet d O m f C) (hg : BoundedJet d O m g D) :
    BoundedJet d O m (f-g) (C+D) := by
  simpa only [sub_eq_add_neg] using bounded_add hf (bounded_neg hg)

private theorem bounded_half {d m : ℕ} {O : Set E4} {f : E4 → Color d} {C : ℝ}
    (h : BoundedJet d O m f (C+C)) : BoundedJet d O m ((1/2 : ℝ) • f) C := by
  obtain ⟨y, hy, hval, hB⟩ := h
  refine ⟨(1/2 : ℝ) • y, weak_smul _ hy, (Lp.coeFn_smul _ (y [])).trans (hval.const_smul _), ?_⟩
  intro word hw
  change ‖(1/2 : ℝ) • y word‖ ≤ C
  calc
    _ = (1/2 : ℝ) * ‖y word‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    _ ≤ (1/2 : ℝ) * (C+C) := mul_le_mul_of_nonneg_left (hB word hw) (by norm_num)
    _ = C := by ring

private theorem bounded_sum {d m : ℕ} {O : Set E4} {I : Type*} (S : Finset I)
    (f : I → E4 → Color d) (C : I → ℝ) (h : ∀ i ∈ S, BoundedJet d O m (f i) (C i)) :
    BoundedJet d O m (∑ i ∈ S, f i) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (bounded_zero (d := d) (m := m) (O := O))
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact bounded_add (h i (Finset.mem_insert_self i S)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem mass_mono {d : ℕ} {O : Set E4} (y : Tower d O) {m s : ℕ} (hm : m ≤ s) :
    Mass m y ≤ Mass s y := by
  let f (k : ℕ) := ∑ i : Fin k → Fin 4, ‖y (List.ofFn i)‖
  change (∑ j : Fin (m+1), f j.val) ≤ ∑ j : Fin (s+1), f j.val
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem bounded_restrict {d m : ℕ} {O V : Set E4} (hO : IsOpen O) (hV : IsOpen V)
    (hVO : V ⊆ O) {f : E4 → Color d} {C : ℝ} (h : BoundedJet d O m f C) :
    BoundedJet d V m f C := by
  obtain ⟨R, hR, hRead, hWeak, _⟩ :=
    the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot d O V hO hV hVO
  obtain ⟨y, hW, hv, hb⟩ := h
  have hμ : mu V ≤ mu O := Measure.restrict_mono_set volume hVO
  exact ⟨fun word => R (y word), hWeak m y hW,
    (hRead (y [])).trans (hv.filter_mono (ae_mono hμ)),
    fun word hw => (hR (y word)).trans (hb word hw)⟩

private theorem smooth_multiplier_zero_slot (d : ℕ) (U : Set E4) (x₀ : E4) (r : ℝ)
    (hU : IsOpen U) (hr : 0 < r) (hclose : Metric.closedBall x₀ r ⊆ U)
    (M : E4 → End d) (hM : ContDiffOn ℝ ∞ M U) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ y : Tower d (Metric.ball x₀ r), WeakJet d (Metric.ball x₀ r) m y →
      BoundedJet d (Metric.ball x₀ r) m (fun x => M x (y [] x)) (D * Mass m y) := by
  obtain ⟨D, hD, hMul⟩ :=
    the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets
      d d U x₀ r hU hr hclose M hM m
  refine ⟨D, hD, fun y hy => ?_⟩
  obtain ⟨q, hq, hval, hb⟩ := hMul y hy
  refine ⟨q, hq, ?_, word_bound hb⟩
  have hh := hval ([] : Word) (Nat.zero_le m)
  simpa only [List.foldr_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hh

run_cmd recordBoundary "ORDERED_REAL_WEAK_TESTS_AND_SAME_MEASURE_MULTIPLIERS"

private def traceNeg {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin 4 → A) : A :=
  -∑ i : Fin 4, ∑ j : Fin 4, g i j • f i j

private theorem traceNeg_add {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (f h : Fin 4 → Fin 4 → A) :
    traceNeg g (f+h) = traceNeg g f + traceNeg g h := by
  simp only [traceNeg, Pi.add_apply, smul_add, Finset.sum_add_distrib, neg_add]

private theorem traceNeg_neg {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin 4 → A) :
    traceNeg g (-f) = -traceNeg g f := by
  simp only [traceNeg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_neg]

private theorem traceNeg_smul {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin 4 → A) (c : ℝ) :
    traceNeg g (c • f) = c • traceNeg g f := by
  simp only [traceNeg, Pi.smul_apply, smul_neg, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private def linTerm {d : ℕ} (H : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (a : Fin 4 → Color d) (da : Fin 4 → Fin 4 → Color d) (u : Color d) (du : Fin 4 → Color d)
    (B : Fin 4 → End d) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : Color d :=
  H (a i) (du j) + H (a j) (du i) + H (da i j) u +
    B i (H (a j) u) + H (a i) (B j u) - ∑ k : Fin 4, Γ i j k • H (a k) u

private def quadTerm {d : ℕ} (H : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (a : Fin 4 → Color d) (u : Color d) (i j : Fin 4) : Color d := H (a i) (H (a j) u)

private theorem linTerm_neg {d : ℕ} (H : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (a : Fin 4 → Color d) (da : Fin 4 → Fin 4 → Color d) (u : Color d) (du : Fin 4 → Color d)
    (B : Fin 4 → End d) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    linTerm H (-a) (-da) u du B Γ = -linTerm H a da u du B Γ := by
  funext i j
  simp only [linTerm, Pi.neg_apply, map_neg, neg_apply, smul_neg, Finset.sum_neg_distrib, neg_sub]
  abel

private theorem quadTerm_neg {d : ℕ} (H : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (a : Fin 4 → Color d) (u : Color d) : quadTerm H (-a) u = quadTerm H a u := by
  funext i j
  simp only [quadTerm, Pi.neg_apply, map_neg, neg_apply, neg_neg]

private theorem half_add_of_signs {A : Type*} [AddCommGroup A] [Module ℝ A] (a b : A) :
    (1/2 : ℝ) • ((a+b)+(-a+b)) = b := by
  rw [show (a+b)+(-a+b) = b+b by abel, ← two_smul ℝ b, smul_smul]
  norm_num

private theorem half_sub_of_signs {A : Type*} [AddCommGroup A] [Module ℝ A] (a b : A) :
    (1/2 : ℝ) • ((a+b)-(-a+b)) = a := by
  rw [show (a+b)-(-a+b) = a+a by abel, ← two_smul ℝ a, smul_smul]
  norm_num

private theorem final_bound (C W D A : ℝ) (hD : 0 ≤ D)
    (hA : 0 ≤ A) :
    (C*(A+A^2) + W*(C*(A+A^2))) + D*A ≤
      (1 + (1+W)*C + D)*(A+A^2) := by
  have hZ : 0 ≤ A + A^2 := add_nonneg hA (sq_nonneg A)
  have h : D * A ≤ D * (A + A^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg A)) hD
  calc
    _ ≤ (C*(A+A^2) + W*(C*(A+A^2))) + D*(A+A^2) := add_le_add le_rfl h
    _ = ((1+W)*C + D)*(A+A^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hZ

run_cmd recordBoundary "EXACT_TRACE_POLARIZATION_WITH_ORIGINAL_SIGNS"

theorem the_weight_cancelled_cartan_correction_has_the_actual_ordered_weak_jets :
∀ d : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let A := F d;
  let End := A →L[ℝ] A;
  let mass := fun (B : Set E) (n : ℕ) (jets : List (Fin 4) → Lp A 2 (vol.restrict B)) =>
    ∑ j : Fin (n+1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖;
  ∀ (U : Set E) (x₀ : E) (R r₁ r₂ : ℝ),
    IsOpen U → 0 < r₂ → r₂ < r₁ → r₁ < R → Metric.closedBall x₀ R ⊆ U ∩ openBox →
    let outer := Metric.ball x₀ R;
    let innerBall := Metric.ball x₀ r₂;
    let μ := vol.restrict outer;
    let μsmall := vol.restrict innerBall;
    ∀ (ginv : Fin 4 → Fin 4 → E → ℝ) (B : Fin 4 → E → End)
      (Γ : Fin 4 → Fin 4 → Fin 4 → E → ℝ) (w : E → ℝ) (drift : Fin 4 → E → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (ginv i j) U) → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
      (∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U) → ContDiffOn ℝ ∞ w U →
      (∀ i, ContDiffOn ℝ ∞ (drift i) U) →
    ∀ (H : A →L[ℝ] A →L[ℝ] A) (u : E → A), ContDiffOn ℝ ∞ u U →
      ∀ (s m : ℕ), 4 ≤ s → m+1 ≤ s →
        ∀ uJet : List (Fin 4) → Lp A 2 μ, W d outer (m+1) uJet →
          (fun x : E => uJet [] x) =ᵐ[μ] u →
          (∀ i, (fun x : E => uJet [i] x) =ᵐ[μ] δ d u i) →
        ∃ D > (0 : ℝ), ∀ a : Fin 4 → List (Fin 4) → Lp A 2 μ,
          (∀ i, W d outer s (a i)) →
          let af := fun i x => a i [] x;
          let da := fun i j x => a j [i] x;
          let val := fun x => -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
            (H (af i x) (δ d u j x) + H (af j x) (δ d u i x) + H (da i j x) (u x) +
              (drift i x) • H (af j x) (u x) + B i x (H (af j x) (u x)) +
              H (af i x) (B j x (u x)) + (w x) • H (af i x) (H (af j x) (u x)) -
              ∑ k : Fin 4, (Γ i j k x) • H (af k x) (u x)));
          ∃ out : List (Fin 4) → Lp A 2 μsmall,
            W d innerBall m out ∧ (fun x : E => out [] x) =ᵐ[μsmall] val ∧
            ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
              let massA := ∑ j : Fin 4, mass outer s (a j);
              ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) := by
  classical
  intro d E F vol dir openBox δ Test W A End mass U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hclose
    outer innerBall μ μsmall ginv B Γ w drift hg hB hΓ hw hDr H u hu
    s m hs hm uJet huJet hu0 hu1
  have hrR : r₂ < R := hr₂₁.trans hr₁R
  have hR : 0 < R := hr₂.trans hrR
  have hcloseU : Metric.closedBall x₀ R ⊆ U := hclose.trans inter_subset_left
  have hcloseSmall : Metric.closedBall x₀ r₂ ⊆ U :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hcloseU
  have hsmall : innerBall ⊆ outer := Metric.ball_subset_ball hrR.le
  have hμsmall : μsmall ≤ μ := Measure.restrict_mono_set vol hsmall

  obtain ⟨C, hC, hParent⟩ :=
    the_same_two_first_order_and_all_lower_connection_terms_have_their_ordered_weak_jets
      d U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hclose ginv B Γ hg hB hΓ H s m hs hm
  let weightM : E → End := fun x => w x • ContinuousLinearMap.id ℝ A
  have hWeight : ContDiffOn ℝ ∞ weightM U := hw.smul contDiffOn_const
  obtain ⟨Cw, hCw, hMultiplyWeight⟩ := smooth_multiplier_zero_slot d U x₀ r₂ hU hr₂ hcloseSmall
    weightM hWeight m
  let driftM (i j : Fin 4) : E → End := fun x =>
    -(ginv i j x * drift i x) • H.flip (u x)
  have hDriftSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (driftM i j) U :=
    ((hg i j).mul (hDr i)).neg.smul (H.flip.contDiff.comp_contDiffOn hu)
  choose c hc hMultiplyDrift using fun i j : Fin 4 =>
    smooth_multiplier_zero_slot d U x₀ R hU hR hcloseU (driftM i j) (hDriftSmooth i j) m
  let Cu := C * Mass (m+1) uJet
  have hCu : 0 ≤ Cu := mul_nonneg hC.le (mass_nonneg _ _)
  let Cdrift : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, c i j
  have hCdrift : 0 ≤ Cdrift := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hc i j).le
  let Wcount := Cw * countWords m
  have hWcount : 0 ≤ Wcount := mul_nonneg hCw.le (countWords_pos _).le
  let D := 1 + (1+Wcount)*Cu + Cdrift
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (add_nonneg zero_le_one hWcount) hCu)) hCdrift
  refine ⟨D, hD, ?_⟩
  intro a ha af da val
  let massA : ℝ := ∑ j : Fin 4, Mass s (a j)
  have hmassA : 0 ≤ massA := Finset.sum_nonneg fun j _ => mass_nonneg _ (a j)
  let K := Cu * (massA+massA^2)
  have hK : 0 ≤ K := mul_nonneg hCu (add_nonneg hmassA (sq_nonneg _))
  let lin (t : Fin 4 → Tower d outer) (x : E) : A :=
    traceNeg (fun i j => ginv i j x)
      (linTerm H (fun i => t i [] x) (fun i j => t j [i] x) (u x) (fun i => δ d u i x)
        (fun i => B i x) (fun i j k => Γ i j k x))
  let quad (t : Fin 4 → Tower d outer) (x : E) : A :=
    traceNeg (fun i j => ginv i j x) (quadTerm H (fun i => t i [] x) (u x))
  have hu0small : (fun x : E => uJet [] x) =ᵐ[μsmall] u :=
    hu0.filter_mono (ae_mono hμsmall)
  have hu1small : ∀ᵐ x ∂μsmall, ∀ i : Fin 4, uJet [i] x = δ d u i x :=
    ae_all_iff.2 fun i => (hu1 i).filter_mono (ae_mono hμsmall)
  have hBoth (t : Fin 4 → Tower d outer) (ht : ∀ i, WeakJet d outer s (t i)) :
      BoundedJet d innerBall m (lin t + quad t)
        (Cu * ((∑ j, Mass s (t j)) + (∑ j, Mass s (t j))^2)) := by
    obtain ⟨q, hq, hval, hBound⟩ := hParent t uJet ht huJet
    let massT := ∑ j : Fin 4, Mass s (t j)
    have hBq : ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m → ‖q (List.ofFn i)‖ ≤
        Cu * (massT + massT^2) := by
      intro k i hk
      calc
        ‖q (List.ofFn i)‖ ≤ C * (massT + massT^2) * Mass (m+1) uJet := hBound k i hk
        _ = Cu * (massT + massT^2) := mul_right_comm _ _ _
    refine ⟨q, hq, ?_, word_bound hBq⟩
    have h0 := hval ([] : Word) (Nat.zero_le m)
    filter_upwards [h0, hu0small, hu1small] with x hx hx0 hx1
    simp only [List.foldr_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.nil_append, smul_apply, ContinuousLinearMap.id_apply] at hx
    rw [hx]
    simp only [Pi.add_apply, lin, quad]
    rw [← traceNeg_add]
    unfold traceNeg linTerm quadTerm
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [hx0, hx1 i, hx1 j]
    simp only [Pi.add_apply]
    abel
  have hPos : BoundedJet d innerBall m (lin a + quad a) K := hBoth a ha
  let negA : Fin 4 → Tower d outer := fun j => -a j
  have hNegMass : (∑ j : Fin 4, Mass s (negA j)) = massA := by
    simp only [massA, Mass, wordMass, negA, Pi.neg_apply, norm_neg]
  have hNeg' := hBoth negA (fun j => weak_neg (ha j))
  rw [hNegMass] at hNeg'
  have hNeg : BoundedJet d innerBall m (-lin a + quad a) K := by
    refine bounded_ae hNeg' ?_
    have hNegRead (word : Word) : ∀ᵐ x ∂μsmall, ∀ j : Fin 4, negA j word x = -(a j word x) :=
      ae_all_iff.2 fun j => (Lp.coeFn_neg (a j word)).filter_mono (ae_mono hμsmall)
    have hz := hNegRead []
    have h1 : ∀ᵐ x ∂μsmall, ∀ i : Fin 4, ∀ j : Fin 4, negA j [i] x = -(a j [i] x) :=
      ae_all_iff.2 fun i => hNegRead [i]
    filter_upwards [hz, h1] with x h0 h1
    simp only [Pi.add_apply, Pi.neg_apply, lin, quad, h0, h1]
    let v (i : Fin 4) := a i [] x
    let dv (i j : Fin 4) := a j [i] x
    let du (i : Fin 4) := δ d u i x
    let bx (i : Fin 4) := B i x
    let cx (i j k : Fin 4) := Γ i j k x
    let gx (i j : Fin 4) := ginv i j x
    change traceNeg gx (linTerm H (-v) (-dv) (u x) du bx cx) +
      traceNeg gx (quadTerm H (-v) (u x)) =
      -traceNeg gx (linTerm H v dv (u x) du bx cx) + traceNeg gx (quadTerm H v (u x))
    rw [linTerm_neg, quadTerm_neg, traceNeg_neg]
  have hLin : BoundedJet d innerBall m (lin a) K :=
    bounded_ae (bounded_half (bounded_sub hPos hNeg))
      (Eventually.of_forall fun x => half_sub_of_signs (lin a x) (quad a x))
  have hQuad : BoundedJet d innerBall m (quad a) K :=
    bounded_ae (bounded_half (bounded_add hPos hNeg))
      (Eventually.of_forall fun x => half_add_of_signs (lin a x) (quad a x))
  run_tac liftM (recordBoundary "ACTUAL_SIGNED_PARENT_TOWERS_SPLIT_BY_POLARIZATION")
  have hWeighted : BoundedJet d innerBall m (fun x => w x • quad a x) (Wcount*K) := by
    obtain ⟨y, hy, hyv, hb⟩ := hQuad
    have hmass : Mass m y ≤ countWords m * K := wordMass_bound m K hK hb
    have hp : BoundedJet d innerBall m (fun x => weightM x (y [] x)) (Cw * Mass m y) :=
      hMultiplyWeight y hy
    apply bounded_mono _ (by simpa only [Wcount, mul_assoc] using mul_le_mul_of_nonneg_left hmass hCw.le)
    apply bounded_ae hp
    filter_upwards [hyv] with x hx
    change (w x • ContinuousLinearMap.id ℝ A) (y [] x) = _
    rw [hx, smul_apply]
    rfl
  have hSubMass (j : Fin 4) : Mass m (a j) ≤ massA :=
    (mass_mono (a j) (by omega : m ≤ s)).trans
      (Finset.single_le_sum (fun i _ => mass_nonneg s (a i)) (Finset.mem_univ j))
  have hEach (i j : Fin 4) :
      BoundedJet d innerBall m (fun x => driftM i j x (a j [] x)) (c i j * massA) := by
    have hp := hMultiplyDrift i j (a j) (weak_mono (ha j) (by omega : m ≤ s))
    exact bounded_restrict Metric.isOpen_ball Metric.isOpen_ball hsmall
      (bounded_mono hp (mul_le_mul_of_nonneg_left (hSubMass j) (hc i j).le))
  let driftVal (x : E) : A := ∑ i : Fin 4, ∑ j : Fin 4, driftM i j x (af j x)
  have hDriftPacket : BoundedJet d innerBall m driftVal (Cdrift * massA) := by
    have hp (i : Fin 4) := bounded_sum (d := d) (m := m) (O := innerBall)
      (Finset.univ : Finset (Fin 4)) (fun j x => driftM i j x (a j [] x))
      (fun j => c i j * massA) (fun j _ => hEach i j)
    have hq := bounded_sum (d := d) (m := m) (O := innerBall)
      (Finset.univ : Finset (Fin 4)) (fun i => ∑ j : Fin 4, fun x => driftM i j x (a j [] x))
      (fun i => ∑ j : Fin 4, c i j * massA) (fun i _ => hp i)
    have hCeq : ∑ i : Fin 4, ∑ j : Fin 4, c i j * massA = Cdrift * massA := by
      simp only [Cdrift, Finset.sum_mul]
    rw [hCeq] at hq
    exact bounded_ae hq (Eventually.of_forall fun x => by simp only [Finset.sum_apply, driftVal, af])
  run_tac liftM (recordBoundary "SAME_SMOOTH_WEIGHT_AND_RESTRICTED_LOGARITHMIC_DRIFT_JETS")
  have hVal (x : E) : ((lin a + (fun x => w x • quad a x)) + driftVal) x = val x := by
    let g := fun i j => ginv i j x
    let l := linTerm H (fun i => a i [] x) (fun i j => a j [i] x) (u x)
      (fun i => δ d u i x) (fun i => B i x) (fun i j k => Γ i j k x)
    let q := quadTerm H (fun i => a i [] x) (u x)
    let t := fun i j => (drift i x) • H (a j [] x) (u x)
    have he : driftVal x = traceNeg g t := by
      unfold driftVal traceNeg
      simp only [driftM, neg_smul, neg_apply, smul_apply, Finset.sum_neg_distrib, t, g, smul_smul, af]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v : A => (ginv i j x * drift i x) • v)
        (ContinuousLinearMap.flip_apply H (a j [] x) (u x))
    change (traceNeg g l + w x • traceNeg g q) + driftVal x = _
    rw [he, ← traceNeg_smul, ← traceNeg_add, ← traceNeg_add]
    unfold traceNeg val
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, l, q, t, linTerm, quadTerm, af, da]
    abel
  have hp := bounded_add (bounded_add hLin hWeighted) hDriftPacket
  have hv := bounded_ae hp (Eventually.of_forall hVal)
  have hFinal : BoundedJet d innerBall m val (D * (massA + massA^2)) :=
    bounded_mono hv (final_bound Cu Wcount Cdrift massA hCdrift hmassA)
  obtain ⟨out, hW, hzero, hBound⟩ := hFinal
  exact ⟨out, hW, hzero, fun k i hk => hBound (List.ofFn i) (by simpa only [List.length_ofFn] using hk)⟩

run_cmd recordBoundary "SAME_NORMALIZED_CARTAN_ZERO_VALUE_AND_ALL_ORDERED_WEAK_SLOTS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedCartanCorrectionHasAllItsSameWeakJets
