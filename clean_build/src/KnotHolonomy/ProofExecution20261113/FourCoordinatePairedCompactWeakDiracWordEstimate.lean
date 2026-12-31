import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracLocalH1
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracDifferentiatedEquation
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
open scoped ComplexConjugate
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedCompactWeakDiracWordEstimate

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev WordTable := Word → Field
private abbrev Term := (E4 → Operator) × Word
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B584:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4a0ce58a0ea3_B584_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B584" then
    IO.FS.withFile "B584_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (basis i)

private abbrev WeakDirection (i : Fin 4) (u g : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (g x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (direction i φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (g x) ∂volume4) =
      -(∫ x : E4, inner ℂ (direction i φ x) (u x) ∂volume4)

private abbrev testAdjoint
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator) (φ : Field) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (fun y : E4 => (A i y).adjoint (φ y)) x) +
    (B x).adjoint (φ x)

private abbrev WeakEquation
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator) (u f : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (f x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (testAdjoint A B φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (f x) ∂volume4) =
      ∫ x : E4, inner ℂ (testAdjoint A B φ x) (u x) ∂volume4

private abbrev SupportedLp (K : Set E4) (u : Field) : Prop :=
  MemLp u 2 volume4 ∧ Function.support u ⊆ K

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem direction_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : HasCompactSupport f) : HasCompactSupport (direction i f) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis i)

private theorem zero_off {K : Set E4} {u : Field} (hu : Function.support u ⊆ K)
    {x : E4} (hx : x ∉ K) : u x = 0 := by
  by_contra h
  exact hx (hu h)

private theorem supported_add {K : Set E4} {u v : Field}
    (hu : SupportedLp K u) (hv : SupportedLp K v) : SupportedLp K (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  intro x hx
  by_contra hxK
  exact hx (by simp only [Pi.add_apply, zero_off hu.2 hxK, zero_off hv.2 hxK, add_zero])

private theorem supported_apply {K : Set E4} {u : Field} (hu : SupportedLp K u)
    {a : E4 → Operator} (ha : ContDiff ℝ ∞ a) (haC : HasCompactSupport a) :
    SupportedLp K (fun x => a x (u x)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
    have hApply : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hMeas : AEStronglyMeasurable (fun x : E4 => a x (u x)) volume4 :=
      hApply.comp_aestronglyMeasurable
        (ha.continuous.aestronglyMeasurable.prodMk hu.1.aestronglyMeasurable)
    apply hu.1.of_le_mul (c := M) hMeas
    exact Eventually.of_forall fun x =>
      ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  · intro x hx
    by_contra hxK
    apply hx
    change a x (u x) = 0
    rw [zero_off hu.2 hxK, map_zero]

private theorem l2_inner {u g : Field} (hu : MemLp u 2 volume4) (hg : MemLp g 2 volume4) :
    Integrable (fun x : E4 => inner ℂ (u x) (g x)) volume4 := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hg.toLp g)).congr
  filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℂ ((hu.toLp u) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem reverse_weak_test (i : Fin 4) {u g : Field}
    (hu : MemLp u 2 volume4) (hg : MemLp g 2 volume4)
    (h : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : E4, inner ℂ (g x) (φ x) ∂volume4) =
        -(∫ x : E4, inner ℂ (u x) (direction i φ x) ∂volume4)) :
    WeakDirection i u g := by
  intro φ hφ hφC
  have hφLp : MemLp φ 2 volume4 := hφ.continuous.memLp_of_hasCompactSupport hφC
  have hdφLp : MemLp (direction i φ) 2 volume4 :=
    (direction_smooth i hφ).continuous.memLp_of_hasCompactSupport (direction_compact i hφC)
  refine ⟨l2_inner hφLp hg, l2_inner hdφLp hu, ?_⟩
  have heq := congrArg (starRingEnd ℂ) (h φ hφ hφC)
  rw [map_neg, ← integral_conj, ← integral_conj] at heq
  simpa only [inner_conj_symm] using heq

private theorem weak_zero (i : Fin 4) : WeakDirection i 0 0 := by
  intro φ hφ hφC
  simp

private theorem weak_add (i : Fin 4) {u v g h : Field}
    (hu : WeakDirection i u g) (hv : WeakDirection i v h) : WeakDirection i (u + v) (g + h) := by
  intro φ hφ hφC
  obtain ⟨hgu, huu, heqU⟩ := hu φ hφ hφC
  obtain ⟨hgv, huv, heqV⟩ := hv φ hφ hφC
  simp only [Pi.add_apply, inner_add_right]
  refine ⟨hgu.add hgv, huu.add huv, ?_⟩
  rw [integral_add hgu hgv, integral_add huu huv, heqU, heqV, neg_add]

run_cmd recordBoundary "WEAK_EDGE_AND_L2_OPERATIONS"

private abbrev evaluate (V : WordTable) (terms : List Term) : Field :=
  fun x => (terms.map fun t => t.1 x (V t.2 x)).sum

private abbrev ValidTerms (n : ℕ) (terms : List Term) : Prop :=
  ∀ t ∈ terms, ContDiff ℝ ∞ t.1 ∧ HasCompactSupport t.1 ∧ t.2.length ≤ n

private theorem evaluate_cons (V : WordTable) (t : Term) (ts : List Term) :
    evaluate V (t :: ts) = (fun x => t.1 x (V t.2 x)) + evaluate V ts := rfl

private theorem supported_evaluate {K : Set E4} {V : WordTable} {n : ℕ}
    (hV : ∀ w, w.length ≤ n → SupportedLp K (V w))
    (ts : List Term) (hts : ValidTerms n ts) : SupportedLp K (evaluate V ts) := by
  induction ts with
  | nil =>
    exact ⟨MemLp.zero, by simp [evaluate]⟩
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    rw [evaluate_cons]
    exact supported_add (supported_apply (hV t.2 ht.2.2) ht.1 ht.2.1)
      (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))

private def differentiateTerms (i : Fin 4) : List Term → List Term
  | [] => []
  | t :: ts => (direction i t.1, t.2) :: (t.1, i :: t.2) :: differentiateTerms i ts

private theorem differentiated_terms_valid (i : Fin 4) {n : ℕ} (ts : List Term)
    (hts : ValidTerms n ts) : ValidTerms (n + 1) (differentiateTerms i ts) := by
  induction ts with
  | nil => simp [differentiateTerms, ValidTerms]
  | cons t ts ih =>
    have h := hts t (List.mem_cons_self ..)
    intro s hs
    simp only [differentiateTerms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact ⟨direction_smooth i h.1, direction_compact i h.2.1, h.2.2.trans (Nat.le_succ n)⟩
    · exact ⟨h.1, h.2.1, by simpa only [List.length_cons] using Nat.succ_le_succ h.2.2⟩
    · exact ih (fun z hz => hts z (List.mem_cons_of_mem _ hz)) s hs

private theorem weak_differentiate_terms (i : Fin 4) {n : ℕ} {V : WordTable}
    (hV : ∀ w, w.length ≤ n + 1 → MemLp (V w) 2 volume4)
    (hEdge : ∀ w, w.length ≤ n → WeakDirection i (V w) (V (i :: w)))
    (ts : List Term) (hts : ValidTerms n ts) :
    WeakDirection i (evaluate V ts) (evaluate V (differentiateTerms i ts)) := by
  induction ts with
  | nil => exact weak_zero i
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    have hHead :
        WeakDirection i (fun x => t.1 x (V t.2 x))
          ((fun x => direction i t.1 x (V t.2 x)) + (fun x => t.1 x (V (i :: t.2) x))) :=
      (FourCoordinateWeakDerivativeSupportAndProduct.original_weak_direction_smooth_coefficient_product
        i t.1 (V t.2) (V (i :: t.2)) ht.1 ht.2.1
        (hV t.2 (ht.2.2.trans (Nat.le_succ n)))
        (hV (i :: t.2) (by simpa only [List.length_cons] using Nat.succ_le_succ ht.2.2))
        (hEdge t.2 ht.2.2)).2.2.1
    simpa only [differentiateTerms, evaluate_cons, add_assoc] using
      weak_add i hHead (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))

private abbrev correctionTerms (i : Fin 4) (A : Fin 4 → E4 → Operator)
    (B : E4 → Operator) (w : Word) : List Term :=
  (-direction i B, w) :: List.ofFn fun j : Fin 4 => (-direction i (A j), j :: w)

private theorem correction_terms_valid (i : Fin 4) {A : Fin 4 → E4 → Operator}
    {B : E4 → Operator} (hA : ∀ j, ContDiff ℝ ∞ (A j) ∧ HasCompactSupport (A j))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B) (w : Word) :
    ValidTerms (w.length + 1) (correctionTerms i A B w) := by
  intro t ht
  simp only [correctionTerms, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact ⟨(direction_smooth i hB).neg, (direction_compact i hBC).neg, Nat.le_succ _⟩
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ht
    exact ⟨(direction_smooth i (hA j).1).neg, (direction_compact i (hA j).2).neg,
      by simp only [List.length_cons, le_refl]⟩

private theorem evaluate_correction (i : Fin 4) (A : Fin 4 → E4 → Operator)
    (B : E4 → Operator) (V : WordTable) (w : Word) (x : E4) :
    evaluate V (correctionTerms i A B w) x =
      -(∑ j : Fin 4, direction i (A j) x (V (j :: w) x)) - direction i B x (V w x) := by
  simp only [evaluate, correctionTerms, List.map_cons, List.sum_cons, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, Pi.neg_apply, neg_apply, Finset.sum_neg_distrib]
  abel

run_cmd recordBoundary "FINITE_SOURCE_CERTIFICATES_READY"

private abbrev PairedTable := Bool → WordTable

private abbrev BoundedField (K : Set E4) (u : Field) (R : ℝ) : Prop :=
  ∃ h : MemLp u 2 volume4, Function.support u ⊆ K ∧ ‖h.toLp u‖ ≤ R

private theorem weaken_bound {K : Set E4} {u : Field} {R Q : ℝ}
    (hu : BoundedField K u R) (h : R ≤ Q) : BoundedField K u Q := by
  obtain ⟨hm, hs, hb⟩ := hu
  exact ⟨hm, hs, hb.trans h⟩

private theorem supported_of_bound {K : Set E4} {u : Field} {R : ℝ}
    (hu : BoundedField K u R) : SupportedLp K u := by
  obtain ⟨hm, hs, _⟩ := hu
  exact ⟨hm, hs⟩

private theorem supported_smul (a : ℂ) {K : Set E4} {u : Field}
    (hu : SupportedLp K u) : SupportedLp K (a • u) := by
  refine ⟨hu.1.const_smul a, ?_⟩
  intro x hx
  by_contra hxK
  exact hx (by simp only [Pi.smul_apply, zero_off hu.2 hxK, smul_zero])

private theorem weak_smul (i : Fin 4) (a : ℂ) {u g : Field}
    (hu : WeakDirection i u g) : WeakDirection i (a • u) (a • g) := by
  intro φ hφ hφC
  obtain ⟨hgu, huu, heq⟩ := hu φ hφ hφC
  simp only [Pi.smul_apply, inner_smul_right]
  refine ⟨hgu.const_mul a, huu.const_mul a, ?_⟩
  rw [integral_const_mul, integral_const_mul, heq, mul_neg]

private theorem bounded_add {K : Set E4} {u v : Field} {R Q : ℝ}
    (hu : BoundedField K u R) (hv : BoundedField K v Q) : BoundedField K (u + v) (R + Q) := by
  obtain ⟨hum, hus, hub⟩ := hu
  obtain ⟨hvm, hvs, hvb⟩ := hv
  refine ⟨hum.add hvm, (supported_add ⟨hum,hus⟩ ⟨hvm,hvs⟩).2, ?_⟩
  rw [MemLp.toLp_add hum hvm]
  exact (norm_add_le _ _).trans (add_le_add hub hvb)

private theorem bounded_smul (a : ℂ) {K : Set E4} {u : Field} {R : ℝ}
    (hu : BoundedField K u R) : BoundedField K (a • u) (‖a‖ * R) := by
  obtain ⟨hm, hs, hb⟩ := hu
  refine ⟨hm.const_smul a, (supported_smul a ⟨hm,hs⟩).2, ?_⟩
  rw [MemLp.toLp_const_smul a hm, norm_smul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

private def coefficientBound (a : E4 → Operator) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : E4, ‖a x‖ ≤ c then Classical.choose h else 0

private theorem coefficientBound_nonneg (a : E4 → Operator) : 0 ≤ coefficientBound a := by
  classical
  unfold coefficientBound
  split
  next h => exact (Classical.choose_spec h).1
  next _ => exact le_rfl

private theorem coefficientBound_ge {a : E4 → Operator}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (x : E4) : ‖a x‖ ≤ coefficientBound a := by
  classical
  obtain ⟨c, h⟩ := hc.exists_bound_of_continuous ha.continuous
  have hExist : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : E4, ‖a x‖ ≤ c :=
    ⟨c, (norm_nonneg _).trans (h 0), h⟩
  simpa only [coefficientBound, dite_eq_left hExist] using (Classical.choose_spec hExist).2 x

private theorem bounded_apply {K : Set E4} {u : Field} {R : ℝ} {a : E4 → Operator}
    (hu : BoundedField K u R) (ha : ContDiff ℝ ∞ a) (haC : HasCompactSupport a) :
    BoundedField K (fun x => a x (u x)) (coefficientBound a * R) := by
  obtain ⟨hm, hs, hb⟩ := hu
  let v : Field := fun x => a x (u x)
  have hv : SupportedLp K v := supported_apply ⟨hm, hs⟩ ha haC
  refine ⟨hv.1, hv.2, ?_⟩
  have hPair : ‖hv.1.toLp v‖ ≤ coefficientBound a * ‖hm.toLp u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv.1.coeFn_toLp, hm.coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact ((a x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (coefficientBound_ge ha haC x) (norm_nonneg _))
  exact hPair.trans (mul_le_mul_of_nonneg_left hb (coefficientBound_nonneg a))

private def listCost : List Term → ℝ
  | [] => 0
  | t :: ts => coefficientBound t.1 + listCost ts

private theorem listCost_nonneg (ts : List Term) : 0 ≤ listCost ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (coefficientBound_nonneg t.1) ih

private theorem bounded_evaluate {K : Set E4} {V : WordTable} {R : ℝ} {n : ℕ}
    (hV : ∀ w, w.length ≤ n → BoundedField K (V w) R) (ts : List Term) (hts : ValidTerms n ts) :
    BoundedField K (evaluate V ts) (listCost ts * R) := by
  induction ts with
  | nil =>
    change BoundedField K (0 : Field) (0 * R)
    exact ⟨MemLp.zero, by simp, by simp⟩
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    rw [evaluate_cons, listCost, add_mul]
    exact bounded_add (bounded_apply (hV t.2 ht.2.2) ht.1 ht.2.1)
      (ih fun z hz => hts z (List.mem_cons_of_mem _ hz))

private def equationTerms (A : Fin 4 → E4 → Operator) (B : E4 → Operator) : Word → List Term
  | [] => []
  | i :: w => differentiateTerms i (equationTerms A B w) ++ correctionTerms i A B w

private theorem valid_equationTerms {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B) (w : Word) :
    ValidTerms w.length (equationTerms A B w) := by
  induction w with
  | nil => simp [equationTerms, ValidTerms]
  | cons i w ih =>
    intro t ht
    rw [equationTerms] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact differentiated_terms_valid i _ ih t ht
    · exact correction_terms_valid i hA hB hBC w t ht

private def wordsThrough : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i : Fin 4 => (wordsThrough n).image (List.cons i))

private theorem mem_wordsThrough (n : ℕ) (w : Word) :
    w ∈ wordsThrough n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [wordsThrough, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons i w =>
      constructor
      · intro hw
        rw [wordsThrough, Finset.mem_insert] at hw
        rcases hw with h | h
        · cases h
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h
          obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.1 hj
          have hlen := congrArg List.length hzEq
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have h := (ih z).1 hz
          simpa only [List.length_cons, ← hlen] using Nat.succ_le_succ h
      · intro hw
        rw [wordsThrough]
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
        exact Finset.mem_image.2 ⟨w, (ih w).2 (Nat.le_of_succ_le_succ hw), rfl⟩

private def allCost (r : ℕ) (A : Bool → Fin 4 → E4 → Operator)
    (B : Bool → E4 → Operator) : ℝ :=
  ∑ s : Bool, ∑ w ∈ wordsThrough r, listCost (equationTerms (A s) (B s) w)

private theorem allCost_nonneg (r : ℕ) (A : Bool → Fin 4 → E4 → Operator)
    (B : Bool → E4 → Operator) : 0 ≤ allCost r A B :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun w _ => listCost_nonneg (equationTerms (A s) (B s) w)

private theorem allCost_ge (r : ℕ) (A : Bool → Fin 4 → E4 → Operator)
    (B : Bool → E4 → Operator) (s : Bool) (w : Word) (hw : w.length ≤ r) :
    listCost (equationTerms (A s) (B s) w) ≤ allCost r A B := by
  calc
    _ ≤ ∑ z ∈ wordsThrough r, listCost (equationTerms (A s) (B s) z) :=
      Finset.single_le_sum (fun z _ => listCost_nonneg (equationTerms (A s) (B s) z))
        ((mem_wordsThrough r w).2 hw)
    _ ≤ _ := Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg fun z _ => listCost_nonneg (equationTerms (A t) (B t) z))
      (Finset.mem_univ s)

run_cmd recordBoundary "UNIFORM_FIXED_COEFFICIENT_BUDGET_READY"


private abbrev pairedSource (lam : ℝ) (V Fword : PairedTable) (s : Bool) (w : Word)
    (ts : List Term) : Field :=
  ((lam : ℂ) • V (Bool.not s) w + Fword s w) + evaluate (V s) ts

private theorem transfer_equation {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {lam : ℝ} {V V' Fword : PairedTable} {s : Bool} {w : Word} {ts : List Term}
    (hts : ValidTerms w.length ts) (hkeep : ∀ t z, z.length ≤ w.length → V' t z = V t z)
    (hEq : WeakEquation A B (V s w) (pairedSource lam V Fword s w ts)) :
    WeakEquation A B (V' s w) (pairedSource lam V' Fword s w ts) := by
  have heval : evaluate (V' s) ts = evaluate (V s) ts := by
    funext x
    apply congrArg List.sum
    exact List.map_congr_left (fun t ht => by rw [hkeep s t.2 (hts t ht).2.2])
  unfold pairedSource at *
  rw [hkeep s w le_rfl, hkeep (Bool.not s) w le_rfl, heval]
  exact hEq

private theorem next_equation {K : Set E4} {A : Fin 4 → E4 → Operator}
    {B : E4 → Operator} {V Fword : PairedTable} {lam : ℝ} {s : Bool}
    (hA : ∀ j, ContDiff ℝ ∞ (A j) ∧ HasCompactSupport (A j))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B)
    (w : Word) (i : Fin 4)
    (hV : ∀ t z, z.length ≤ w.length + 1 → SupportedLp K (V t z))
    (hEdges : ∀ t z j, z.length ≤ w.length → WeakDirection j (V t z) (V t (j :: z)))
    (hF : ∀ z, z.length ≤ w.length + 1 → SupportedLp K (Fword s z))
    (hFEdges : ∀ j, WeakDirection j (Fword s w) (Fword s (j :: w)))
    (hEq : WeakEquation A B (V s w) (pairedSource lam V Fword s w (equationTerms A B w))) :
    WeakEquation A B (V s (i :: w))
      (pairedSource lam V Fword s (i :: w) (equationTerms A B (i :: w))) := by
  let ts := equationTerms A B w
  have hts : ValidTerms w.length ts := valid_equationTerms hA hB hBC w
  let g : Fin 4 → Field := fun j => V s (j :: w)
  let h : Fin 4 → Field := fun j => pairedSource lam V Fword s (j :: w) (differentiateTerms j ts)
  have hMem (z : Word) (hz : z.length ≤ w.length + 1) : MemLp (V s z) 2 volume4 :=
    (hV s z hz).1
  have hTerms (j : Fin 4) : ValidTerms (w.length + 1) (differentiateTerms j ts) :=
    differentiated_terms_valid j ts hts
  have hData (j : Fin 4) : MemLp (g j) 2 volume4 ∧ MemLp (h j) 2 volume4 := by
    have hj : (j :: w).length ≤ w.length + 1 := by simp
    have hSpectral := supported_smul (lam : ℂ) (hV (Bool.not s) (j :: w) hj)
    have hCoeff := supported_evaluate (hV s) (differentiateTerms j ts) (hTerms j)
    exact ⟨hMem (j :: w) hj, (supported_add (supported_add hSpectral (hF (j :: w) hj)) hCoeff).1⟩
  have hWeak (j : Fin 4) :
      WeakDirection j (V s w) (g j) ∧
        WeakDirection j (pairedSource lam V Fword s w ts) (h j) :=
    ⟨hEdges s w j le_rfl,
      weak_add j (weak_add j (weak_smul j (lam : ℂ) (hEdges (Bool.not s) w j le_rfl))
        (hFEdges j))
        (weak_differentiate_terms j hMem (fun z hz => hEdges s z j hz) ts hts)⟩
  have hSource : SupportedLp K (pairedSource lam V Fword s w ts) :=
    supported_add
      (supported_add (supported_smul (lam : ℂ) (hV (Bool.not s) w (Nat.le_succ _)))
        (hF w (Nat.le_succ _)))
      (supported_evaluate (fun z hz => hV s z (hz.trans (Nat.le_succ _))) ts hts)
  have hNext :=
    (FourCoordinateWeakDiracDifferentiatedEquation.original_four_coordinate_weak_dirac_directional_commutator
      A B hA hB hBC (V s w) (pairedSource lam V Fword s w ts) g h
      (hMem w (Nat.le_succ _)) hSource.1 hData hWeak hEq i).2.1
  have hRhs :
      pairedSource lam V Fword s (i :: w) (differentiateTerms i ts ++ correctionTerms i A B w) =
        (fun x => h i x - (∑ j : Fin 4, direction i (A j) x (g j x)) - direction i B x (V s w x)) := by
    funext x
    have hEval :
        evaluate (V s) (differentiateTerms i ts ++ correctionTerms i A B w) x =
          evaluate (V s) (differentiateTerms i ts) x + evaluate (V s) (correctionTerms i A B w) x := by
      simp only [evaluate, List.map_append, List.sum_append]
    simp only [pairedSource, Pi.add_apply, hEval, evaluate_correction, h, g]
    abel
  change WeakEquation A B (V s (i :: w))
    (pairedSource lam V Fword s (i :: w) (differentiateTerms i ts ++ correctionTerms i A B w))
  rw [hRhs]
  exact hNext

private theorem bounded_source {K : Set E4} {V Fword : PairedTable} {lam R D : ℝ}
    {s : Bool} {w : Word} {ts : List Term} (hts : ValidTerms w.length ts)
    (hV : ∀ t z, z.length ≤ w.length → BoundedField K (V t z) R)
    (hF : BoundedField K (Fword s w) R) (hR : 0 ≤ R) (hCost : listCost ts ≤ D) :
    BoundedField K (pairedSource lam V Fword s w ts) ((|lam| + 1 + D) * R) := by
  have hSp := bounded_smul (lam : ℂ) (hV (Bool.not s) w le_rfl)
  have hSum := bounded_add (bounded_add hSp hF) (bounded_evaluate (hV s) ts hts)
  apply weaken_bound hSum
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = (|lam| + 1 + listCost ts) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCost]) hR

private abbrev Gain (K : Set E4) (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (τ M : ℝ) : Prop :=
  ∀ (u f : Field) (R G : ℝ), BoundedField K u R → BoundedField K f G →
    WeakEquation A B u f → ∀ i : Fin 4, ∃ g : Field,
      BoundedField K g (τ⁻¹ * (G + M * R)) ∧ WeakDirection i u g

private theorem gain_one {K U : Set E4} {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {A₀ : Fin 4 → Operator} {ell M : ℝ} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B) (hEll : 0 < ell) (hM : 0 ≤ M)
    (hSymbol : ∀ (ξ : E4) (z : Coordinates),
      ell * (∑ i : Fin 4, (ξ i)^2) * ‖z‖^2 ≤ ‖∑ i : Fin 4, ξ i • A₀ i z‖^2)
    (hClose : ∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖^2) ≤ ell / 4)
    (hBnorm : ∀ x : E4, x ∈ U → ‖B x‖ ≤ M) :
    Gain K A B (Real.sqrt ell / 2) M := by
  intro u f R G hu hf hEq i
  obtain ⟨huM, huS, huN⟩ := hu
  obtain ⟨hfM, hfS, hfN⟩ := hf
  obtain ⟨w, hTest, _, hEstimate⟩ :=
    FourCoordinateWeakDiracLocalH1.original_weak_dirac_compact_local_h1
      A B hA hB hBC U hU A₀ ell M hEll hM hSymbol hClose hBnorm
      K u f hK hKU huS hfS huM hfM hEq
  have hw : MemLp (fun x => w i x) 2 volume4 := Lp.memLp (w i)
  have hwd : WeakDirection i u (fun x => w i x) :=
    reverse_weak_test i huM hw (fun φ hφ hφC => (hTest i φ hφ hφC).2.2)
  obtain ⟨g, _, hgAE, hgM, hgS, hgWeak⟩ :=
    FourCoordinateWeakDerivativeSupportAndProduct.original_weak_direction_representative_support_and_unique.1
      i K u (fun x => w i x) hK.isClosed huS huM hw hwd
  have hG : hgM.toLp g = w i := Lp.ext (hgM.coeFn_toLp.trans hgAE)
  have hs : ‖w i‖^2 ≤ ∑ j : Fin 4, ‖w j‖^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
  have hRoot : ‖w i‖ ≤ Real.sqrt (∑ j : Fin 4, ‖w j‖^2) := by
    simpa only [Real.sqrt_sq (norm_nonneg (w i))] using Real.sqrt_le_sqrt hs
  have hτ : 0 < Real.sqrt ell / 2 := div_pos (Real.sqrt_pos.mpr hEll) (by norm_num)
  refine ⟨g, ⟨hgM, hgS, ?_⟩, hgWeak⟩
  rw [hG, mul_comm ((Real.sqrt ell / 2)⁻¹), ← div_eq_mul_inv]
  apply (le_div_iff₀ hτ).2
  calc
    ‖w i‖ * (Real.sqrt ell / 2) = (Real.sqrt ell / 2) * ‖w i‖ := mul_comm _ _
    _ ≤ (Real.sqrt ell / 2) * Real.sqrt (∑ j : Fin 4, ‖w j‖^2) :=
      mul_le_mul_of_nonneg_left hRoot hτ.le
    _ ≤ ‖hfM.toLp f‖ + M * ‖huM.toLp u‖ := hEstimate
    _ ≤ G + M * R := add_le_add hfN (mul_le_mul_of_nonneg_left huN hM)

run_cmd recordBoundary "SAME_RANK_FOUR_COUPLED_SOURCE_AND_GAIN_READY"

private theorem extend_pair {K : Set E4} {A : Bool → Fin 4 → E4 → Operator}
    {B : Bool → E4 → Operator} {lam D R Q : ℝ} {n : ℕ} {V Fword : PairedTable}
    (hV : ∀ s w, w.length ≤ n → BoundedField K (V s w) R)
    (hEdges : ∀ s w i, w.length < n → WeakDirection i (V s w) (V s (i :: w)))
    (hF : ∀ s w, w.length ≤ n → BoundedField K (Fword s w) R)
    (hEq : ∀ s w, w.length ≤ n →
      WeakEquation (A s) (B s) (V s w) (pairedSource lam V Fword s w (equationTerms (A s) (B s) w)))
    (hValid : ∀ s w, ValidTerms w.length (equationTerms (A s) (B s) w))
    (hCost : ∀ s w, w.length ≤ n → listCost (equationTerms (A s) (B s) w) ≤ D)
    (hR : 0 ≤ R) (hRQ : R ≤ Q)
    (hLift : ∀ (s : Bool) (u f : Field), BoundedField K u R →
      BoundedField K f ((|lam| + 1 + D) * R) → WeakEquation (A s) (B s) u f →
      ∀ i : Fin 4, ∃ g : Field, BoundedField K g Q ∧ WeakDirection i u g) :
    ∃ V' : PairedTable, (∀ s w, w.length ≤ n → V' s w = V s w) ∧
      (∀ s w, w.length ≤ n + 1 → BoundedField K (V' s w) Q) ∧
      (∀ s w i, w.length ≤ n → WeakDirection i (V' s w) (V' s (i :: w))) := by
  classical
  have hex (s : Bool) (w : Word) (hw : w.length = n) (i : Fin 4) :
      ∃ g : Field, BoundedField K g Q ∧ WeakDirection i (V s w) g := by
    have hle := hw.le
    let ts := equationTerms (A s) (B s) w
    have hSrc : BoundedField K (pairedSource lam V Fword s w ts) ((|lam| + 1 + D) * R) :=
      bounded_source (hValid s w) (fun t z hz => hV t z (hz.trans hle)) (hF s w hle) hR (hCost s w hle)
    exact hLift s (V s w) (pairedSource lam V Fword s w ts) (hV s w hle) hSrc (hEq s w hle) i
  let next (s : Bool) (w : Word) (hw : w.length = n) (i : Fin 4) : Field :=
    Classical.choose (hex s w hw i)
  have hnext (s : Bool) (w : Word) (hw : w.length = n) (i : Fin 4) :
      BoundedField K (next s w hw i) Q ∧ WeakDirection i (V s w) (next s w hw i) :=
    Classical.choose_spec (hex s w hw i)
  let V' : PairedTable := fun s w => match w with
    | [] => V s []
    | i :: z => if hz : z.length = n then next s z hz i else V s (i :: z)
  have hkeep (s : Bool) (w : Word) (hw : w.length ≤ n) : V' s w = V s w := by
    cases w with
    | nil => rfl
    | cons i z =>
      have hz : z.length ≠ n := by simp only [List.length_cons] at hw; omega
      simp only [V', dite_eq_right hz]
  have hread (s : Bool) (z : Word) (hz : z.length = n) (i : Fin 4) : V' s (i :: z) = next s z hz i := by
    simp only [V', dite_eq_left hz]
  refine ⟨V', hkeep, ?_, ?_⟩
  · intro s w hw
    by_cases hold : w.length ≤ n
    · rw [hkeep s w hold]
      exact weaken_bound (hV s w hold) hRQ
    · cases w with
      | nil => simp only [List.length_nil, Nat.zero_le, not_true_eq_false] at hold
      | cons i z =>
        simp only [List.length_cons] at hw hold
        have hz : z.length = n := by omega
        rw [hread s z hz i]
        exact (hnext s z hz i).1
  · intro s w i hw
    rw [hkeep s w hw]
    by_cases heq : w.length = n
    · rw [hread s w heq i]
      exact (hnext s w heq i).2
    · have hs : (i :: w).length ≤ n := by simp only [List.length_cons]; omega
      rw [hkeep s (i :: w) hs]
      exact hEdges s w i (by omega)

run_cmd recordBoundary "SIMULTANEOUS_SUPPORTED_WORD_EXTENSION_READY"


private theorem paired_table_estimate {K : Set E4} {A : Bool → Fin 4 → E4 → Operator}
    {B : Bool → E4 → Operator} {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hA : ∀ s i, ContDiff ℝ ∞ (A s i) ∧ HasCompactSupport (A s i))
    (hB : ∀ s, ContDiff ℝ ∞ (B s) ∧ HasCompactSupport (B s))
    (hGain : ∀ s, Gain K (A s) (B s) τ M) (r : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ (lam L : ℝ) (v : Bool → Field) (Fword : PairedTable),
        0 ≤ L →
        (∀ s, BoundedField K (v s) L) →
        (∀ s w, w.length ≤ r → BoundedField K (Fword s w) L) →
        (∀ s w i, w.length < r → WeakDirection i (Fword s w) (Fword s (i :: w))) →
        (∀ s, WeakEquation (A s) (B s) (v s)
          (fun x : E4 => (lam : ℂ) • v (Bool.not s) x + Fword s [] x)) →
        ∃ V : PairedTable, (∀ s, V s [] = v s) ∧
          (∀ s w, w.length ≤ r + 1 →
            BoundedField K (V s w) ((C₀ * (1 + |lam|)^(r+1)) * L)) ∧
          (∀ s w i, w.length ≤ r → WeakDirection i (V s w) (V s (i :: w))) := by
  let D := allCost r A B
  have hD : 0 ≤ D := allCost_nonneg r A B
  let S : ℝ := max 1 (τ⁻¹ * (1+D+M))
  have hS : 1 ≤ S := le_max_left _ _
  refine ⟨S^(r+1), one_le_pow₀ hS, ?_⟩
  intro lam L v Fword hL hv hF hFE hBase
  let q : ℝ := S * (1 + |lam|)
  have hT : 1 ≤ 1 + |lam| := le_add_of_nonneg_right (abs_nonneg _)
  have hq : 1 ≤ q := by
    have hS₀ : 0 ≤ S := (by norm_num : (0 : ℝ) ≤ 1).trans hS
    calc
      1 ≤ S := hS
      _ = S * 1 := (mul_one S).symm
      _ ≤ q := mul_le_mul_of_nonneg_left hT hS₀
  let R (n : ℕ) : ℝ := q^n * L
  have hR (n : ℕ) : 0 ≤ R n := mul_nonneg (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hq) n) hL
  have hLle (n : ℕ) : L ≤ R n := le_mul_of_one_le_left hL (one_le_pow₀ hq)
  have hRnext (n : ℕ) : R (n+1) = q * R n := by
    simp only [R, pow_succ']
    ring
  have hGrowth (n : ℕ) : R n ≤ R (n+1) := by
    rw [hRnext]
    exact le_mul_of_one_le_left (hR n) hq
  have hLift (n : ℕ) (s : Bool) (u f : Field) (hu : BoundedField K u (R n))
      (hf : BoundedField K f ((|lam| + 1 + D) * R n))
      (heq : WeakEquation (A s) (B s) u f) (i : Fin 4) :
      ∃ g : Field, BoundedField K g (R (n+1)) ∧ WeakDirection i u g := by
    obtain ⟨g, hg, hwd⟩ := hGain s u f (R n) ((|lam| + 1 + D) * R n) hu hf heq i
    refine ⟨g, weaken_bound hg ?_, hwd⟩
    have hScalar : |lam| + 1 + D + M ≤ (1+D+M) * (1+|lam|) := by
      nlinarith only [mul_nonneg (add_nonneg hD hM) (abs_nonneg lam)]
    have hSum : (|lam| + 1 + D) * R n + M * R n ≤ ((1+D+M) * (1+|lam|)) * R n :=
      calc
        _ = (|lam| + 1 + D + M) * R n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hScalar (hR n)
    calc
      _ ≤ τ⁻¹ * (((1+D+M) * (1+|lam|)) * R n) :=
        mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hτ.le)
      _ = (τ⁻¹ * (1+D+M)) * (1+|lam|) * R n := by ring
      _ ≤ q * R n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 (τ⁻¹ * (1+D+M))) (by positivity)) (hR n)
      _ = R (n+1) := (hRnext n).symm
  have hValid (s : Bool) (w : Word) : ValidTerms w.length (equationTerms (A s) (B s) w) :=
    valid_equationTerms (hA s) (hB s).1 (hB s).2 w
  have extend_at (n : ℕ) (hn : n ≤ r) {V : PairedTable}
      (hV : ∀ s w, w.length ≤ n → BoundedField K (V s w) (R n))
      (hEdges : ∀ s w i, w.length < n → WeakDirection i (V s w) (V s (i :: w)))
      (hEq : ∀ s w, w.length ≤ n → WeakEquation (A s) (B s) (V s w)
        (pairedSource lam V Fword s w (equationTerms (A s) (B s) w))) :
      ∃ V' : PairedTable, (∀ s w, w.length ≤ n → V' s w = V s w) ∧
        (∀ s w, w.length ≤ n + 1 → BoundedField K (V' s w) (R (n+1))) ∧
        (∀ s w i, w.length ≤ n → WeakDirection i (V' s w) (V' s (i :: w))) :=
    extend_pair hV hEdges (fun s w hw => weaken_bound (hF s w (hw.trans hn)) (hLle n))
      hEq hValid (fun s w hw => allCost_ge r A B s w (hw.trans hn))
      (hR n) (hGrowth n) (hLift n)
  have build (n : ℕ) (hn : n ≤ r) :
      ∃ V : PairedTable, (∀ s, V s [] = v s) ∧
        (∀ s w, w.length ≤ n → BoundedField K (V s w) (R n)) ∧
        (∀ s w i, w.length < n → WeakDirection i (V s w) (V s (i :: w))) ∧
        (∀ s w, w.length ≤ n → WeakEquation (A s) (B s) (V s w)
          (pairedSource lam V Fword s w (equationTerms (A s) (B s) w))) := by
    induction n with
    | zero =>
      let V : PairedTable := fun s _ => v s
      refine ⟨V, fun _ => rfl, fun s _ _ => ?_, ?_, ?_⟩
      · exact weaken_bound (hv s) (hLle 0)
      · intro s w i hw
        exact (Nat.not_lt_zero _ hw).elim
      · intro s w hw
        have hw0 : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.mp hw)
        subst w
        have hSrc : pairedSource lam V Fword s [] (equationTerms (A s) (B s) []) =
            fun x : E4 => (lam : ℂ) • v (Bool.not s) x + Fword s [] x := by
          funext x
          simp [pairedSource, equationTerms, evaluate, V]
        rw [hSrc]
        exact hBase s
    | succ n ih =>
      have hnr : n ≤ r := (Nat.le_succ n).trans hn
      obtain ⟨V, hzero, hV, hEdges, hEq⟩ := ih hnr
      obtain ⟨V', hkeep, hV', hEdges'⟩ := extend_at n hnr hV hEdges hEq
      have hTransferred (s : Bool) (w : Word) (hw : w.length ≤ n) :
          WeakEquation (A s) (B s) (V' s w)
            (pairedSource lam V' Fword s w (equationTerms (A s) (B s) w)) :=
        transfer_equation (hValid s w) (fun t z hz => hkeep t z (hz.trans hw)) (hEq s w hw)
      refine ⟨V', fun s => (hkeep s [] (Nat.zero_le n)).trans (hzero s), hV', ?_, ?_⟩
      · intro s w i hw
        exact hEdges' s w i (by omega)
      · intro s w hw
        by_cases hold : w.length ≤ n
        · exact hTransferred s w hold
        · cases w with
          | nil => simp only [List.length_nil, Nat.zero_le, not_true_eq_false] at hold
          | cons i z =>
            simp only [List.length_cons] at hw hold
            have hz : z.length = n := by omega
            exact next_equation (K := K) (s := s) (hA s) (hB s).1 (hB s).2 z i
              (fun t w' hw' => supported_of_bound (hV' t w' (by omega)))
              (fun t w' j hw' => hEdges' t w' j (hw'.trans hz.le))
              (fun w' hw' => supported_of_bound (hF s w' (hw'.trans (by omega))))
              (fun j => hFE s z j (by omega))
              (hTransferred s z hz.le)
  obtain ⟨V, hzero, hV, hEdges, hEq⟩ := build r le_rfl
  obtain ⟨V', hkeep, hV', hEdges'⟩ := extend_at r le_rfl hV hEdges hEq
  refine ⟨V', fun s => (hkeep s [] (Nat.zero_le r)).trans (hzero s), ?_, hEdges'⟩
  intro s w hw
  simpa only [R, q, mul_pow] using hV' s w hw

run_cmd recordBoundary "UNIFORM_SIMULTANEOUS_ORDER_INDUCTION_READY"

theorem original_paired_compact_weak_dirac_words_have_uniform_spectral_bounds :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let F := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let WD := fun (i : Fin 4) (u v : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
  let adj := fun (A : Fin 4 → E4 → F) (B : E4 → F) (φ : E4 → C) (x : E4) =>
    -(∑ i : Fin 4, d (fun y : E4 => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x);
  let Eqn := fun (A : Fin 4 → E4 → F) (B : E4 → F) (u f : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (f x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (adj A B φ x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (f x) ∂μ) =
        ∫ x : E4, inner ℂ (adj A B φ x) (u x) ∂μ;
  let Word := List (Fin 4);
  let Field := E4 → C;
  ∀ (A : Bool → Fin 4 → E4 → F) (B : Bool → E4 → F),
    (∀ s : Bool, ∀ i : Fin 4, ContDiff ℝ ∞ (A s i) ∧ HasCompactSupport (A s i)) →
    (∀ s : Bool, ContDiff ℝ ∞ (B s) ∧ HasCompactSupport (B s)) →
    ∀ (U : Set E4), IsOpen U →
    ∀ (A₀ : Bool → Fin 4 → F) (ellipticity M : ℝ),
      0 < ellipticity → 0 ≤ M →
      (∀ (s : Bool) (ξ : E4) (z : C),
        ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
          ‖∑ i : Fin 4, ξ i • A₀ s i z‖ ^ 2) →
      (∀ (s : Bool) (x : E4), x ∈ U → (∑ i : Fin 4, ‖A s i x - A₀ s i‖ ^ 2) ≤ ellipticity / 4) →
      (∀ (s : Bool) (x : E4), x ∈ U → ‖B s x‖ ≤ M) →
      ∀ (K : Set E4), IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
        ∀ (lam L : ℝ) (v : Bool → Field) (Fword : Bool → Word → Field),
          0 ≤ L →
          (∀ s : Bool, ∃ hv : MemLp (v s) 2 μ,
            Function.support (v s) ⊆ K ∧ ‖hv.toLp (v s)‖ ≤ L) →
          (∀ (s : Bool) (w : Word), w.length ≤ r →
            ∃ hf : MemLp (Fword s w) 2 μ, Function.support (Fword s w) ⊆ K ∧ ‖hf.toLp (Fword s w)‖ ≤ L) →
          (∀ (s : Bool) (w : Word) (i : Fin 4), w.length < r →
            WD i (Fword s w) (Fword s (i :: w))) →
          (∀ s : Bool, Eqn (A s) (B s) (v s)
            (fun x : E4 => (lam : ℂ) • v (Bool.not s) x + Fword s [] x)) →
          ∃ Vword : Bool → Word → Field,
            (∀ s : Bool, Vword s [] = v s) ∧
            (∀ (s : Bool) (w : Word), w.length ≤ r + 1 →
              ∃ hv : MemLp (Vword s w) 2 μ,
                Function.support (Vword s w) ⊆ K ∧
                ‖hv.toLp (Vword s w)‖ ≤ (C₀ * (1 + |lam|) ^ (r + 1)) * L) ∧
            (∀ (s : Bool) (w : Word) (i : Fin 4), w.length ≤ r →
              WD i (Vword s w) (Vword s (i :: w))) := by

  dsimp only
  intro A B hA hB U hU A₀ ell M hEll hM hSymbol hClose hBnorm K hK hKU r
  have hτ : 0 < Real.sqrt ell / 2 := div_pos (Real.sqrt_pos.mpr hEll) (by norm_num)
  have hGain (s : Bool) : Gain K (A s) (B s) (Real.sqrt ell / 2) M :=
    gain_one hK hKU hU (hA s) (hB s).1 (hB s).2 hEll hM (hSymbol s) (hClose s) (hBnorm s)
  exact paired_table_estimate hτ hM hA hB hGain r

run_cmd recordBoundary "ORIGINAL_PAIRED_WORD_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedCompactWeakDiracWordEstimate
