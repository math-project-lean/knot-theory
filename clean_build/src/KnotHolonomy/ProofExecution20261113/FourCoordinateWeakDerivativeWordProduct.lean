import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeWordProduct

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev WordTable := Word → Field
private abbrev Term := (E4 → Operator) × Word
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B419:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7886f765359b_B419_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B419" then
    IO.FS.withFile "B419_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev SupportedLp (K : Set E4) (u : Field) : Prop :=
  MemLp u 2 volume4 ∧ Function.support u ⊆ K

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (hf.fderiv_right (by simp))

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


private theorem direction_tsupport (i : Fin 4) (a : E4 → Operator) :
    tsupport (direction i a) ⊆ tsupport a := by
  apply closure_minimal ?_ (isClosed_tsupport a)
  intro x hx
  by_contra hxOut
  apply hx
  simp only [direction, fderiv_of_notMem_tsupport ℝ hxOut, zero_apply]

private theorem supported_apply {K : Set E4} (hK : IsCompact K) {u : Field}
    (hu : MemLp u 2 volume4) {a : E4 → Operator} (ha : ContDiff ℝ ∞ a)
    (haS : tsupport a ⊆ K) : SupportedLp K (fun x => a x (u x)) := by
  have haC : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport a) haS
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
    have hApply : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hMeas : AEStronglyMeasurable (fun x : E4 => a x (u x)) volume4 :=
      hApply.comp_aestronglyMeasurable
        (ha.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
    apply hu.of_le_mul (c := M) hMeas
    exact Eventually.of_forall fun x =>
      ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  · intro x hx
    by_contra hxK
    have ha0 : a x = 0 := by
      by_contra h
      exact hxK (haS (subset_closure h))
    apply hx
    change a x (u x) = 0
    rw [ha0, zero_apply]

run_cmd recordBoundary "COMPACT_COEFFICIENT_SUPPORT_READY"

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

private abbrev evaluate (V : WordTable) (terms : List Term) : Field :=
  fun x => (terms.map fun t => t.1 x (V t.2 x)).sum

private abbrev ValidTerms (K : Set E4) (n : ℕ) (terms : List Term) : Prop :=
  ∀ t ∈ terms, ContDiff ℝ ∞ t.1 ∧ tsupport t.1 ⊆ K ∧ t.2.length ≤ n

private theorem evaluate_cons (V : WordTable) (t : Term) (ts : List Term) :
    evaluate V (t :: ts) = (fun x => t.1 x (V t.2 x)) + evaluate V ts := rfl

private theorem supported_evaluate {K : Set E4} {V : WordTable} {n : ℕ}
    (hK : IsCompact K) (hV : ∀ w, w.length ≤ n → MemLp (V w) 2 volume4)
    (ts : List Term) (hts : ValidTerms K n ts) : SupportedLp K (evaluate V ts) := by
  induction ts with
  | nil =>
    exact ⟨MemLp.zero, by simp [evaluate]⟩
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    rw [evaluate_cons]
    exact supported_add (supported_apply hK (hV t.2 ht.2.2) ht.1 ht.2.1)
      (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))

private def differentiateTerms (i : Fin 4) : List Term → List Term
  | [] => []
  | t :: ts => (direction i t.1, t.2) :: (t.1, i :: t.2) :: differentiateTerms i ts

private theorem differentiated_terms_valid (i : Fin 4) {K : Set E4} {n : ℕ} (ts : List Term)
    (hts : ValidTerms K n ts) : ValidTerms K (n + 1) (differentiateTerms i ts) := by
  induction ts with
  | nil => simp [differentiateTerms, ValidTerms]
  | cons t ts ih =>
    have h := hts t (List.mem_cons_self ..)
    intro s hs
    simp only [differentiateTerms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact ⟨direction_smooth i h.1, (direction_tsupport i t.1).trans h.2.1, h.2.2.trans (Nat.le_succ n)⟩
    · exact ⟨h.1, h.2.1, by simpa only [List.length_cons] using Nat.succ_le_succ h.2.2⟩
    · exact ih (fun z hz => hts z (List.mem_cons_of_mem _ hz)) s hs

private theorem weak_differentiate_terms (i : Fin 4) {K : Set E4} {n : ℕ} {V : WordTable}
    (hK : IsCompact K) (hV : ∀ w, w.length ≤ n + 1 → MemLp (V w) 2 volume4)
    (hEdge : ∀ w, w.length ≤ n → WeakDirection i (V w) (V (i :: w)))
    (ts : List Term) (hts : ValidTerms K n ts) :
    WeakDirection i (evaluate V ts) (evaluate V (differentiateTerms i ts)) := by
  induction ts with
  | nil => exact weak_zero i
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    have hHead :
        WeakDirection i (fun x => t.1 x (V t.2 x))
          ((fun x => direction i t.1 x (V t.2 x)) + (fun x => t.1 x (V (i :: t.2) x))) :=
      (FourCoordinateWeakDerivativeSupportAndProduct.original_weak_direction_smooth_coefficient_product
        i t.1 (V t.2) (V (i :: t.2)) ht.1 (hK.of_isClosed_subset (isClosed_tsupport t.1) ht.2.1)
        (hV t.2 (ht.2.2.trans (Nat.le_succ n)))
        (hV (i :: t.2) (by simpa only [List.length_cons] using Nat.succ_le_succ ht.2.2))
        (hEdge t.2 ht.2.2)).2.2.1
    simpa only [differentiateTerms, evaluate_cons, add_assoc] using
      weak_add i hHead (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))


private def wordTerms (a : E4 → Operator) : Word → List Term
  | [] => [(a, [])]
  | i :: w => differentiateTerms i (wordTerms a w)

private theorem word_terms_valid {K : Set E4} {a : E4 → Operator}
    (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ K) (w : Word) :
    ValidTerms K w.length (wordTerms a w) := by
  induction w with
  | nil =>
    intro t ht
    simp only [wordTerms, List.mem_singleton] at ht
    subst t
    exact ⟨ha, haS, le_rfl⟩
  | cons i w ih => exact differentiated_terms_valid i (wordTerms a w) ih

run_cmd recordBoundary "FINITE_PRODUCT_WORDS_READY"

theorem original_compact_coefficient_weak_direction_words :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let F := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
    let WD := fun (i : Fin 4) (u v : E4 → C) =>
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
    ∀ (K : Set E4) (a : E4 → F) (r : ℕ) (Uword : List (Fin 4) → E4 → C),
      IsCompact K → tsupport a ⊆ K → ContDiff ℝ ∞ a →
      (∀ w : List (Fin 4), w.length ≤ r → MemLp (Uword w) 2 μ) →
      (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r → WD i (Uword w) (Uword (i :: w))) →
      ∃ Vword : List (Fin 4) → E4 → C,
        Vword [] = (fun x : E4 => a x (Uword [] x)) ∧
        (∀ w : List (Fin 4), w.length ≤ r →
          MemLp (Vword w) 2 μ ∧ Function.support (Vword w) ⊆ K) ∧
        (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r → WD i (Vword w) (Vword (i :: w))) := by
  dsimp only
  intro K a r Uword hK haS ha hU hEdges
  let Vword : WordTable := fun w => evaluate Uword (wordTerms a w)
  refine ⟨Vword, ?_, ?_, ?_⟩
  · funext x
    change a x (Uword [] x) + 0 = a x (Uword [] x)
    exact add_zero _
  · intro w hw
    exact supported_evaluate hK (fun s hs => hU s (hs.trans hw))
      (wordTerms a w) (word_terms_valid ha haS w)
  · intro w i hw
    exact weak_differentiate_terms i hK
      (fun s hs => hU s (hs.trans (Nat.succ_le_of_lt hw)))
      (fun s hs => hEdges s i (hs.trans_lt hw))
      (wordTerms a w) (word_terms_valid ha haS w)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeWordProduct
