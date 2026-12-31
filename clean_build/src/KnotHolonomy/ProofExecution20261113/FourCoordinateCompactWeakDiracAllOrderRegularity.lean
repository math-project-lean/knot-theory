import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracLocalH1
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracDifferentiatedEquation
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDiracAllOrderRegularity

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev WordTable := Word → Field
private abbrev Term := (E4 → Operator) × Word
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B415:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_56e8ca9aefe6_B415_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B415" then
    IO.FS.withFile "B415_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem supported_direction (i : Fin 4) {K : Set E4} (hK : IsClosed K)
    {u g : Field} (hu : SupportedLp K u) (hg : MemLp g 2 volume4)
    (hw : WeakDirection i u g) : ∃ gK : Field, SupportedLp K gK ∧ WeakDirection i u gK := by
  obtain ⟨gK, _, _, hgK, hgKS, hwd⟩ :=
    FourCoordinateWeakDerivativeSupportAndProduct.original_weak_direction_representative_support_and_unique.1
      i K u g hK hu.2 hu.1 hg hw
  exact ⟨gK, ⟨hgK, hgKS⟩, hwd⟩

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

private abbrev Certificate (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (V Fword : WordTable) (w : Word) : Prop :=
  ∃ ts : List Term, ValidTerms w.length ts ∧
    WeakEquation A B (V w) (Fword w + evaluate V ts)

private theorem transfer_certificate {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {V V' Fword : WordTable} {w : Word}
    (hkeep : ∀ s, s.length ≤ w.length → V' s = V s)
    (h : Certificate A B V Fword w) : Certificate A B V' Fword w := by
  obtain ⟨ts, hts, hEq⟩ := h
  refine ⟨ts, hts, ?_⟩
  have heval : evaluate V' ts = evaluate V ts := by
    funext x
    apply congrArg List.sum
    exact List.map_congr_left (fun t ht => by rw [hkeep t.2 (hts t ht).2.2])
  rw [hkeep w le_rfl, heval]
  exact hEq

private theorem next_certificate {K : Set E4} {A : Fin 4 → E4 → Operator}
    {B : E4 → Operator} {V Fword : WordTable}
    (hA : ∀ j, ContDiff ℝ ∞ (A j) ∧ HasCompactSupport (A j))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B)
    (w : Word) (i : Fin 4)
    (hV : ∀ s, s.length ≤ w.length + 1 → SupportedLp K (V s))
    (hEdges : ∀ s j, s.length ≤ w.length → WeakDirection j (V s) (V (j :: s)))
    (hF : ∀ s, s.length ≤ w.length + 1 → SupportedLp K (Fword s))
    (hFEdges : ∀ j, WeakDirection j (Fword w) (Fword (j :: w)))
    (hCert : Certificate A B V Fword w) : Certificate A B V Fword (i :: w) := by
  obtain ⟨ts, hts, hEq⟩ := hCert
  let g : Fin 4 → Field := fun j => V (j :: w)
  let h : Fin 4 → Field := fun j => Fword (j :: w) + evaluate V (differentiateTerms j ts)
  have hMem (s : Word) (hs : s.length ≤ w.length + 1) : MemLp (V s) 2 volume4 :=
    (hV s hs).1
  have hTerms (j : Fin 4) : ValidTerms (w.length + 1) (differentiateTerms j ts) :=
    differentiated_terms_valid j ts hts
  have hData (j : Fin 4) : MemLp (g j) 2 volume4 ∧ MemLp (h j) 2 volume4 :=
    ⟨hMem (j :: w) (by simp), (supported_add (hF (j :: w) (by simp))
      (supported_evaluate hV (differentiateTerms j ts) (hTerms j))).1⟩
  have hWeak (j : Fin 4) :
      WeakDirection j (V w) (g j) ∧ WeakDirection j (Fword w + evaluate V ts) (h j) :=
    ⟨hEdges w j le_rfl,
      weak_add j (hFEdges j)
        (weak_differentiate_terms j hMem (fun s hs => hEdges s j hs) ts hts)⟩
  have hSource : SupportedLp K (Fword w + evaluate V ts) :=
    supported_add (hF w (Nat.le_succ _))
      (supported_evaluate (fun s hs => hV s (hs.trans (Nat.le_succ _))) ts hts)
  have hNext :=
    (FourCoordinateWeakDiracDifferentiatedEquation.original_four_coordinate_weak_dirac_directional_commutator
      A B hA hB hBC (V w) (Fword w + evaluate V ts) g h
      (hMem w (Nat.le_succ _)) hSource.1 hData hWeak hEq i).2.1
  refine ⟨differentiateTerms i ts ++ correctionTerms i A B w, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hTerms i t ht
    · exact correction_terms_valid i hA hB hBC w t ht
  · have hRhs :
      Fword (i :: w) + evaluate V (differentiateTerms i ts ++ correctionTerms i A B w) =
        (fun x => h i x - (∑ j : Fin 4, direction i (A j) x (g j x)) - direction i B x (V w x)) := by
      funext x
      have hEval :
          evaluate V (differentiateTerms i ts ++ correctionTerms i A B w) x =
            evaluate V (differentiateTerms i ts) x + evaluate V (correctionTerms i A B w) x := by
        simp only [evaluate, List.map_append, List.sum_append]
      simp only [Pi.add_apply, hEval, evaluate_correction, h, g]
      abel
    rw [hRhs]
    exact hNext

private abbrev Extension (K : Set E4) (A : Fin 4 → E4 → Operator) (B : E4 → Operator) : Prop :=
  ∀ u f : Field, SupportedLp K u → SupportedLp K f → WeakEquation A B u f →
    ∀ i : Fin 4, ∃ g : Field, SupportedLp K g ∧ WeakDirection i u g

private theorem extend_table {K : Set E4} {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {n : ℕ} {V Fword : WordTable}
    (lift : Extension K A B)
    (hV : ∀ w, w.length ≤ n → SupportedLp K (V w))
    (hEdges : ∀ w i, w.length < n → WeakDirection i (V w) (V (i :: w)))
    (hF : ∀ w, w.length ≤ n → SupportedLp K (Fword w))
    (hCert : ∀ w, w.length ≤ n → Certificate A B V Fword w) :
    ∃ V' : WordTable, (∀ w, w.length ≤ n → V' w = V w) ∧
      (∀ w, w.length ≤ n + 1 → SupportedLp K (V' w)) ∧
      (∀ w i, w.length ≤ n → WeakDirection i (V' w) (V' (i :: w))) := by
  classical
  have hex (w : Word) (hw : w.length = n) (i : Fin 4) :
      ∃ g : Field, SupportedLp K g ∧ WeakDirection i (V w) g := by
    have hle := hw.le
    obtain ⟨ts, hts, hEq⟩ := hCert w hle
    have hs : SupportedLp K (evaluate V ts) :=
      supported_evaluate (fun s hs => hV s (hs.trans hle)) ts hts
    exact lift (V w) (Fword w + evaluate V ts) (hV w hle) (supported_add (hF w hle) hs) hEq i
  let next (w : Word) (hw : w.length = n) (i : Fin 4) : Field := Classical.choose (hex w hw i)
  have hnext (w : Word) (hw : w.length = n) (i : Fin 4) :
      SupportedLp K (next w hw i) ∧ WeakDirection i (V w) (next w hw i) :=
    Classical.choose_spec (hex w hw i)
  let V' : WordTable := fun w => match w with
    | [] => V []
    | i :: s => if hs : s.length = n then next s hs i else V (i :: s)
  have hkeep (w : Word) (hw : w.length ≤ n) : V' w = V w := by
    cases w with
    | nil => rfl
    | cons i s =>
      have hs : s.length ≠ n := by simp only [List.length_cons] at hw; omega
      simp only [V', dite_eq_right hs]
  have hread (s : Word) (hs : s.length = n) (i : Fin 4) : V' (i :: s) = next s hs i := by
    simp only [V', dite_eq_left hs]
  refine ⟨V', hkeep, ?_, ?_⟩
  · intro w hw
    by_cases hold : w.length ≤ n
    · rw [hkeep w hold]
      exact hV w hold
    · cases w with
      | nil => simp only [List.length_nil, Nat.zero_le, not_true_eq_false] at hold
      | cons i s =>
        simp only [List.length_cons] at hw hold
        have hs : s.length = n := by omega
        rw [hread s hs i]
        exact (hnext s hs i).1
  · intro w i hw
    rw [hkeep w hw]
    by_cases heq : w.length = n
    · rw [hread w heq i]
      exact (hnext w heq i).2
    · have hs : (i :: w).length ≤ n := by simp only [List.length_cons]; omega
      rw [hkeep (i :: w) hs]
      exact hEdges w i (by omega)

run_cmd recordBoundary "SUPPORTED_TABLE_EXTENSION_READY"

private theorem finite_regularity {K : Set E4} {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {v f : Field} (hv : SupportedLp K v) (hEq : WeakEquation A B v f)
    (hA : ∀ j, ContDiff ℝ ∞ (A j) ∧ HasCompactSupport (A j))
    (hB : ContDiff ℝ ∞ B) (hBC : HasCompactSupport B) (lift : Extension K A B)
    (r : ℕ) (Fword : WordTable) (hFzero : Fword [] = f)
    (hF : ∀ w, w.length ≤ r → SupportedLp K (Fword w))
    (hFEdges : ∀ w i, w.length < r → WeakDirection i (Fword w) (Fword (i :: w))) :
    ∃ V : WordTable, V [] = v ∧
      (∀ w, w.length ≤ r + 1 → SupportedLp K (V w)) ∧
      (∀ w i, w.length ≤ r → WeakDirection i (V w) (V (i :: w))) ∧
      (∀ w, w.length ≤ r → Certificate A B V Fword w) := by
  have build (n : ℕ) (hn : n ≤ r) :
      ∃ V : WordTable, V [] = v ∧
        (∀ w, w.length ≤ n → SupportedLp K (V w)) ∧
        (∀ w i, w.length < n → WeakDirection i (V w) (V (i :: w))) ∧
        (∀ w, w.length ≤ n → Certificate A B V Fword w) := by
    induction n with
    | zero =>
      refine ⟨fun _ => v, rfl, fun _ _ => hv, ?_, ?_⟩
      · intro w i hw
        exact (Nat.not_lt_zero _ hw).elim
      · intro w hw
        have hw0 : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.mp hw)
        subst w
        refine ⟨[], by simp [ValidTerms], ?_⟩
        have hempty : evaluate (fun _ : Word => v) [] = (0 : Field) := rfl
        rw [hFzero, hempty, add_zero]
        exact hEq
    | succ n ih =>
      obtain ⟨V, hzero, hV, hEdges, hCert⟩ := ih ((Nat.le_succ n).trans hn)
      obtain ⟨V', hkeep, hV', hEdges'⟩ :=
        extend_table lift hV hEdges (fun s hs => hF s (hs.trans ((Nat.le_succ n).trans hn))) hCert
      have hTransferred (w : Word) (hw : w.length ≤ n) : Certificate A B V' Fword w :=
        transfer_certificate (fun s hs => hkeep s (hs.trans hw)) (hCert w hw)
      refine ⟨V', (hkeep [] (Nat.zero_le n)).trans hzero, hV', ?_, ?_⟩
      · intro w i hw
        exact hEdges' w i (by omega)
      · intro w hw
        by_cases hold : w.length ≤ n
        · exact hTransferred w hold
        · cases w with
          | nil => simp only [List.length_nil, Nat.zero_le, not_true_eq_false] at hold
          | cons i s =>
            simp only [List.length_cons] at hw hold
            have hs : s.length = n := by omega
            exact next_certificate hA hB hBC s i
              (fun t ht => hV' t (by omega))
              (fun t j ht => hEdges' t j (ht.trans hs.le))
              (fun t ht => hF t (ht.trans (by omega)))
              (fun j => hFEdges s j (by omega))
              (hTransferred s hs.le)
  obtain ⟨V, hzero, hV, hEdges, hCert⟩ := build r le_rfl
  obtain ⟨V', hkeep, hV', hEdges'⟩ := extend_table lift hV hEdges hF hCert
  exact ⟨V', (hkeep [] (Nat.zero_le r)).trans hzero, hV', hEdges',
    fun w hw => transfer_certificate (fun s hs => hkeep s (hs.trans hw)) (hCert w hw)⟩

run_cmd recordBoundary "FINITE_REGULARITY_READY"

theorem original_compact_weak_dirac_l2_direction_words :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let F := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
    let dF := fun (A : E4 → F) (i : Fin 4) (x : E4) => fderiv ℝ A x (basis i);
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
    ∀ (A : Fin 4 → E4 → F) (B : E4 → F),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B →
    ∀ (U : Set E4), IsOpen U →
    ∀ (A₀ : Fin 4 → F) (ellipticity M : ℝ),
      0 < ellipticity → 0 ≤ M →
      (∀ (ξ : E4) (z : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • A₀ i z‖ ^ 2) →
      (∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖ ^ 2) ≤ ellipticity / 4) →
      (∀ x : E4, x ∈ U → ‖B x‖ ≤ M) →
    ∀ (K : Set E4) (v f : E4 → C), IsCompact K → K ⊆ U →
      Function.support v ⊆ K → MemLp v 2 μ → Eqn A B v f →
    ∀ (r : ℕ) (Fword : List (Fin 4) → E4 → C),
      Fword [] = f →
      (∀ w : List (Fin 4), w.length ≤ r →
        MemLp (Fword w) 2 μ ∧ Function.support (Fword w) ⊆ K) →
      (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r → WD i (Fword w) (Fword (i :: w))) →
      ∃ Vword : List (Fin 4) → E4 → C,
        Vword [] = v ∧
        (∀ w : List (Fin 4), w.length ≤ r + 1 →
          MemLp (Vword w) 2 μ ∧ Function.support (Vword w) ⊆ K) ∧
        (∀ (w : List (Fin 4)) (i : Fin 4), w.length ≤ r → WD i (Vword w) (Vword (i :: w))) ∧
        (∀ w : List (Fin 4), w.length ≤ r →
          ∃ terms : List ((E4 → F) × List (Fin 4)),
            (∀ t ∈ terms, ContDiff ℝ ∞ t.1 ∧ HasCompactSupport t.1 ∧ t.2.length ≤ w.length) ∧
            Eqn A B (Vword w)
              (fun x : E4 => Fword w x + (terms.map (fun t => t.1 x (Vword t.2 x))).sum)) := by
  dsimp only
  intro A B hA hB hBC U hU A₀ ellipticity M hEll hM hSymbol hClose hBound
    K v f hK hKU hVSupport hV hEq r Fword hFzero hF hFEdges
  have lift : Extension K A B := by
    intro u g hu hg hWeak i
    obtain ⟨w, hTests, _, _⟩ :=
      FourCoordinateWeakDiracLocalH1.original_weak_dirac_compact_local_h1
        A B hA hB hBC U hU A₀ ellipticity M hEll hM hSymbol hClose hBound
        K u g hK hKU hu.2 hg.2 hu.1 hg.1 hWeak
    have hw : MemLp (fun x => w i x) 2 volume4 := Lp.memLp (w i)
    have hwd : WeakDirection i u (fun x => w i x) :=
      reverse_weak_test i hu.1 hw (fun φ hφ hφC => (hTests i φ hφ hφC).2.2)
    exact supported_direction i hK.isClosed hu hw hwd
  exact finite_regularity ⟨hV, hVSupport⟩ hEq hA hB hBC lift r Fword hFzero hF hFEdges

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDiracAllOrderRegularity
