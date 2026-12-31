import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracCutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeSupportAndProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralCutoffForcing

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev WordTable := Word → Field
private abbrev Term := (E4 → Operator) × Word
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B585:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6a1386e1e62c_B585_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B585" then
    IO.FS.withFile "B585_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (hf.fderiv_right (by simp))

private theorem zero_off {K : Set E4} {u : Field} (hu : Function.support u ⊆ K)
    {x : E4} (hx : x ∉ K) : u x = 0 := by
  by_contra h
  exact hx (hu h)

private theorem direction_tsupport (i : Fin 4) (a : E4 → Operator) :
    tsupport (direction i a) ⊆ tsupport a := by
  apply closure_minimal ?_ (isClosed_tsupport a)
  intro x hx
  by_contra hxOut
  apply hx
  simp only [direction, fderiv_of_notMem_tsupport ℝ hxOut, zero_apply]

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


private abbrev Controlled (K : Set E4) (u : Field) (M : ℝ) : Prop :=
  ∃ hu : MemLp u 2 volume4, Function.support u ⊆ K ∧ ‖hu.toLp u‖ ≤ M

private def coefficientBound (a : E4 → Operator) : ℝ := by
  classical
  exact if h : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E4, ‖a x‖ ≤ M then h.choose else 0

private theorem coefficientBound_nonneg (a : E4 → Operator) : 0 ≤ coefficientBound a := by
  classical
  unfold coefficientBound
  split
  · rename_i h
    exact h.choose_spec.1
  · exact le_rfl

private theorem le_coefficientBound {K : Set E4} (hK : IsCompact K)
    {a : E4 → Operator} (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ K) (x : E4) :
    ‖a x‖ ≤ coefficientBound a := by
  classical
  have haCompact : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport a) haS
  obtain ⟨M, hM⟩ := haCompact.exists_bound_of_continuous ha.continuous
  have h : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E4, ‖a x‖ ≤ M :=
    ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩
  unfold coefficientBound
  rw [dite_eq_left h]
  exact h.choose_spec.2 x

private theorem controlled_mono {K : Set E4} {u : Field} {m n : ℝ}
    (hu : Controlled K u m) (hmn : m ≤ n) : Controlled K u n := by
  obtain ⟨huLp, huS, huN⟩ := hu
  exact ⟨huLp, huS, huN.trans hmn⟩

private theorem controlled_add {K : Set E4} {u v : Field} {m n : ℝ}
    (hu : Controlled K u m) (hv : Controlled K v n) : Controlled K (u + v) (m + n) := by
  obtain ⟨huLp, huS, huN⟩ := hu
  obtain ⟨hvLp, hvS, hvN⟩ := hv
  refine ⟨huLp.add hvLp, ?_, ?_⟩
  · intro x hx
    by_contra hxK
    exact hx (by simp only [Pi.add_apply, zero_off huS hxK, zero_off hvS hxK, add_zero])
  · rw [MemLp.toLp_add huLp hvLp]
    exact (norm_add_le _ _).trans (add_le_add huN hvN)

private theorem controlled_apply {K : Set E4} (hK : IsCompact K) {u : Field} {L : ℝ}
    (hu : MemLp u 2 volume4) (huL : ‖hu.toLp u‖ ≤ L)
    {a : E4 → Operator} (ha : ContDiff ℝ ∞ a) (haS : tsupport a ⊆ K) :
    Controlled K (fun x => a x (u x)) (coefficientBound a * L) := by
  let M := coefficientBound a
  let v : Field := fun x => a x (u x)
  have hEstimate (x : E4) : ‖v x‖ ≤ M * ‖u x‖ :=
    ((a x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (le_coefficientBound hK ha haS x) (norm_nonneg _))
  have hApply : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable v volume4 :=
    hApply.comp_aestronglyMeasurable
      (ha.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hv : MemLp v 2 volume4 :=
    hu.of_le_mul (c := M) hMeas (Eventually.of_forall hEstimate)
  refine ⟨hv, ?_, ?_⟩
  · intro x hx
    by_contra hxK
    have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun haX => hxK (haS haX))
    apply hx
    change a x (u x) = 0
    rw [ha0, zero_apply]
  · have hNorm : ‖hv.toLp v‖ ≤ M * ‖hu.toLp u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hv.coeFn_toLp, hu.coeFn_toLp] with x hvx hux
      rw [hvx, hux]
      exact hEstimate x
    exact hNorm.trans (mul_le_mul_of_nonneg_left huL (coefficientBound_nonneg a))

run_cmd recordBoundary "QUANTITATIVE_LP_APPLICATION_READY"

private def termsCost (terms : List Term) : ℝ :=
  (terms.map fun t => coefficientBound t.1).sum

private theorem termsCost_nonneg (terms : List Term) : 0 ≤ termsCost terms := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  exact coefficientBound_nonneg t.1

private theorem controlled_evaluate {K : Set E4} {V : WordTable} {n : ℕ} {L : ℝ}
    (hK : IsCompact K)
    (hV : ∀ w, w.length ≤ n → ∃ hw : MemLp (V w) 2 volume4, ‖hw.toLp (V w)‖ ≤ L)
    (ts : List Term) (hts : ValidTerms K n ts) :
    Controlled K (evaluate V ts) (termsCost ts * L) := by
  induction ts with
  | nil =>
    change Controlled K 0 (termsCost [] * L)
    exact ⟨MemLp.zero, by simp, by simp [termsCost]⟩
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self ..)
    obtain ⟨htLp, htBound⟩ := hV t.2 ht.2.2
    have hHead := controlled_apply hK htLp htBound ht.1 ht.2.1
    have hTail := ih fun s hs => hts s (List.mem_cons_of_mem _ hs)
    rw [evaluate_cons]
    simpa only [termsCost, List.map_cons, List.sum_cons, add_mul] using
      controlled_add hHead hTail

private def wordsThrough : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: (List.finRange 4).flatMap fun i => (wordsThrough n).map (List.cons i)

private theorem mem_wordsThrough {w : Word} {r : ℕ} (hw : w.length ≤ r) : w ∈ wordsThrough r := by
  induction r generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsThrough]
    | cons i w => simp at hw
  | succ r ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons i w =>
      have hw' : w.length ≤ r := Nat.le_of_succ_le_succ hw
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨w, ih hw', rfl⟩⟩)

private def costsThrough (a : E4 → Operator) (r : ℕ) : List ℝ :=
  (wordsThrough r).map fun w => termsCost (wordTerms a w)

private theorem costsThrough_entry_nonneg (a : E4 → Operator) (r : ℕ) {x : ℝ}
    (hx : x ∈ costsThrough a r) : 0 ≤ x := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact termsCost_nonneg (wordTerms a w)

private theorem costsThrough_nonneg (a : E4 → Operator) (r : ℕ) :
    0 ≤ (costsThrough a r).sum :=
  List.sum_nonneg (fun _ hx => costsThrough_entry_nonneg a r hx)

private theorem termsCost_le_costsThrough (a : E4 → Operator) {w : Word} {r : ℕ}
    (hw : w.length ≤ r) : termsCost (wordTerms a w) ≤ (costsThrough a r).sum :=
  List.single_le_sum (fun _ hx => costsThrough_entry_nonneg a r hx) _
    (List.mem_map.mpr ⟨w, mem_wordsThrough hw, rfl⟩)

run_cmd recordBoundary "FINITE_WORD_COSTS_READY"
private abbrev cutoff (u : Field) (χ : E4 → ℝ) : Field :=
  fun x => χ x • u x

private abbrev coefficient (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ) (x : E4) : Operator :=
  ∑ i : Fin 4, direction i χ x • A i x

private theorem coefficient_apply (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ)
    (x : E4) (z : Coordinates) :
    coefficient A χ x z = ∑ i : Fin 4, direction i χ x • A i x z := by
  simp only [coefficient, sum_apply, smul_apply]

private theorem coefficient_zero_off (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ)
    {x : E4} (hx : x ∉ tsupport χ) : coefficient A χ x = 0 := by
  change (∑ i : Fin 4, direction i χ x • A i x) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hi : direction i χ x = 0 := by
    simp only [direction, fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  rw [hi]
  exact zero_smul ℝ (A i x)

private theorem coefficient_support (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ) :
    tsupport (coefficient A χ) ⊆ tsupport χ := by
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro x hx
  by_contra hn
  exact hx (coefficient_zero_off A χ hn)

private theorem coefficient_smooth {A : Fin 4 → E4 → Operator} {χ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (coefficient A χ) := by
  exact ContDiff.sum fun i _ => (direction_smooth i hχ).smul (hA i)


private abbrev scalarCoefficient (chi : E4 → ℝ) : E4 → Operator :=
  fun x => chi x • ContinuousLinearMap.id ℂ Coordinates

private theorem scalarCoefficient_smooth {chi : E4 → ℝ} (hChi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (scalarCoefficient chi) :=
  hChi.smul contDiff_const

private theorem scalarCoefficient_support (chi : E4 → ℝ) :
    tsupport (scalarCoefficient chi) ⊆ tsupport chi := by
  apply closure_minimal ?_ (isClosed_tsupport chi)
  intro x hx
  by_contra hOutside
  have hZero : chi x = 0 := image_eq_zero_of_notMem_tsupport hOutside
  apply hx
  change chi x • ContinuousLinearMap.id ℂ Coordinates = 0
  simpa only [hZero] using (zero_smul ℝ (ContinuousLinearMap.id ℂ Coordinates))

private theorem coefficient_on_plateau {K : Set E4} {a : E4 → Operator} (haS : tsupport a ⊆ K)
    (eta : E4 → ℝ) (hEta : ∀ x ∈ K, eta x = 1) (u : Field) :
    (fun x => a x (eta x • u x)) = fun x => a x (u x) := by
  funext x
  by_cases hx : x ∈ K
  · rw [hEta x hx, one_smul]
  · have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun haX => hx (haS haX))
    simp only [ha0, zero_apply]

private abbrev adjointTest (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (phi : Field) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (fun y => (A i y).adjoint (phi y)) x) + (B x).adjoint (phi x)

private abbrev LocalEquation (U : Set E4) (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (u g : Field) : Prop :=
  ∀ phi : Field, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
    Integrable (fun x : E4 => inner ℂ (phi x) (g x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (adjointTest A B phi x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (phi x) (g x) ∂volume4) =
      ∫ x : E4, inner ℂ (adjointTest A B phi x) (u x) ∂volume4

private abbrev WeakEquation (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (u g : Field) : Prop :=
  ∀ phi : Field, ContDiff ℝ ∞ phi → HasCompactSupport phi →
    Integrable (fun x : E4 => inner ℂ (phi x) (g x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (adjointTest A B phi x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (phi x) (g x) ∂volume4) =
      ∫ x : E4, inner ℂ (adjointTest A B phi x) (u x) ∂volume4

private theorem cutoff_spectral_equation {U : Set E4}
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    (lam : ℝ) (u opposite : Field)
    (hu : ∀ K : Set E4, IsCompact K → K ⊆ U → MemLp u 2 (volume4.restrict K))
    (hop : ∀ K : Set E4, IsCompact K → K ⊆ U → MemLp opposite 2 (volume4.restrict K))
    (hEq : LocalEquation U A B u (fun x => (lam : ℂ) • opposite x))
    (chi : E4 → ℝ) (hChi : ContDiff ℝ ∞ chi) (hChiC : HasCompactSupport chi)
    (hChiU : tsupport chi ⊆ U) :
    WeakEquation A B (cutoff u chi)
      (fun x => (lam : ℂ) • cutoff opposite chi x + coefficient A chi x (u x)) := by
  let f : Field := fun x => (lam : ℂ) • opposite x
  let g : Field := fun x => chi x • f x +
    ∑ i : Fin 4, direction i chi x • A i x (u x)
  have hLocal (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp u 2 (volume4.restrict K) ∧ MemLp f 2 (volume4.restrict K) :=
    ⟨hu K hK hKU, (hop K hK hKU).const_smul (lam : ℂ)⟩
  have hCut : MemLp (cutoff u chi) 2 volume4 ∧ MemLp g 2 volume4 ∧
      WeakEquation A B (cutoff u chi) g :=
    FourCoordinateWeakDiracCutoff.original_weak_first_order_cutoff U A B hA hB u f hLocal hEq
      chi hChi hChiC hChiU
  have hSource : g =
      (fun x => (lam : ℂ) • cutoff opposite chi x + coefficient A chi x (u x)) := by
    funext x
    simp only [g, f, cutoff, coefficient_apply]
    rw [smul_comm (chi x) (lam : ℂ) (opposite x)]
  exact hSource ▸ hCut.2.2

run_cmd recordBoundary "SAME_SPECTRAL_CUTOFF_EQUATIONS_READY"
theorem original_paired_weak_spectral_cutoff_has_quantitative_commutator_words :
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
    let LocalEqn := fun (U : Set E4) (A : Fin 4 → E4 → F) (B : E4 → F) (u f : Field) =>
      ∀ phi : Field, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
        Integrable (fun x : E4 => inner ℂ (phi x) (f x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (adj A B phi x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (phi x) (f x) ∂μ) =
          ∫ x : E4, inner ℂ (adj A B phi x) (u x) ∂μ;
    ∀ (U : Set E4) (A : Bool → Fin 4 → E4 → F) (B : Bool → E4 → F),
      (∀ (s : Bool) (i : Fin 4), ContDiff ℝ ∞ (A s i)) →
      (∀ s : Bool, ContDiff ℝ ∞ (B s)) →
      ∀ (chi eta : E4 → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ U →
        (∀ x ∈ tsupport chi, eta x = 1) →
        let K := tsupport chi;
        let comm := fun (s : Bool) (x : E4) =>
          ∑ i : Fin 4, (fderiv ℝ chi x (basis i)) • A s i x;
        ∀ r : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
          ∀ (lam L : ℝ) (u : Bool → Field) (W : Bool → Word → Field),
            0 ≤ L →
            (∀ (s : Bool) (S : Set E4), IsCompact S → S ⊆ U → MemLp (u s) 2 (μ.restrict S)) →
            (∀ s : Bool, LocalEqn U (A s) (B s) (u s)
              (fun x : E4 => (lam : ℂ) • u (Bool.not s) x)) →
            (∀ s : Bool, W s [] = fun x : E4 => eta x • u s x) →
            (∀ (s : Bool) (w : Word), w.length ≤ r →
              ∃ hw : MemLp (W s w) 2 μ, ‖hw.toLp (W s w)‖ ≤ L) →
            (∀ (s : Bool) (w : Word) (i : Fin 4), w.length < r → WD i (W s w) (W s (i :: w))) →
            let v := fun (s : Bool) (x : E4) => chi x • u s x;
            ∃ Fword : Bool → Word → Field,
              (∀ s : Bool, Fword s [] = fun x : E4 => comm s x (u s x)) ∧
              (∀ s : Bool, ∃ hv : MemLp (v s) 2 μ,
                Function.support (v s) ⊆ K ∧ ‖hv.toLp (v s)‖ ≤ C₀ * L) ∧
              (∀ (s : Bool) (w : Word), w.length ≤ r →
                ∃ hf : MemLp (Fword s w) 2 μ,
                  Function.support (Fword s w) ⊆ K ∧ ‖hf.toLp (Fword s w)‖ ≤ C₀ * L) ∧
              (∀ (s : Bool) (w : Word) (i : Fin 4), w.length < r →
                WD i (Fword s w) (Fword s (i :: w))) ∧
              (∀ s : Bool, Eqn (A s) (B s) (v s)
                (fun x : E4 => (lam : ℂ) • v (Bool.not s) x + Fword s [] x)) := by
  dsimp only
  intro U A B hA hB chi eta hChi hChiC hChiU hEta r
  let K := tsupport chi
  let a : Bool → E4 → Operator := fun s => coefficient (A s) chi
  let c := scalarCoefficient chi
  let upper (s : Bool) : ℝ := (costsThrough (a s) r).sum
  let C₀ := 1 + coefficientBound c + upper false + upper true
  have hK : IsCompact K := hChiC
  have hcSmooth : ContDiff ℝ ∞ c := scalarCoefficient_smooth hChi
  have hcSupport : tsupport c ⊆ K := scalarCoefficient_support chi
  have haSmooth (s : Bool) : ContDiff ℝ ∞ (a s) := coefficient_smooth (hA s) hChi
  have haSupport (s : Bool) : tsupport (a s) ⊆ K := coefficient_support (A s) chi
  have hcNonneg : 0 ≤ coefficientBound c := coefficientBound_nonneg c
  have hUpper (s : Bool) : 0 ≤ upper s := costsThrough_nonneg (a s) r
  have hC₀ : 1 ≤ C₀ := by
    dsimp only [C₀]
    linarith [hUpper false, hUpper true]
  have hcBound : coefficientBound c ≤ C₀ := by
    dsimp only [C₀]
    linarith [hUpper false, hUpper true]
  have hUpperBound (s : Bool) : upper s ≤ C₀ := by
    cases s <;> dsimp only [C₀] <;> linarith [hUpper false, hUpper true]
  refine ⟨C₀, hC₀, ?_⟩
  intro lam L u W hL hLocal hWeak hBase hWord hEdge
  let Fword : Bool → WordTable := fun s w => evaluate (W s) (wordTerms (a s) w)
  have hFzero (s : Bool) : Fword s [] = (fun x => a s x (u s x)) := by
    have hSource : Fword s [] = (fun x => a s x (W s [] x)) := by
      funext x
      change a s x (W s [] x) + 0 = a s x (W s [] x)
      exact add_zero _
    rw [hSource, hBase s]
    exact coefficient_on_plateau (haSupport s) eta hEta (u s)
  refine ⟨Fword, hFzero, ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨hZero, hZeroBound⟩ := hWord s [] (Nat.zero_le r)
    have hCutoff : (fun x => c x (W s [] x)) = cutoff (u s) chi := by
      rw [hBase s, coefficient_on_plateau hcSupport eta hEta (u s)]
      rfl
    have h := controlled_apply hK hZero hZeroBound hcSmooth hcSupport
    rw [hCutoff] at h
    exact controlled_mono h (mul_le_mul_of_nonneg_right hcBound hL)
  · intro s w hw
    have h := controlled_evaluate hK
      (fun z hz => hWord s z (hz.trans hw))
      (wordTerms (a s) w) (word_terms_valid (haSmooth s) (haSupport s) w)
    have hCost : termsCost (wordTerms (a s) w) ≤ C₀ :=
      (termsCost_le_costsThrough (a s) hw).trans (hUpperBound s)
    exact controlled_mono h (mul_le_mul_of_nonneg_right hCost hL)
  · intro s w i hw
    exact weak_differentiate_terms i hK
      (fun z hz => (hWord s z (hz.trans (Nat.succ_le_of_lt hw))).choose)
      (fun z hz => hEdge s z i (hz.trans_lt hw))
      (wordTerms (a s) w) (word_terms_valid (haSmooth s) (haSupport s) w)
  · intro s
    change WeakEquation (A s) (B s) (cutoff (u s) chi)
      (fun x => (lam : ℂ) • cutoff (u (Bool.not s)) chi x + Fword s [] x)
    rw [hFzero s]
    exact cutoff_spectral_equation (A s) (B s) (hA s) (hB s) lam (u s) (u (Bool.not s))
      (hLocal s) (hLocal (Bool.not s)) (hWeak s) chi hChi hChiC hChiU

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralCutoffForcing
