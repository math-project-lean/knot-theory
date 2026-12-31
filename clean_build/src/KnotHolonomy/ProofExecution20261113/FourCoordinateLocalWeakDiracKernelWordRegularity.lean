import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracCutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDiracAllOrderRegularity
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDerivativeWordProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracKernelWordRegularity

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev WordTable := Word → Field
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B420:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c1fe939d7b65_B420_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B420" then
    IO.FS.withFile "B420_RESIDENT_BOUNDARIES.log" .append fun out => do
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


private theorem direction_smooth (i : Fin 4) {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (direction i χ) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hχ.fderiv_right (by simp))

private abbrev cutoff (u : Field) (χ : E4 → ℝ) : Field :=
  fun x => χ x • u x

private abbrev coefficient (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ) (x : E4) : Operator :=
  ∑ i : Fin 4, direction i χ x • A i x

private theorem coefficient_apply (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ)
    (x : E4) (z : Coordinates) :
    coefficient A χ x z = ∑ i : Fin 4, direction i χ x • A i x z := by
  simp only [coefficient, sum_apply, smul_apply]

private theorem cutoff_support (u : Field) (χ : E4 → ℝ) :
    Function.support (cutoff u χ) ⊆ tsupport χ := by
  intro x hx
  by_contra h
  have hχ0 : χ x = 0 := Function.notMem_support.mp fun hn => h (subset_closure hn)
  exact hx (by simp only [cutoff, hχ0, zero_smul])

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

private theorem larger_cutoff {c : E4} {R : ℝ} (hR : 0 < R) {K : Set E4}
    (hK : IsCompact K) (hKU : K ⊆ Metric.ball c R) :
    ∃ η : E4 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball c R ∧ ∀ x ∈ K, η x = 1 := by
  let S := insert c K
  have hS : IsCompact S := hK.insert c
  have hnS : S.Nonempty := ⟨c, Set.mem_insert c K⟩
  have hSU : S ⊆ Metric.ball c R :=
    Set.insert_subset_iff.mpr ⟨Metric.mem_ball_self hR, hKU⟩
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hnS
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun x : E4 => dist x c) S)
  have hqR : dist q c < R := Metric.mem_ball.mp (hSU hq)
  let first := (dist q c + R) / 2
  let second := (first + R) / 2
  have hf0 : 0 < first := by dsimp only [first]; linarith [dist_nonneg (x := q) (y := c)]
  have hqf : dist q c < first := by dsimp only [first]; linarith
  have hfr : first < R := by dsimp only [first]; linarith
  have hfs : first < second := by dsimp only [second]; linarith
  have hsr : second < R := by dsimp only [second]; linarith
  let b : ContDiffBump c := ⟨first, second, hf0, hfs⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hsr)
  · intro x hx
    apply b.one_of_mem_closedBall
    have hxq : dist x c ≤ dist q c := isMaxOn_iff.mp hmax x (Set.mem_insert_of_mem c hx)
    exact Metric.mem_closedBall.mpr (hxq.trans hqf.le)

run_cmd recordBoundary "LARGER_ORIGINAL_BALL_CUTOFF_READY"

private theorem cutoff_equation {U : Set E4} {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B) {u : Field}
    (hu : ∀ K : Set E4, IsCompact K → K ⊆ U → MemLp u 2 (volume4.restrict K))
    (huWeak : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x : E4 => inner ℂ (testAdjoint A B φ x) (u x)) volume4 ∧
      (∫ x : E4, inner ℂ (testAdjoint A B φ x) (u x) ∂volume4) = 0)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    MemLp (cutoff u χ) 2 volume4 ∧
      WeakEquation A B (cutoff u χ) (fun x => coefficient A χ x (u x)) := by
  let g : Field := fun x => χ x • (0 : Field) x + ∑ i : Fin 4, direction i χ x • A i x (u x)
  have hl : ∀ K : Set E4, IsCompact K → K ⊆ U →
      MemLp u 2 (volume4.restrict K) ∧ MemLp (0 : Field) 2 (volume4.restrict K) :=
    fun K hK hKU => ⟨hu K hK hKU, MemLp.zero⟩
  have hw (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
      Integrable (fun x : E4 => inner ℂ (φ x) ((0 : Field) x)) volume4 ∧
      Integrable (fun x : E4 => inner ℂ (testAdjoint A B φ x) (u x)) volume4 ∧
      (∫ x : E4, inner ℂ (φ x) ((0 : Field) x) ∂volume4) =
        ∫ x : E4, inner ℂ (testAdjoint A B φ x) (u x) ∂volume4 := by
    obtain ⟨hi, hzero⟩ := huWeak φ hφ hφC hφU
    exact ⟨by simp, hi, by simpa only [Pi.zero_apply, inner_zero_right, integral_zero] using hzero.symm⟩
  have hb : MemLp (cutoff u χ) 2 volume4 ∧ MemLp g 2 volume4 ∧ WeakEquation A B (cutoff u χ) g :=
    FourCoordinateWeakDiracCutoff.original_weak_first_order_cutoff U A B hA hB u 0 hl hw
      χ hχ hχC hχU
  have hSource : g = (fun x => coefficient A χ x (u x)) := by
    funext x
    simp only [g, Pi.zero_apply, smul_zero, zero_add, coefficient_apply]
  exact ⟨hb.1, hSource ▸ hb.2.2⟩

private theorem cutoff_coefficient_agrees (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ)
    (u : Field) (η : E4 → ℝ) (hOne : ∀ x ∈ tsupport χ, η x = 1) :
    (fun x => coefficient A χ x (cutoff u η x)) = (fun x => coefficient A χ x (u x)) := by
  funext x
  change coefficient A χ x (η x • u x) = coefficient A χ x (u x)
  by_cases hx : x ∈ tsupport χ
  · rw [hOne x hx, one_smul]
  · simp only [coefficient_zero_off A χ hx, zero_apply]

private abbrev CutoffRegularity (u : Field) (χ : E4 → ℝ) (r : ℕ) : Prop :=
  ∃ Vword : WordTable,
    Vword [] = cutoff u χ ∧
    (∀ w, w.length ≤ r → MemLp (Vword w) 2 volume4 ∧ Function.support (Vword w) ⊆ tsupport χ) ∧
    (∀ w i, w.length < r → WeakDirection i (Vword w) (Vword (i :: w)))

run_cmd recordBoundary "ORIGINAL_ZERO_SOURCE_CUTOFF_EQUATION_READY"

theorem original_local_weak_dirac_kernel_cutoff_all_l2_orders :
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
    ∀ (c : E4) (R : ℝ), 0 < R →
    let U := Metric.ball c R;
    ∀ (A : Fin 4 → E4 → F) (B : E4 → F),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B →
    ∀ (A₀ : Fin 4 → F) (ellipticity M : ℝ),
      0 < ellipticity → 0 ≤ M →
      (∀ (ξ : E4) (z : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • A₀ i z‖ ^ 2) →
      (∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖ ^ 2) ≤ ellipticity / 4) →
      (∀ x : E4, x ∈ U → ‖B x‖ ≤ M) →
    ∀ u : E4 → C,
      (∀ K : Set E4, IsCompact K → K ⊆ U → MemLp u 2 (μ.restrict K)) →
      (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun x : E4 => inner ℂ (adj A B φ x) (u x)) μ ∧
          (∫ x : E4, inner ℂ (adj A B φ x) (u x) ∂μ) = 0) →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      let v := fun x : E4 => χ x • u x;
      ∀ r : ℕ, ∃ Vword : List (Fin 4) → E4 → C,
        Vword [] = v ∧
        (∀ w : List (Fin 4), w.length ≤ r →
          MemLp (Vword w) 2 μ ∧ Function.support (Vword w) ⊆ tsupport χ) ∧
        (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r → WD i (Vword w) (Vword (i :: w))) := by
  dsimp only
  intro c R hR A B hA hB hBC A₀ ellipticity M hEll hM hSymbol hClose hBound u hu huWeak χ hχ hχC hχU r
  have build (n : ℕ) :
      ∀ η : E4 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Metric.ball c R → CutoffRegularity u η n := by
    induction n with
    | zero =>
      intro η hη hηC hηU
      have hCut := cutoff_equation (fun i => (hA i).1) hB hu huWeak η hη hηC hηU
      exact ⟨fun _ => cutoff u η, rfl, fun _ _ => ⟨hCut.1, cutoff_support u η⟩,
        fun w _ hw => (Nat.not_lt_zero w.length hw).elim⟩
    | succ n ih =>
      intro η hη hηC hηU
      obtain ⟨b, hb, hbC, hbU, hOne⟩ := larger_cutoff hR hηC hηU
      obtain ⟨Uword, hUzero, hUdata, hUEdges⟩ := ih b hb hbC hbU
      obtain ⟨Fword, hFzero, hFdata, hFEdges⟩ :=
        FourCoordinateWeakDerivativeWordProduct.original_compact_coefficient_weak_direction_words
          (tsupport η) (coefficient A η) n Uword hηC (coefficient_support A η)
          (coefficient_smooth (fun i => (hA i).1) hη)
          (fun w hw => (hUdata w hw).1) hUEdges
      have hRight : Fword [] = (fun x => coefficient A η x (u x)) :=
        hFzero.trans (by rw [hUzero]; exact cutoff_coefficient_agrees A η u b hOne)
      have hCut := cutoff_equation (fun i => (hA i).1) hB hu huWeak η hη hηC hηU
      obtain ⟨Vword, hVzero, hVdata, hVEdges, _⟩ :=
        FourCoordinateCompactWeakDiracAllOrderRegularity.original_compact_weak_dirac_l2_direction_words
          A B hA hB hBC (Metric.ball c R) Metric.isOpen_ball A₀ ellipticity M hEll hM
          hSymbol hClose hBound (tsupport η) (cutoff u η)
          (fun x => coefficient A η x (u x)) hηC hηU (cutoff_support u η) hCut.1 hCut.2
          n Fword hRight hFdata hFEdges
      exact ⟨Vword, hVzero, hVdata, fun w i hw => hVEdges w i (Nat.le_of_lt_succ hw)⟩
  exact build r χ hχ hχC hχU

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracKernelWordRegularity
