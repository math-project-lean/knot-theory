import KnotHolonomy.ProofExecution20261113.OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants
import KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 39000000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants
open KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives
set_option maxHeartbeats 57000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondDerivativesConvergeLocallyUnderMixedBoundsForTheSameNormalizedDifferences

section Transfer

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- At a fixed pair of points, the common bound is closed under convergence.
No regularity assumption on the limit function is required here. -/
private theorem pair_limit
    {U V : Set E} (hUV : U ⊆ V)
    {a : ℕ → E → F} {b : E → F}
    (hu : TendstoUniformlyOn a b atTop V)
    {s L : ℝ}
    (hb : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
      ‖a n x - a n y‖ ≤ L * dist x y ^ s) :
    ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ L * dist x y ^ s := by
  intro x hx y hy
  have hxlim : Tendsto (fun n => a n x) atTop (𝓝 (b x)) :=
    hu.tendsto_at (hUV hx)
  have hylim : Tendsto (fun n => a n y) atTop (𝓝 (b y)) :=
    hu.tendsto_at (hUV hy)
  exact le_of_tendsto' (hxlim.sub hylim).norm (fun n => hb n x hx y hy)

/-- Transfer both hypotheses to one operator-valued sequence. The two conclusions
use the same local derivative witness for each index. -/
private theorem sequence_estimates
    (U : Set E) (p q d M A : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (u : ℕ → E → F) :
    let V := {y : E | ∃ x ∈ U, ∃ h : E, ‖h‖ ≤ 2*d ∧ y = x + h}
    let D := fun n => fderiv ℝ (u n)
    let Q := fun n (v x : E) => ‖v‖⁻¹ • (u n (x + v) - u n x)
    (∀ n, ∀ x ∈ V, HasFDerivAt (u n) (D n x) x ∧ ‖D n x‖ ≤ M) →
    (∀ n, ∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(Q n v ((x + k) + h) - Q n v (x + k)) - (Q n v (x + h) - Q n v x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ q) →
    (∀ s L : ℝ, 0 < s → 0 ≤ L →
      (∀ n, ∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ y ∈ U,
        ‖Q n v x - Q n v y‖ ≤ L * dist x y ^ s) →
      ∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖D n x - D n y‖ ≤ L * dist x y ^ s) ∧
    (∀ n, ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(D n ((x + k) + h) - D n (x + k)) - (D n (x + h) - D n x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ q) := by
  intro V D Q hdiff hmixed
  have transfer := fun n : ℕ =>
    the_real_normalized_translates_give_both_the_holder_and_mixed_bounds_of_the_frechet_derivative
      U d M hd hM (u n) (hdiff n)
  constructor
  · intro s L hs hL hpair n
    exact (transfer n).2.2.1 s L hs hL (hpair n)
  · intro n
    exact (transfer n).2.2.2 p q A hp hq hA (hmixed n)

/-- Quantify the constant before the sequence. Below the threshold only
the unconditional pair estimate is used, so any positive constant works. -/
private theorem second_order_constant
    [CompleteSpace F] (U : Set E) (p q d M A : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ (1 < p + q →
      ∀ (D : ℕ → E → E →L[ℝ] F) (R : E → E →L[ℝ] F),
      let V := {y : E | ∃ x ∈ U, ∃ h : E, ‖h‖ ≤ 2*d ∧ y = x + h}
      (∀ n, ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → ‖D n (x + h)‖ ≤ M) →
      (∀ n, ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
        ‖(D n ((x + k) + h) - D n (x + k)) - (D n (x + h) - D n x)‖ ≤
          A * ‖h‖ ^ p * ‖k‖ ^ q) →
      TendstoUniformlyOn D R atTop V →
      let regular := fun g : E → E →L[ℝ] F =>
        (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ C ∧
          ∀ h : E, ‖h‖ ≤ d →
            ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ C * ‖h‖ ^ (p + q)) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * dist x y ^ (p + q - 1)
      (∀ n, regular (D n)) ∧ regular R ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (D n)) (fderiv ℝ R) atTop U) := by
  by_cases h : 1 < p + q
  · obtain ⟨C, hC, hreg⟩ :=
      uniform_convergence_on_the_buffer_and_superlinear_mixed_increments_control_the_actual_limit_derivative
        (E := E) (F := E →L[ℝ] F) p q d M A hp hq h hd hM hA
    refine ⟨C, hC, ?_⟩
    intro _ D R V hbound hmixed hu
    obtain ⟨hseq, hlimit, hconv, _⟩ := hreg U D R hbound hmixed hu
    exact ⟨hseq, hlimit, hconv⟩
  · exact ⟨1, one_pos, fun h' => (h h').elim⟩

end Transfer

theorem the_actual_first_derivatives_inherit_the_increment_gain_and_the_second_derivatives_converge_uniformly :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (U : Set E) (p q d M A : ℝ), 0 < p → 0 < q → 0 < d → 0 ≤ M → 0 ≤ A →
      let V := {y : E | ∃ x ∈ U, ∃ h : E, ‖h‖ ≤ 2*d ∧ y = x + h}
      ∃ C : ℝ, 0 < C ∧
      ∀ (u : ℕ → E → F) (b : E → F),
        let D := fun n => fderiv ℝ (u n)
        let R := fderiv ℝ b
        let Q := fun n (v x : E) => ‖v‖⁻¹ • (u n (x + v) - u n x)
        (∀ n, ∀ x ∈ V, HasFDerivAt (u n) (D n x) x ∧ ‖D n x‖ ≤ M) →
        TendstoUniformlyOn D R atTop V →
        (∀ n, ∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(Q n v ((x + k) + h) - Q n v (x + k)) - (Q n v (x + h) - Q n v x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ q) →
        (∀ (s L : ℝ), 0 < s → 0 ≤ L →
          (∀ n, ∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ y ∈ U,
            ‖Q n v x - Q n v y‖ ≤ L * dist x y ^ s) →
          (∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖D n x - D n y‖ ≤ L * dist x y ^ s) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖R x - R y‖ ≤ L * dist x y ^ s) ∧
        (1 < p + q →
          let regular := fun g : E → E →L[ℝ] F =>
            (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ C * ‖h‖ ^ (p + q)) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * dist x y ^ (p + q - 1)
          (∀ n, regular (D n)) ∧ regular R ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (D n)) (fderiv ℝ R) atTop U) := by
  intro E F _ _ _ _ _ U p q d M A hp hq hd hM hA V
  obtain ⟨C, hC, hsecond⟩ :=
    second_order_constant (F := F) U p q d M A hp hq hd hM hA
  refine ⟨C, hC, ?_⟩
  intro u b D R Q hdiff hu hmixed
  have hUV : U ⊆ V := by
    intro x hx
    have hz : ‖(0 : E)‖ ≤ 2*d := by
      rw [norm_zero]
      exact mul_nonneg (by norm_num) hd.le
    exact ⟨x, hx, 0, hz, (add_zero x).symm⟩
  obtain ⟨hpairs, hinc⟩ :=
    sequence_estimates U p q d M A hp hq hd hM hA u hdiff hmixed
  constructor
  · intro s L hs hL hQ
    have hD : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
        ‖D n x - D n y‖ ≤ L * dist x y ^ s :=
      hpairs s L hs hL hQ
    exact ⟨hD, pair_limit hUV hu hD⟩
  · intro hgain
    have hbound : ∀ n, ∀ x ∈ U, ∀ h : E, ‖h‖ ≤ 2*d → ‖D n (x + h)‖ ≤ M := by
      intro n x hx h hh
      have hmem : x + h ∈ V := ⟨x, hx, h, hh, rfl⟩
      exact (hdiff n (x + h) hmem).2
    exact hsecond hgain D R hbound hinc hu

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondDerivativesConvergeLocallyUnderMixedBoundsForTheSameNormalizedDifferences
