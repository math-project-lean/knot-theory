import KnotHolonomy.ProofExecution20261113.OriginalUniformSpatialIncrementsOfEveryRescaledChartVelocityCoefficientOnTheWholeTimeStrip
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRelativeGaugeBetweenTwoSmoothPullbacksSuppliesEveryFrameIncrement
import KnotHolonomy.ProofExecution20261113.OriginalPointwiseCoreHolonomyInTwoEndpointFramesWithOneActualLocalDerivativeEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 135000000
set_option maxRecDepth 46000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113
open OriginalUniformSpatialIncrementsOfEveryRescaledChartVelocityCoefficientOnTheWholeTimeStrip OriginalTheActualRelativeGaugeBetweenTwoSmoothPullbacksSuppliesEveryFrameIncrement OriginalPointwiseCoreHolonomyInTwoEndpointFramesWithOneActualLocalDerivativeEstimate
set_option maxHeartbeats 376000000
set_option maxRecDepth 93000
set_option synthInstance.maxHeartbeats 2800000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges

/-- Take the finite maximum before any choice of local fields, frames
or solution of the time equation. The index set includes the two ends. -/
private theorem bound_for_all_ends (N : ℕ) (S : ℝ) (hS : 0 < S)
    (D : Fin (N + 2) → ℝ) :
    ∃ M : ℝ, 0 < M ∧ S ≤ M ∧ ∀ i, D i ≤ M := by
  obtain ⟨T, ht⟩ := (Set.finite_range D).bddAbove
  refine ⟨max S T, hS.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro i
  have hi : D i ∈ Set.range D := ⟨i, rfl⟩
  exact (ht hi).trans (le_max_right _ _)

/-- The relative gauges are exact and so are admissible at every
nonnegative tolerance in the approximation theorem. -/
private theorem exact_jump_at_larger_bound
    {E : Type} [NormedAddCommGroup E]
    {K : Set E} {p D M : ℝ} (hDM : D ≤ M)
    (G : E → Matrix2)
    (hall : ∀ ε : ℝ, 0 ≤ ε → ∀ W : E → Matrix2, (∀ x ∈ K, ‖W x - G x‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ D * (‖h‖ ^ p + ε)) ∧
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ D * (‖h‖ + ε)) ∧
        ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
          ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
            D * (‖h‖ * ‖k‖ ^ p + ε))
    (step : Prop) (ε : ℝ) (he : 0 ≤ ε) :
    (∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖G (x + h) - G x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
    (step →
      (∀ x ∈ K, ∀ h : E, x + h ∈ K →
        ‖G (x + h) - G x‖ ≤ M * (‖h‖ + ε)) ∧
      ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
        ‖(G ((x + k) + h) - G (x + k)) - (G (x + h) - G x)‖ ≤
          M * (‖h‖ * ‖k‖ ^ p + ε)) := by
  have hexact : ∀ x ∈ K, ‖G x - G x‖ ≤ ε := by
    intro x _
    rw [sub_self, norm_zero]
    exact he
  obtain ⟨hh, hl, hr⟩ := hall ε he G hexact
  have enlarge : ∀ z : ℝ, 0 ≤ z → D * (z + ε) ≤ M * (z + ε) :=
    fun _ hz => mul_le_mul_of_nonneg_right hDM (add_nonneg hz he)
  constructor
  · intro x hx h hxh
    exact (hh x hx h hxh).trans
      (enlarge _ (Real.rpow_nonneg (norm_nonneg h) p))
  · intro _
    constructor
    · intro x hx h hxh
      exact (hl x hx h hxh).trans (enlarge _ (norm_nonneg h))
    · intro x hx h k hxh hxk hxkh
      have hn : 0 ≤ ‖h‖ * ‖k‖ ^ p :=
        mul_nonneg (norm_nonneg h) (Real.rpow_nonneg (norm_nonneg k) p)
      exact (hr x hx h k hxh hxk hxkh).trans (enlarge _ hn)

/-- Transfer a predicate on whole matrix functions to the initial
jump and to each subsequent jump. In the terminal case the outgoing
frame is D, including for a path with only one chart. -/
private theorem read_the_endpoint_indices
    {E : Type} (N : ℕ) (B D : E → SU2) (F : ℕ → E → ℝ → SU2)
    (R : (E → Matrix2) → Prop) :
    let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F j x 1)
    let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F k x 0 else D x
    let g := fun j x r => (F j x r : Matrix2)
    let Q := fun x => g 0 x 0 * star (B x : Matrix2)
    let G := fun j x => (if j < N then g (j+1) x 0 else (D x : Matrix2)) * star (g j x 1)
    (∀ k ≤ N+1, R (fun x => (V₀ k x).val * star (U₀ k x).val)) →
      R Q ∧ ∀ j ≤ N, R (G j) := by
  intro U₀ V₀ g Q G hall
  constructor
  · have hinit : (fun x => (V₀ 0 x).val * star (U₀ 0 x).val) = Q := by
      funext x
      dsimp only [V₀]
      rw [ite_eq_left (Nat.zero_le N)]
      rfl
    rw [← hinit]
    exact hall 0 (Nat.zero_le _)
  · intro j hj
    have hnext : (fun x => (V₀ (j+1) x).val * star (U₀ (j+1) x).val) =
        G j := by
      funext x
      dsimp only [V₀, G]
      by_cases h : j < N
      · rw [ite_eq_left (show j + 1 ≤ N from h), ite_eq_left h]
      · rw [ite_eq_right (show ¬ j + 1 ≤ N from h), ite_eq_right h]
    rw [← hnext]
    exact hall (j+1) (Nat.succ_le_succ hj)


theorem smooth_local_reads_and_the_original_gauge_equations_give_the_uniform_holder_and_derivative_estimates_of_the_complete_path :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (N : ℕ) (p L : ℝ), 0 < p → p ≤ 1 → 0 ≤ L →
    ∀ (K : Set E), IsCompact K → Convex ℝ K →
    let I₀ := Icc (0 : ℝ) 1
    let K₀ := K ×ˢ I₀
    ∀ (Z : ℕ → Set (E × ℝ)) (q : ℕ → E × ℝ → F)
      (P : ℕ → (E × ℝ) × H → (E × ℝ) →L[ℝ] Matrix2),
    (∀ j ≤ N, IsOpen (Z j) ∧ K₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (q j) (Z j) ∧ ContDiffOn ℝ ∞ (P j) (Z j ×ˢ Set.univ)) →
    ∀ (Ω : ℕ → Set E) (q₀ q₁ : ℕ → E → F) (P₀ P₁ : ℕ → E × H → E →L[ℝ] Matrix2),
    (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (q₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (q₁ j) (Ω j) ∧
      ContDiffOn ℝ ∞ (P₀ j) (Ω j ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ (P₁ j) (Ω j ×ˢ Set.univ)) →
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (J : Set E) (nextStep : Prop),
    (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
      let control := fun (W : Set F) (a : F → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      ∀ w : ℕ → F → H, (∀ j ≤ N, control (q j '' K₀) (w j)) →
      let A := fun j (x : E) (r : ℝ) => P j ((x,r), w j (q j (x,r))) (0,1)
      ∀ t : ℕ → ℝ,
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
      ∀ (B D : E → SU2) (F₀ : ℕ → E → ℝ → SU2) (R : E → ℝ → Matrix2),
      let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F₀ j x 1)
      let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F₀ k x 0 else D x
      (∀ k ≤ N+1,
        ∃ (a b : F → H) (R₀ : E → E → Matrix2),
          control (q₀ k '' K) a ∧ control (q₁ k '' K) b ∧
          ∀ x ∈ K,
            let u := fun y => (U₀ k y).val
            let v := fun y => (V₀ k y).val
            DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
            ∀ h : E,
              fderiv ℝ u x h = u x * R₀ x h - P₀ k (x, a (q₀ k x)) h * u x ∧
              fderiv ℝ v x h = v x * R₀ x h - P₁ k (x, b (q₁ k x)) h * v x) →
      let g := fun j x r => (F₀ j x r : Matrix2)
      (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, HasDerivWithinAt (g j x)
        (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r) →
    ∀ (δ : ℕ → ℝ) (P₂ U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ n, ∀ x ∈ K, ∀ r ∈ I₀, ‖P₂ n x r - R x r‖ ≤ δ n) →
    let Y := fun n x => (D x : Matrix2) * U n x 1 * star (B x : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) := by
  intro E F H _ _ _ _ _ _ _ _ N p L hp hp1 hL K hc hv I₀ K₀ Z q P hchart
    Ω q₀ q₁ P₀ P₁ hend d hd
  obtain ⟨S, hs, hstrip⟩ :=
    one_bound_works_for_all_spatial_slices_and_approximations_of_the_actual_rescaled_coefficients
      N p L hp hp1 hL K hc hv Z q P hchart
  -- The endpoint equations use only the first two parts of the field
  -- control. In particular they need no bound on the common right term.
  let controlled := fun (X : Set F) (a : F → H) =>
    (∀ x ∈ X, ‖a x‖ ≤ L) ∧
    ∀ x ∈ X, ∀ y ∈ X, ‖a x - a y‖ ≤ L * dist x y ^ p
  have hsingle : ∀ i : Fin (N+2), ∃ D : ℝ,
      ∀ (a b : F → H), controlled (q₀ i.val '' K) a → controlled (q₁ i.val '' K) b →
      ∀ (U V : E → SU2) (R : E → E → Matrix2),
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ h : E,
          fderiv ℝ u x h = u x * R x h - P₀ i.val (x, a (q₀ i.val x)) h * u x ∧
          fderiv ℝ v x h = v x * R x h - P₁ i.val (x, b (q₁ i.val x)) h * v x) →
      ∀ ε : ℝ, 0 ≤ ε → ∀ W : E → Matrix2, (∀ x ∈ K, ‖W x - G x‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ D * (‖h‖ ^ p + ε)) ∧
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ D * (‖h‖ + ε)) ∧
        ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
          ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
            D * (‖h‖ * ‖k‖ ^ p + ε) := by
    intro i
    have hi : i.val ≤ N+1 := Nat.le_of_lt_succ i.isLt
    obtain ⟨ho, hsub, hq₀, hq₁, hP₀, hP₁⟩ := hend i.val hi
    obtain ⟨D, _, hframe⟩ :=
      the_frame_jump_at_a_shared_endpoint_has_the_three_spatial_bounds_for_every_approximation
        (Ω i.val) K ho hc hv hsub (q₀ i.val) (q₁ i.val) (P₀ i.val) (P₁ i.val)
        hq₀ hq₁ hP₀ hP₁ p L hp hp1 hL
    refine ⟨D, ?_⟩
    intro a b ha hb U V R u v G heq
    exact (hframe a b ha hb U V R heq).2.2
  choose T hT using hsingle
  obtain ⟨M, hm, hsm, htm⟩ := bound_for_all_ends N S hs T
  obtain ⟨C, hcpos, hcore⟩ :=
    each_corrected_core_path_has_a_limit_with_the_true_holder_and_derivative_estimates_on_every_buffer
      (E := E) N M hm.le p d hp hd
  refine ⟨C, hcpos, ?_⟩
  intro J nextStep hbuffer control w hw A t speed s ht₀ ht₁ ht B D F₀ R
    U₀ V₀ hends g hg δ P₂ U hδ hlim hU hP Y
  have hslices := hstrip M hsm nextStep w hw
  refine hcore K J nextStep hbuffer t ht₀ ht₁ ht B D F₀ R A hg
    δ P₂ U hδ hlim hU hP ?_
  intro ε he
  let input := fun (f : E → Matrix2) =>
    (∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖f (x + h) - f x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
    (nextStep →
      (∀ x ∈ K, ∀ h : E, x + h ∈ K →
        ‖f (x + h) - f x‖ ≤ M * (‖h‖ + ε)) ∧
      ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
        ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
          M * (‖h‖ * ‖k‖ ^ p + ε))
  have hall : ∀ k ≤ N+1,
      input (fun x => (V₀ k x).val * star (U₀ k x).val) := by
    intro k hk
    let i : Fin (N+2) := ⟨k, Nat.lt_succ_of_le hk⟩
    obtain ⟨a, b, R₀, ha, hb, heq⟩ := hends k hk
    have ha' : controlled (q₀ i.val '' K) a := ⟨ha.1, ha.2.1⟩
    have hb' : controlled (q₁ i.val '' K) b := ⟨hb.1, hb.2.1⟩
    have hrelative := hT i a b ha' hb' (U₀ k) (V₀ k) R₀ heq
    exact exact_jump_at_larger_bound (K := K) (p := p) (htm i)
      (fun x => (V₀ k x).val * star (U₀ k x).val)
      hrelative nextStep ε he
  obtain ⟨hq, hgj⟩ := read_the_endpoint_indices N B D F₀ input hall
  exact ⟨hq, hgj, hslices ε he⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges
