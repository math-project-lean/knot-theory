import KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges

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
open OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges
set_option maxHeartbeats 388000000
set_option maxRecDepth 98000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces

private theorem pick_piece_constants
    (N : ℕ) (Q : ℕ → ℝ → Prop)
    (h : ∀ j ≤ N, ∃ c : ℝ, 0 ≤ c ∧ Q j c) :
    ∃ c : ℕ → ℝ, (∀ j ≤ N, 0 ≤ c j) ∧
      ∀ j ≤ N, Q j (c j) := by
  let c : ℕ → ℝ := fun j =>
    if hj : j ≤ N then Classical.choose (h j hj) else 0
  have hspec : ∀ j ≤ N, 0 ≤ c j ∧ Q j (c j) := by
    intro j hj
    have hval : c j = Classical.choose (h j hj) := by
      simp [c, hj]
    rw [hval]
    exact Classical.choose_spec (h j hj)
  exact ⟨c, fun j hj => (hspec j hj).1, fun j hj => (hspec j hj).2⟩

private theorem multiply_error_sequence
    (δ : ℕ → ℝ) (D : ℝ)
    (hδ : ∀ n, 0 ≤ δ n)
    (ht : Tendsto δ atTop (𝓝 0))
    (hD : 0 < D) :
    (∀ n, 0 ≤ D * δ n) ∧
      Tendsto (fun n => D * δ n) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) :=
    tendsto_const_nhds
  refine ⟨fun n => mul_nonneg hD.le (hδ n), ?_⟩
  simpa only [mul_zero] using hc.mul ht

private theorem identify_the_derivative_on_each_piece
    {E : Type} (N : ℕ) (K : Set E) (I₀ : Set ℝ)
    (g A : ℕ → E → ℝ → Matrix2)
    (speed : ℕ → ℝ) (s : ℕ → ℝ → ℝ)
    (R : E → ℝ → Matrix2)
    (valid : ℕ → E → ℝ → Matrix2 → Prop)
    (hlocal : ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M : Matrix2,
        HasDerivWithinAt (g j x) (g j x r * M - A j x r * g j x r) I₀ r ∧
        valid j x r M)
    (hunique : ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀,
      ∀ M, valid j x r M → M = speed j • R x (s j r)) :
    ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀,
      HasDerivWithinAt (g j x)
        (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r := by
  intro j hj x hx r hr
  obtain ⟨M, hderiv, hcontrol⟩ := hlocal j hj x hx r hr
  have heq : M = speed j • R x (s j r) :=
    hunique j hj x hx r hr M hcontrol
  rw [heq] at hderiv
  exact hderiv

theorem the_rescaled_core_errors_and_two_actual_gauge_equations_suffice_for_the_complete_path_estimates :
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
      ∀ (B D : E → SU2) (F₀ : ℕ → E → ℝ → SU2),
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
    ∀ (δ : ℕ → ℝ) (P₂ U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j ≤ N, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M : Matrix2,
        HasDerivWithinAt (g j x) (g j x r * M - A j x r * g j x r) I₀ r ∧
        ∀ n, ‖speed j • P₂ n x (s j r) - M‖ ≤ C₀ * δ n) →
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
    Ω q₀ q₁ P₀ P₁ hends d hd
  obtain ⟨C, hC, hpath⟩ :=
    smooth_local_reads_and_the_original_gauge_equations_give_the_uniform_holder_and_derivative_estimates_of_the_complete_path
      N p L hp hp1 hL K hc hv Z q P hchart Ω q₀ q₁ P₀ P₁ hends d hd
  refine ⟨C, hC, ?_⟩
  intro J nextStep hJ control w hw A t speed s ht0 ht1 hpieces B D F₀ U₀ V₀
    hjumps g δ P₂ U hnonneg hδ hU herror Y
  let Q := fun (j : ℕ) (c : ℝ) =>
    ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M : Matrix2,
        HasDerivWithinAt (g j x) (g j x r * M - A j x r * g j x r) I₀ r ∧
          ∀ n, ‖speed j • P₂ n x (s j r) - M‖ ≤ c * δ n
  obtain ⟨C₀, hC₀, hlocal⟩ := pick_piece_constants N Q herror
  let valid := fun j x r (M : Matrix2) =>
    ∀ n, ‖speed j • P₂ n x (s j r) - M‖ ≤ C₀ j * δ n
  have hexists : ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M, valid j x r M := by
    intro j hj x hx r hr
    obtain ⟨M, _, hM⟩ := hlocal j hj x hx r hr
    exact ⟨M, hM⟩
  have hmaps : ∀ j ≤ N, 0 ≤ speed j ∧ MapsTo (s j) I₀ I₀ := by
    intro j hj
    obtain ⟨ha, _, _, _, hmap, _⟩ := hpieces j hj
    exact ⟨ha, hmap⟩
  let R := fun x r => limUnder atTop (fun n => P₂ n x r)
  obtain ⟨_, ⟨D₀, hD₀, huniform⟩, hunique⟩ :=
    the_same_velocity_limit_works_on_the_full_interval_and_identifies_every_rescaled_witness
      K N t ht0 ht1 hmaps C₀ δ P₂ hC₀ hnonneg hδ hexists
  have hderiv : ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀,
      HasDerivWithinAt (g j x)
        (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r :=
    identify_the_derivative_on_each_piece N K I₀ g A speed s R valid hlocal hunique
  obtain ⟨hpos, hlim⟩ :=
    multiply_error_sequence δ D₀ hnonneg hδ hD₀
  exact hpath J nextStep hJ w hw t ht0 ht1 hpieces B D F₀ R hjumps hderiv
    (fun n => D₀ * δ n) P₂ U hpos hlim hU huniform

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces
