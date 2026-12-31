import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces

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
open OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces
set_option maxHeartbeats 415000000
set_option maxRecDepth 115000
set_option synthInstance.maxHeartbeats 4200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts

universe u

private theorem simultaneously_on_initial_segment
    (N : ℕ) (R : ℕ → ℝ → Prop)
    (h : ∀ j ≤ N, ∀ᶠ L in atTop, R j L) :
    ∀ᶠ L in atTop, ∀ j ≤ N, R j L := by
  induction N with
  | zero =>
    refine (h 0 le_rfl).mono ?_
    intro L hL j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact hL
  | succ N ih =>
    have hprev := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    refine (hprev.and (h (N+1) le_rfl)).mono ?_
    intro L hL j hj
    rcases Nat.eq_or_lt_of_le hj with heq | hlt
    · subst j
      exact hL.2
    · exact hL.1 j (Nat.le_of_lt_succ hlt)

private theorem controls_on_compact_chart_images
    {X F H : Type} [TopologicalSpace X] [TopologicalSpace F]
    {Λ : Type u} (V : Λ → Set F)
    (a : Λ → ℕ → F → H) (control : ℝ → Set F → (F → H) → Prop)
    (ha : ∀ j (U : Set F), IsCompact U → U ⊆ V j →
      ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n))
    (N : ℕ) (i : ℕ → Λ) (K : Set X) (hc : IsCompact K)
    (Z : ℕ → Set X) (q : ℕ → X → F)
    (hq : ∀ j ≤ N, K ⊆ Z j ∧ ContinuousOn (q j) (Z j) ∧
      MapsTo (q j) (Z j) (V (i j))) :
    ∀ᶠ L : ℝ in atTop, ∀ j ≤ N, ∀ m, control L (q j '' K) (a (i j) m) := by
  refine simultaneously_on_initial_segment N
    (fun j L => ∀ m, control L (q j '' K) (a (i j) m)) ?_
  intro j hj
  obtain ⟨hsub, hcont, hmap⟩ := hq j hj
  have hcompact : IsCompact (q j '' K) :=
    hc.image_of_continuousOn (hcont.mono hsub)
  refine ha (i j) (q j '' K) hcompact ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hmap (hsub hx)

private theorem left_gauge_at_the_joint
    {E : Type} {Λ T : Type u}
    (b : Λ) (i : ℕ → Λ) (N : ℕ)
    (path : E → ℝ → T) (G : Λ → T → SU2)
    (t : ℕ → ℝ) (s : ℕ → ℝ → ℝ)
    (ht : t 0 = 0) (hs : ∀ j ≤ N, s j 1 = t (j+1))
    (k : ℕ) (hk : k ≤ N+1) :
    Nat.casesOn (motive := fun _ => E → SU2) k
      (fun x => G b (path x 0))
      (fun j x => G (i j) (path x (s j 1))) =
      (fun x => G (Nat.casesOn (motive := fun _ => Λ) k b i) (path x (t k))) := by
  cases k with
  | zero =>
    change (fun x => G b (path x 0)) = (fun x => G b (path x (t 0)))
    rw [ht]
  | succ j =>
    have hj : j ≤ N := Nat.le_of_succ_le_succ hk
    change (fun x => G (i j) (path x (s j 1))) =
      (fun x => G (i j) (path x (t (j+1))))
    rw [hs j hj]

private theorem right_gauge_at_the_joint
    {E : Type} {Λ T : Type u}
    (b : Λ) (i : ℕ → Λ) (N : ℕ)
    (path : E → ℝ → T) (G : Λ → T → SU2)
    (t : ℕ → ℝ) (s : ℕ → ℝ → ℝ)
    (ht : t (N+1) = 1) (hs : ∀ j ≤ N, s j 0 = t j)
    (k : ℕ) (hk : k ≤ N+1) :
    (fun x => if k ≤ N then G (i k) (path x (s k 0)) else G b (path x 1)) =
      (fun x => G (if k ≤ N then i k else b) (path x (t k))) := by
  funext x
  by_cases h : k ≤ N
  · rw [ite_eq_left h, ite_eq_left h, hs k h]
  · have hlast : k = N+1 := Nat.le_antisymm hk (Nat.lt_of_not_ge h)
    have hend : t k = 1 := (congrArg t hlast).trans ht
    rw [ite_eq_right h, ite_eq_right h, hend]

private theorem transport_both_joint_equations
    {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (q₀ q₁ : E → F) (P₀ P₁ : E × H → E →L[ℝ] Matrix2)
    (a₀ a₁ : F → H) (R₀ : E → E → Matrix2)
    (U₀ V₀ U₁ V₁ : E → SU2)
    (hu : U₀ = U₁) (hv : V₀ = V₁)
    (hl : ∀ x ∈ K,
      let u := fun y => (U₁ y).val
      DifferentiableAt ℝ u x ∧ ∀ h : E,
        fderiv ℝ u x h = u x * R₀ x h - P₀ (x, a₀ (q₀ x)) h * u x)
    (hr : ∀ x ∈ K,
      let v := fun y => (V₁ y).val
      DifferentiableAt ℝ v x ∧ ∀ h : E,
        fderiv ℝ v x h = v x * R₀ x h - P₁ (x, a₁ (q₁ x)) h * v x) :
    ∀ x ∈ K,
      let u := fun y => (U₀ y).val
      let v := fun y => (V₀ y).val
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
      ∀ h : E,
        fderiv ℝ u x h = u x * R₀ x h - P₀ (x, a₀ (q₀ x)) h * u x ∧
        fderiv ℝ v x h = v x * R₀ x h - P₁ (x, a₁ (q₁ x)) h * v x := by
  subst U₁
  subst V₁
  intro x hx
  obtain ⟨hdu, heu⟩ := hl x hx
  obtain ⟨hdv, hev⟩ := hr x hx
  exact ⟨hdu, hdv, fun h => ⟨heu h, hev h⟩⟩

theorem the_same_bound_controls_every_connection_index_from_the_finitely_many_actual_chart_images_and_joints :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ {Λ T : Type u} (V : Λ → Set F) (b : Λ) (i : ℕ → Λ)
      (N : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
    let left := fun j => Nat.casesOn j b i
    let right := fun j => if j ≤ N then i j else b
    ∀ (K : Set E), IsCompact K → Convex ℝ K →
    let I₀ := Icc (0 : ℝ) 1
    let K₀ := K ×ˢ I₀
    ∀ (Z : ℕ → Set (E × ℝ)) (q : ℕ → E × ℝ → F)
      (P : ℕ → (E × ℝ) × H → (E × ℝ) →L[ℝ] Matrix2),
    (∀ j ≤ N, IsOpen (Z j) ∧ K₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (V (i j)) ∧
       ContDiffOn ℝ ∞ (P j) (Z j ×ˢ Set.univ)) →
    ∀ (Ω : ℕ → Set E) (q₀ q₁ : ℕ → E → F) (P₀ P₁ : ℕ → E × H → E →L[ℝ] Matrix2),
    (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (q₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (q₁ j) (Ω j) ∧
      MapsTo (q₀ j) (Ω j) (V (left j)) ∧ MapsTo (q₁ j) (Ω j) (V (right j)) ∧
      ContDiffOn ℝ ∞ (P₀ j) (Ω j ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ (P₁ j) (Ω j ×ˢ Set.univ)) →
    ∀ (a : Λ → ℕ → F → H) (nextStep : Prop),
      let control := fun (L : ℝ) (W : Set F) (a : F → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set F), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ J : Set E, (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
    ∀ (path : E → ℝ → T) (t : ℕ → ℝ),
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
    ∀ (m : ℕ) (G : Λ → T → SU2),
      let A := fun j (x : E) (r : ℝ) => P j ((x,r), a (i j) m (q j (x,r))) (0,1)
      let test := fun (k : ℕ) (j : Λ) (q' : E → F) (P' : E × H → E →L[ℝ] Matrix2)
          (R₀ : E → E → Matrix2) =>
        let u := fun y => (G j (path y (t k))).val
        ∀ x ∈ K, DifferentiableAt ℝ u x ∧ ∀ h : E,
          fderiv ℝ u x h = u x * R₀ x h - P' (x, a j m (q' x)) h * u x
      (∀ k ≤ N+1, ∃ R₀ : E → E → Matrix2,
        test k (left k) (q₀ k) (P₀ k) R₀ ∧ test k (right k) (q₁ k) (P₁ k) R₀) →
      let g := fun j x r => (G (i j) (path x (s j r)) : Matrix2)
    ∀ (δ : ℕ → ℝ) (P₂ U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j ≤ N, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M : Matrix2,
        HasDerivWithinAt (g j x) (g j x r * M - A j x r * g j x r) I₀ r ∧
        ∀ n, ‖speed j • P₂ n x (s j r) - M‖ ≤ C₀ * δ n) →
    let Y := fun n x => (G b (path x 1) : Matrix2) * U n x 1 * star (G b (path x 0) : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) := by
  intro E F H _ _ _ _ _ _ _ _ Λ T V b i N p hp hp1 left right K hc hv I₀ K₀
    Z q P hpieces Ω q₀ q₁ P₀ P₁ hjoints a nextStep control ha d hd
  have hc₀ : IsCompact K₀ := hc.prod isCompact_Icc
  have hstrip : ∀ᶠ L : ℝ in atTop, ∀ j ≤ N, ∀ m,
      control L (q j '' K₀) (a (i j) m) := by
    refine controls_on_compact_chart_images V a control ha N i K₀ hc₀ Z q ?_
    intro j hj
    obtain ⟨_, hsub, hq, hmap, _⟩ := hpieces j hj
    exact ⟨hsub, hq.continuousOn, hmap⟩
  have hleft : ∀ᶠ L : ℝ in atTop, ∀ k ≤ N+1, ∀ m,
      control L (q₀ k '' K) (a (left k) m) := by
    refine controls_on_compact_chart_images V a control ha (N+1) left K hc Ω q₀ ?_
    intro k hk
    obtain ⟨_, hsub, hq, _, hmap, _, _, _⟩ := hjoints k hk
    exact ⟨hsub, hq.continuousOn, hmap⟩
  have hright : ∀ᶠ L : ℝ in atTop, ∀ k ≤ N+1, ∀ m,
      control L (q₁ k '' K) (a (right k) m) := by
    refine controls_on_compact_chart_images V a control ha (N+1) right K hc Ω q₁ ?_
    intro k hk
    obtain ⟨_, hsub, _, hq, _, hmap, _, _⟩ := hjoints k hk
    exact ⟨hsub, hq.continuousOn, hmap⟩
  obtain ⟨L, hL, hw, ha₀, ha₁⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hstrip.and (hleft.and hright))).exists
  have hZ : ∀ j ≤ N, IsOpen (Z j) ∧ K₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (q j) (Z j) ∧
      ContDiffOn ℝ ∞ (P j) (Z j ×ˢ Set.univ) := by
    intro j hj
    obtain ⟨ho, hsub, hq, _, hP⟩ := hpieces j hj
    exact ⟨ho, hsub, hq, hP⟩
  have hΩ : ∀ k ≤ N+1, IsOpen (Ω k) ∧ K ⊆ Ω k ∧
      ContDiffOn ℝ ∞ (q₀ k) (Ω k) ∧ ContDiffOn ℝ ∞ (q₁ k) (Ω k) ∧
      ContDiffOn ℝ ∞ (P₀ k) (Ω k ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (P₁ k) (Ω k ×ˢ Set.univ) := by
    intro k hk
    obtain ⟨ho, hsub, hl, hr, _, _, hP₀, hP₁⟩ := hjoints k hk
    exact ⟨ho, hsub, hl, hr, hP₀, hP₁⟩
  obtain ⟨C, hC, hpath⟩ :=
    the_rescaled_core_errors_and_two_actual_gauge_equations_suffice_for_the_complete_path_estimates
      N p L hp hp1 hL K hc hv Z q P hZ Ω q₀ q₁ P₀ P₁ hΩ d hd
  refine ⟨C, hC, ?_⟩
  intro J hJ path t speed s ht0 ht1 hs m G A test htest g δ P₂ U hnonneg hδ hU herror Y
  let w := fun j => a (i j) m
  let B := fun x => G b (path x 0)
  let D := fun x => G b (path x 1)
  let F₀ := fun j x r => G (i j) (path x (s j r))
  let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F₀ j x 1)
  let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F₀ k x 0 else D x
  have hs₀ : ∀ j ≤ N, s j 0 = t j := fun j hj => (hs j hj).2.2.1
  have hs₁ : ∀ j ≤ N, s j 1 = t (j+1) := fun j hj => (hs j hj).2.2.2.1
  refine hpath J nextStep hJ w (fun j hj => hw j hj m) t ht0 ht1 hs B D F₀
    ?_ δ P₂ U hnonneg hδ hU herror
  intro k hk
  obtain ⟨R₀, hl, hr⟩ := htest k hk
  refine ⟨a (left k) m, a (right k) m, R₀, ha₀ k hk m, ha₁ k hk m, ?_⟩
  have hu : U₀ k = (fun y => G (left k) (path y (t k))) :=
    left_gauge_at_the_joint b i N path G t s ht0 hs₁ k hk
  have hv' : V₀ k = (fun y => G (right k) (path y (t k))) :=
    right_gauge_at_the_joint b i N path G t s ht1 hs₀ k hk
  exact transport_both_joint_equations K (q₀ k) (q₁ k) (P₀ k) (P₁ k)
    (a (left k) m) (a (right k) m) R₀ (U₀ k) (V₀ k)
    (fun y => G (left k) (path y (t k)))
    (fun y => G (right k) (path y (t k)))
    hu hv' hl hr

end KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
