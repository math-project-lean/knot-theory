import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces
import KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSubdivisionGivesTheThirdOrderIncrementOfTheTrueTransportInTheTwoEndpointFrames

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
open private controls_on_compact_chart_images left_gauge_at_the_joint right_gauge_at_the_joint transport_both_joint_equations from KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
open private rescaled_to_true from KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSubdivisionGivesTheThirdOrderIncrementOfTheTrueTransportInTheTwoEndpointFrames
set_option maxHeartbeats 660000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5600000
set_option synthInstance.maxSize 5700

namespace KnotHolonomy.ProofExecution20261113.OriginalBothOrderBoundsForOneTrueOpenPathWithDifferentEndpointCharts

universe u

theorem one_open_path_with_two_endpoint_charts_has_all_the_low_bounds_and_the_final_mixed_increment :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ {Λ T : Type u} (V : Λ → Set F) (b e : Λ) (i : ℕ → Λ)
      (N : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
    let left := fun j => Nat.casesOn j b i
    let right := fun j => if j ≤ N then i j else e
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
    ∀ (a : Λ → ℕ → F → H) (nextStep lastStep : Prop),
      let control := fun (L : ℝ) (W : Set F) (a : F → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set F), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set F) (p : ℝ) (a : F → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let high := fun (L : ℝ) (W : Set F) (a : F → H) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
    (lastStep → ∀ j (U : Set F), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, high L U (a j n)) →
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∀ d : ℝ, 0 < d → ∃ C C₃ : ℝ, 0 < C ∧ 0 < C₃ ∧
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
    let Y := fun n x => (G e (path x 1) : Matrix2) * U n x 1 * star (G b (path x 0) : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) ∧
          (lastStep → third C₃ f) := by
  intro E F H _ _ _ _ _ _ _ _ _ Λ T V b e i N p hp hp1 left right K hc hv I₀ K₀
    Z q P hpieces Ω q₀ q₁ P₀ P₁ hjoints a nextStep lastStep control ha controlled high hhigh diff third d hd
  have hc₀ : IsCompact K₀ := hc.prod isCompact_Icc

  let both := fun (L : ℝ) (W : Set F) (w : F → H) =>
    control L W w ∧ (lastStep → high L W w)
  have hall : ∀ j (W : Set F), IsCompact W → W ⊆ V j →
      ∀ᶠ L : ℝ in atTop, ∀ n, both L W (a j n) := by
    intro j W hW hsub
    by_cases h : lastStep
    · refine ((ha j W hW hsub).and (hhigh h j W hW hsub)).mono ?_
      intro L hL n
      exact ⟨hL.1 n, fun _ => hL.2 n⟩
    · refine (ha j W hW hsub).mono ?_
      intro L hL n
      exact ⟨hL n, fun h' => (h h').elim⟩
  have hstrip : ∀ᶠ L : ℝ in atTop, ∀ j ≤ N, ∀ m,
      both L (q j '' K₀) (a (i j) m) := by
    refine controls_on_compact_chart_images V a both hall N i K₀ hc₀ Z q ?_
    intro j hj
    obtain ⟨_, hsub, hq, hmap, _⟩ := hpieces j hj
    exact ⟨hsub, hq.continuousOn, hmap⟩
  have hleft : ∀ᶠ L : ℝ in atTop, ∀ k ≤ N+1, ∀ m,
      both L (q₀ k '' K) (a (left k) m) := by
    refine controls_on_compact_chart_images V a both hall (N+1) left K hc Ω q₀ ?_
    intro k hk
    obtain ⟨_, hsub, hq, _, hmap, _, _, _⟩ := hjoints k hk
    exact ⟨hsub, hq.continuousOn, hmap⟩
  have hright : ∀ᶠ L : ℝ in atTop, ∀ k ≤ N+1, ∀ m,
      both L (q₁ k '' K) (a (right k) m) := by
    refine controls_on_compact_chart_images V a both hall (N+1) right K hc Ω q₁ ?_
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

  obtain ⟨C', hC', hpath'⟩ :=
    rescaled_to_true N L hL K hc hv Z q P hZ Ω q₀ q₁ P₀ P₁ hΩ d hd
  have hchoose : ∃ C₃ : ℝ, 0 < C₃ ∧ (lastStep → C₃ = C') := by
    by_cases h : lastStep
    · exact ⟨C', hC', fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h' => (h h').elim⟩
  obtain ⟨C₃, hC₃, heq⟩ := hchoose
  refine ⟨C, C₃, hC, hC₃, ?_⟩
  intro J hJ path t speed s ht0 ht1 hs m G A test htest g δ P₂ U hnonneg hδ hU herror Y
  let w := fun j => a (i j) m
  let B := fun x => G b (path x 0)
  let D := fun x => G e (path x 1)
  let F₀ := fun j x r => G (i j) (path x (s j r))
  let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F₀ j x 1)
  let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F₀ k x 0 else D x
  have hs₀ : ∀ j ≤ N, s j 0 = t j := fun j hj => (hs j hj).2.2.1
  have hs₁ : ∀ j ≤ N, s j 1 = t (j+1) := fun j hj => (hs j hj).2.2.2.1

  have hjoint : ∀ k ≤ N+1, ∃ R₀ : E → E → Matrix2, ∀ x ∈ K,
      let u := fun y => (U₀ k y).val
      let v := fun y => (V₀ k y).val
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
      ∀ h : E,
        fderiv ℝ u x h = u x * R₀ x h - P₀ k (x, a (left k) m (q₀ k x)) h * u x ∧
        fderiv ℝ v x h = v x * R₀ x h - P₁ k (x, a (right k) m (q₁ k x)) h * v x := by
    intro k hk
    obtain ⟨R₀, hl, hr⟩ := htest k hk
    refine ⟨R₀, ?_⟩
    have hu : U₀ k = (fun y => G (left k) (path y (t k))) :=
      left_gauge_at_the_joint b i N path G t s ht0 hs₁ k hk
    have hv' : V₀ k = (fun y => G (right k) (path y (t k))) :=
      right_gauge_at_the_joint e i N path G t s ht1 hs₀ k hk
    exact transport_both_joint_equations K (q₀ k) (q₁ k) (P₀ k) (P₁ k)
      (a (left k) m) (a (right k) m) R₀ (U₀ k) (V₀ k)
      (fun y => G (left k) (path y (t k)))
      (fun y => G (right k) (path y (t k)))
      hu hv' hl hr

  obtain ⟨f, hf, hnorm, hhold, hnext⟩ :=
    hpath J nextStep hJ w (fun j hj => (hw j hj m).1) t ht0 ht1 hs B D F₀
      (fun k hk => (hjoint k hk).elim fun R hR =>
        ⟨a (left k) m, a (right k) m, R, (ha₀ k hk m).1, (ha₁ k hk m).1, hR⟩)
      δ P₂ U hnonneg hδ hU herror
  refine ⟨f, hf, hnorm, hhold, hnext, ?_⟩
  intro hlast
  obtain ⟨f', hf', _, _, _, _, hthird⟩ :=
    hpath' J hJ w (fun j hj => (hw j hj m).2 hlast) t ht0 ht1 hs B D F₀
      (fun k hk => (hjoint k hk).elim fun R hR =>
        ⟨a (left k) m, a (right k) m, R, (ha₀ k hk m).2 hlast, (ha₁ k hk m).2 hlast, hR⟩)
      δ P₂ U hnonneg hδ hU herror
  have hagree : ∀ z ∈ K, f z = f' z :=
    fun z hz => tendsto_nhds_unique (hf z hz) (hf' z hz)
  intro x hx y hy h v hv₁ hxh hyh hxv hyv hxvh hyvh
  dsimp only [diff]
  rw [heq hlast, hagree _ hxvh, hagree _ hxv, hagree _ hyvh, hagree _ hyv,
      hagree _ hxh, hagree _ hx, hagree _ hyh, hagree _ hy]
  exact hthird x hx y hy h v hv₁ hxh hyh hxv hyv hxvh hyvh

end KnotHolonomy.ProofExecution20261113.OriginalBothOrderBoundsForOneTrueOpenPathWithDifferentEndpointCharts
