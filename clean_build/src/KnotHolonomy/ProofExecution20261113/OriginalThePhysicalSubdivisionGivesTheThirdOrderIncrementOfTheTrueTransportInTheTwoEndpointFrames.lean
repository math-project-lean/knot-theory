import KnotHolonomy.ProofExecution20261113.OriginalTheActualTransportLimitHasBothFirstDerivativesAndTheThirdIncrementAcrossEveryChartChange
import KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces
import KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
import KnotHolonomy.ProofExecution20261113.OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
set_option maxHeartbeats 331000000
set_option maxRecDepth 97000
open OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
set_option maxHeartbeats 621000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 5000000
open OriginalTheActualTransportLimitHasBothFirstDerivativesAndTheThirdIncrementAcrossEveryChartChange OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
open private pick_piece_constants multiply_error_sequence identify_the_derivative_on_each_piece from KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedEndpointHasTheCommonLocalEstimatesFromSeparateErrorsOnTheFiniteTimePieces
open private controls_on_compact_chart_images left_gauge_at_the_joint right_gauge_at_the_joint transport_both_joint_equations from KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
open private smooth_chart_reads_on_parameter_domain joint_equation_in_one_chart time_equation_in_one_chart from KnotHolonomy.ProofExecution20261113.OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember
set_option maxHeartbeats 761000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSubdivisionGivesTheThirdOrderIncrementOfTheTrueTransportInTheTwoEndpointFrames

universe u

private theorem rescaled_to_true :
∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L →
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
    ∀ J : Set E,
    (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (W : Set F) (p : ℝ) (a : F → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let control := fun (W : Set F) (a : F → H) =>
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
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
            let u := fun y => ((U₀ k y).val : Matrix2)
            let v := fun y => ((V₀ k y).val : Matrix2)
            DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
            ∀ h : E,
              fderiv ℝ u x h = u x * R₀ x h - P₀ k (x, a (q₀ k x)) h * u x ∧
              fderiv ℝ v x h = v x * R₀ x h - P₁ k (x, b (q₁ k x)) h * v x) →
      let g := fun j x r => ((F₀ j x r).val : Matrix2)
    ∀ (δ : ℕ → ℝ) (P₂ U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j ≤ N, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ K, ∀ r ∈ I₀,
      ∃ M : Matrix2,
        HasDerivWithinAt (g j x) (g j x r * M - A j x r * g j x r) I₀ r ∧
        ∀ n, ‖speed j • P₂ n x (s j r) - M‖ ≤ C₀ * δ n) →
    let Y := fun n x => ((D x).val : Matrix2) * U n x 1 * star ((B x).val : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
      (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y) ∧
      (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
      (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y) ∧
      third C f := by
  intro E F H _ _ _ _ _ _ _ _ _ N L hL K hc hv I₀ K₀ Z q P hchart
    Ω q₀ q₁ P₀ P₁ hends d hd
  obtain ⟨C, hC, hpath⟩ :=
    the_actual_limit_of_the_path_in_the_two_endpoint_frames_has_the_complete_estimates_from_the_chosen_second_order_rows
      N L hL K hc hv Z q P hchart Ω q₀ q₁ P₀ P₁ hends d hd
  refine ⟨C, hC, ?_⟩
  intro J hJ controlled control diff third w hw A t speed s ht0 ht1 hpieces B D F₀ U₀ V₀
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
  exact hpath J hJ w hw t ht0 ht1 hpieces B D F₀ R hjumps hderiv
    (fun n => D₀ * δ n) P₂ U hpos hlim hU huniform

private theorem all_joints :
∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ {Λ T : Type u} (V : Λ → Set F) (b : Λ) (i : ℕ → Λ)
      (N : ℕ),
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
    ∀ (a : Λ → ℕ → F → H),
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set F) (p : ℝ) (a : F → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let control := fun (L : ℝ) (W : Set F) (a : F → H) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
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
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let Y := fun n x => (G b (path x 1) : Matrix2) * U n x 1 * star (G b (path x 0) : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
      (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y) ∧
      (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
      (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y) ∧
      third C f := by
  intro E F H _ _ _ _ _ _ _ _ _ Λ T V b i N left right K hc hv I₀ K₀
    Z q P hpieces Ω q₀ q₁ P₀ P₁ hjoints a controlled control ha d hd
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
    rescaled_to_true
      N L hL K hc hv Z q P hZ Ω q₀ q₁ P₀ P₁ hΩ d hd
  refine ⟨C, hC, ?_⟩
  intro J hJ path t speed s ht0 ht1 hs m G A test htest g δ P₂ U hnonneg hδ hU herror diff third Y
  let w := fun j => a (i j) m
  let B := fun x => G b (path x 0)
  let D := fun x => G b (path x 1)
  let F₀ := fun j x r => G (i j) (path x (s j r))
  let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F₀ j x 1)
  let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F₀ k x 0 else D x
  have hs₀ : ∀ j ≤ N, s j 0 = t j := fun j hj => (hs j hj).2.2.1
  have hs₁ : ∀ j ≤ N, s j 1 = t (j+1) := fun j hj => (hs j hj).2.2.2.1
  refine hpath J hJ w (fun j hj => hw j hj m) t ht0 ht1 hs B D F₀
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

theorem the_same_physical_chart_data_control_the_complete_path_with_its_velocity_limit_and_the_third_increment_at_once :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    ∀ (a : Λ → ℕ → Model 4 → H),
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set (Model 4)) (p : ℝ) (a : Model 4 → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let control := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
    (∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    ∀ (K : Set (Model 4)) (k : Fin X.arity) (z : Model 4 → Model 4)
      (b : Λ) (N : ℕ) (t : ℕ → ℝ) (i : ℕ → Λ)
      (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (x : Model 4) (r : ℝ) => X.Q k (z x,r)
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b i
        let right := fun j => if j ≤ N then i j else b
        let joint := fun j x => path x (t j)
        IsCompact K → Convex ℝ K → t 0 = 0 → t (N+1) = 1 →
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) →
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) →
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ J : Set (Model 4), (∀ x ∈ J, ∀ h : Model 4, ‖h‖ ≤ 2*d → x+h ∈ K) →
    ∀ (m : ℕ) (g : Λ → P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (U : ℕ → Model 4 → ℝ → Matrix2),
    let R := fun (q : P S) (u : TangentSpace (𝓡 4) q) n => cutColumnMatrix E X.frameChart θ (A n) q u
    let P₂ := fun n x r => R (path x r) (realCurveTangent (𝓡 4) (path x) r) n
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j,
      let ψ := (χ j).symm
      let G := fun w => (g j (ψ w) : Matrix2)
      let L := fun w => P₀ j (w, a j m (Y j w))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let diff := fun (f : Model 4 → Matrix2) (x y h : Model 4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : Model 4 → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : Model 4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let Y := fun n x => (g b (path x 1) : Matrix2) * U n x 1 * star (g b (path x 0) : Matrix2)
    ∃ f : Model 4 → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
      (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y) ∧
      (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
      (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y) ∧
      third C f := by
  intro Knot disk ν omega S X θ E Λ H _ _ _ c D V D₀ Y P₀ χ O hdata
    a controlled control ha K k z b N t i Z Ω I₀ path speed s q left right joint
    hc hv ht0 ht1 hs hstrip hjoints d hd
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let φ := fun j => χ (i j) ∘ q j
  let φ₀ := fun j => χ (left j) ∘ joint j
  let φ₁ := fun j => χ (right j) ∘ joint j
  let w := fun j => Y (i j) ∘ φ j
  let w₀ := fun j => Y (left j) ∘ φ₀ j
  let w₁ := fun j => Y (right j) ∘ φ₁ j
  let Q := fun j (v : (Model 4 × ℝ) × H) =>
    (P₀ (i j) (φ j v.1, v.2)).comp (fderiv ℝ (φ j) v.1)
  let Q₀ := fun j (v : Model 4 × H) =>
    (P₀ (left j) (φ₀ j v.1, v.2)).comp (fderiv ℝ (φ₀ j) v.1)
  let Q₁ := fun j (v : Model 4 × H) =>
    (P₀ (right j) (φ₁ j v.1, v.2)).comp (fderiv ℝ (φ₁ j) v.1)
  have hZ : ∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (w j) (Z j) ∧ MapsTo (w j) (Z j) (V (i j)) ∧
      ContDiffOn ℝ ∞ (Q j) (Z j ×ˢ Set.univ) := by
    intro j hj
    obtain ⟨ho, hsub, hq, hm⟩ := hstrip j hj
    have hc' : IsCompact (K ×ˢ I₀) := hc.prod isCompact_Icc
    refine ⟨ho, hsub, ?_⟩
    exact smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
      (i j) (Z j) (K ×ˢ I₀) (q j) ho hc' hsub hq hm
  have hΩ : ∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (w₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (w₁ j) (Ω j) ∧
      MapsTo (w₀ j) (Ω j) (V (left j)) ∧ MapsTo (w₁ j) (Ω j) (V (right j)) ∧
      ContDiffOn ℝ ∞ (Q₀ j) (Ω j ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Q₁ j) (Ω j ×ˢ Set.univ) := by
    intro j hj
    obtain ⟨ho, hsub, hq, hl, hr⟩ := hjoints j hj
    obtain ⟨hs₀, hm₀, hQ₀⟩ :=
      smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
        (left j) (Ω j) K (joint j) ho hc hsub hq hl
    obtain ⟨hs₁, hm₁, hQ₁⟩ :=
      smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
        (right j) (Ω j) K (joint j) ho hc hsub hq hr
    exact ⟨ho, hsub, hs₀, hs₁, hm₀, hm₁, hQ₀, hQ₁⟩
  obtain ⟨C, hC, hpath⟩ :=
    all_joints
      (E := Model 4) (F := Model 4) (H := H) (Λ := Λ) (T := ULift.{u} (P S))
      V b i N K hc hv Z w Q hZ Ω w₀ w₁ Q₀ Q₁ hΩ
      a ha d hd
  refine ⟨C, hC, ?_⟩
  intro J hJ m g A δ U R P₂ hnonneg hδ hU hread diff third Yout
  let liftedPath := fun x r => (ULift.up (path x r) : ULift.{u} (P S))
  let liftedGauge := fun j (y : ULift.{u} (P S)) => g j y.down
  refine hpath J hJ liftedPath t ht0 ht1 hs m liftedGauge ?_ δ P₂ U hnonneg hδ hU ?_
  · intro j hj
    obtain ⟨ho, hsub, hq, hl, hr⟩ := hjoints j hj
    let R₀ := fun x (h : Model 4) =>
      let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (joint j) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm h)
      limUnder atTop (R (joint j x) u)
    refine ⟨R₀, ?_, ?_⟩
    · exact joint_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
        a m g A δ hnonneg hread (left j) (Ω j) K (joint j) ho hc hsub hq hl
    · exact joint_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
        a m g A δ hnonneg hread (right j) (Ω j) K (joint j) ho hc hsub hq hr
  · intro j hj
    obtain ⟨ho, hsub, hq, hm⟩ := hstrip j hj
    obtain ⟨_, _, _, _, _, hs'⟩ := hs j hj
    exact time_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
      a m g A δ hnonneg hread (i j) k z (s j) (speed j) K (Z j)
      hs' hc ho hsub hq hm

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSubdivisionGivesTheThirdOrderIncrementOfTheTrueTransportInTheTwoEndpointFrames
