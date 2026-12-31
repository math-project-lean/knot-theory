import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (ActualCocycle actualWeight SupportedCutoffs deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (NativeDeckLaw)

def orbitCoverPerm {Γ : Type} [Group Γ] {I : Type u} (g : Γ) : Equiv.Perm (Γ × I) :=
  (Equiv.mulLeft g).prodCongr (Equiv.refl I)

def orbitCoverOpen {Γ : Type} {I : Type u} (O : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (U : I → Set E4) (q : Γ × I) : Set E4 :=
  O q.1 '' U q.2

def orbitCoverCutoff {Γ : Type} {I : Type u} (O : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (η : I → E4 → ℝ) (q : Γ × I) (x : E4) : ℝ :=
  η q.2 ((O q.1).symm x)

def orbitCoverGauge {Γ : Type} {I : Type u} (O : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (τ : Γ → SU2) (U : I → E4 → SU2) (q : Γ × I) (x : E4) : SU2 :=
  τ q.1 * U q.2 ((O q.1).symm x) * (τ q.1)⁻¹

def ExpectedActualAxisRecenteringKeepsItsLiteralFundamentalDeck : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (z : ℕ → E4) (scale : ℕ → ℝ),
    (∀ n, 0 < scale n ∧ ASDGeometry.normalProjection (z n - x₀) = 0) →
    let τ := actualFiniteDeckLift ν ell
    let axis := fun n (x : E4) => z n + scale n • x
    ∃ O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
      (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
      (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
      (∀ x, O 1 x = x) ∧ (∀ g h x, O (g * h) x = O g (O h x)) ∧
      τ 1 = 1 ∧ (∀ g h, τ (g * h) = τ g * τ h) ∧
      (∀ n g x, axis n (O g x) = x₀ + O g (axis n x - x₀)) ∧
      (∀ n g A, axis n '' (O g '' A) =
        (fun x => x₀ + O g (x - x₀)) '' (axis n '' A)) ∧
      ∀ n x, ASDGeometry.normalProjection (axis n x - x₀) =
        scale n • ASDGeometry.normalProjection x

def ExpectedActualDeckOrbitCoverKeepsItsSameSupportsAndWeights : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (I : Type u) [Fintype I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (U : I → Set E4) (η : I → E4 → ℝ) (K : Set E4)
    (c : I → E4) (rad : I → ℝ),
    (∀ i, U i = Metric.ball (c i) (rad i / 8)) →
    (∀ x, O 1 x = x) → (∀ g h x, O (g * h) x = O g (O h x)) →
    (∀ g, MapsTo (O g) K K) →
    (∀ x ∈ K, ∃ i, 0 < η i x) → SupportedCutoffs U η →
    (∀ i, ContDiff ℝ ∞ (η i)) →
    let V := orbitCoverOpen O U
    let ψ := orbitCoverCutoff O η
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    (∀ q : DeckGroup ν × I, V q = Metric.ball (O q.1 (c q.2)) (rad q.2 / 8)) ∧
    (∀ i, V (1,i) = U i ∧ ψ (1,i) = η i) ∧
    (∀ g q, O g '' V q = V (p g q)) ∧
    (∀ g q x, ψ (p g q) (O g x) = ψ q x) ∧
    (∀ g q x, actualWeight ψ (p g q) (O g x) = actualWeight ψ q x) ∧
    SupportedCutoffs V ψ ∧ (∀ q, ContDiff ℝ ∞ (ψ q)) ∧
    (∀ x ∈ K, ∃ q, 0 < ψ q x) ∧ (∀ x ∈ K, ∑ q, (actualWeight ψ q x)^2 = 1)

def ExpectedActualDeckOrbitTransitionsKeepTheirLiteralLiftsAndBlocks : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (U : I → Set E4) (a : ℕ → I → E4 → SU2),
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let V := orbitCoverOpen O U
    let g' := fun n => orbitCoverGauge O τ (a n)
    let h := fun n i j x => g' n i x * (g' n j x)⁻¹
    let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
    (∀ x, O 1 x = x) → (∀ g k x, O (g * k) x = O g (O k x)) →
    τ 1 = 1 → (∀ g k, τ (g * k) = τ g * τ k) →
    (∀ n i x, g' n (1,i) x = a n i x) ∧
    (∀ n g i x, g' n (p g i) (O g x) = τ g * g' n i x * (τ g)⁻¹) ∧
    (∀ n, ActualCocycle V (h n)) ∧
    (∀ n g i j x, h n (p g i) (p g j) (O g x) = τ g * h n i j x * (τ g)⁻¹) ∧
    NativeDeckLaw (fun g x => O g x) B


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalSelectedSmallAxisChartKeepsItsAmbientDeckAction
  (the_same_actual_selected_axis_charts_keep_their_ambient_deck_and_physical_axis)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (cutoffSquare ambientQuaternionic fiberQuaternionic
   the_actual_finite_cutoffs_normalize_on_their_same_cover
   the_actual_deck_blocks_are_unitary_on_their_original_indices
   the_actual_deck_blocks_compose_with_their_exact_fiber_actions)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (quaternionicConj the_actual_quaternionic_conjugation_is_its_real_isometric_involution)
open private deck_mul_column_entry su2_quaternionic deck_identity from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection

/-! ### The same finite deck in the physical axis coordinates -/

theorem the_actual_axis_recentering_keeps_its_literal_fundamental_deck :
    ExpectedActualAxisRecenteringKeepsItsLiteralFundamentalDeck := by
  intro ν ell hν x₀ z scale hz τ axis
  obtain ⟨O, hSpatial, _, _, hOne, hMul, hLift, hLiftOne, hLiftMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  obtain ⟨_, hSelected, hSelectedImage, hNormal, _⟩ :=
    the_same_actual_selected_axis_charts_keep_their_ambient_deck_and_physical_axis
      ν x₀ 0 z scale 1 one_pos hz
  have hRepresentative (g : DeckGroup ν) :
      ∃ k : ℤ, Multiplicative.ofAdd (k : ZMod ν) = g := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g)
    exact ⟨k, congrArg Multiplicative.ofAdd hk⟩
  refine ⟨O, hSpatial, hLift, hOne, hMul, hLiftOne, hLiftMul, ?_, ?_, ?_⟩
  · intro n g x
    obtain ⟨k, rfl⟩ := hRepresentative g
    simp only [hSpatial]
    simpa only [axis, integerDeck, smul_zero, add_zero, mul_one, one_smul, zero_add, inv_one, sub_zero]
      using hSelected n k x
  · intro n g A
    obtain ⟨k, rfl⟩ := hRepresentative g
    have hRead : (O (Multiplicative.ofAdd (k : ZMod ν)) : E4 → E4) = integerDeck ν k :=
      funext (hSpatial k)
    rw [hRead]
    simpa only [axis, smul_zero, add_zero, mul_one, one_smul, zero_add, inv_one, sub_zero]
      using hSelectedImage n k A
  · intro n x
    simpa only [axis, smul_zero, add_zero, mul_one, one_smul, zero_add] using hNormal n x

/-! ### Open balls and cutoffs transported with their labels -/

private theorem orbit_inverse_after_action {Γ : Type} [Group Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (hMul : ∀ g k x, O (g * k) x = O g (O k x))
    (g k : Γ) (x : E4) :
    (O (g * k)).symm (O g x) = (O k).symm x := by
  apply (O (g * k)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hMul, LinearIsometryEquiv.apply_symm_apply]

private theorem orbit_inverse_one {Γ : Type} [Group Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (hOne : ∀ x, O 1 x = x) (x : E4) :
    (O 1).symm x = x := by
  exact ((O 1).symm_apply_eq).2 (hOne x).symm

theorem the_actual_deck_orbit_cover_keeps_its_same_supports_and_weights :
    ExpectedActualDeckOrbitCoverKeepsItsSameSupportsAndWeights.{u} := by
  intro ν hν I hI O U η K c rad hBall hOne hMul _hInvariant hCover hη hSmooth V ψ p
  have hIdentity (i : I) : V (1,i) = U i ∧ ψ (1,i) = η i := by
    constructor
    · change O 1 '' U i = U i
      rw [show (O 1 : E4 → E4) = id from funext hOne, Set.image_id]
    · funext x
      change η i ((O 1).symm x) = η i x
      rw [orbit_inverse_one O hOne]
  have hCutoff (g : DeckGroup ν) (q : DeckGroup ν × I) (x : E4) :
      ψ (p g q) (O g x) = ψ q x := by
    change η q.2 ((O (g * q.1)).symm (O g x)) = η q.2 ((O q.1).symm x)
    rw [orbit_inverse_after_action O hMul]
  have hOrbitSupport : SupportedCutoffs V ψ := by
    intro q
    refine ⟨fun x => (hη q.2).1 ((O q.1).symm x), ?_⟩
    have hPull : tsupport (ψ q) ⊆ (O q.1).symm ⁻¹' tsupport (η q.2) := by
      apply ((isClosed_closure.preimage (O q.1).symm.continuous).closure_subset_iff).2
      intro x hx
      exact subset_closure
        (show (O q.1).symm x ∈ Function.support (η q.2) from hx)
    intro x hx
    exact ⟨(O q.1).symm x, (hη q.2).2 (hPull hx), (O q.1).apply_symm_apply x⟩
  have hOrbitPositive (x : E4) (hx : x ∈ K) : ∃ q, 0 < ψ q x := by
    obtain ⟨i, hi⟩ := hCover x hx
    exact ⟨(1,i), (hIdentity i).2 ▸ hi⟩
  refine ⟨?_, hIdentity, ?_, hCutoff, ?_, hOrbitSupport, ?_, hOrbitPositive, ?_⟩
  · intro q
    change O q.1 '' U q.2 = _
    rw [hBall]
    exact (O q.1).toIsometryEquiv.image_ball _ _
  · intro g q
    change O g '' (O q.1 '' U q.2) = O (g * q.1) '' U q.2
    rw [Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' U q.2) (funext (hMul g q.1)).symm
  · intro g q x
    have hSquare : cutoffSquare ψ (O g x) = cutoffSquare ψ x := by
      calc
        cutoffSquare ψ (O g x) = ∑ r, (ψ (p g r) (O g x)) ^ 2 :=
          (Equiv.sum_comp (p g) (fun r => (ψ r (O g x)) ^ 2)).symm
        _ = cutoffSquare ψ x := by simp only [cutoffSquare, hCutoff]
    simp only [actualWeight, hCutoff, hSquare]
  · intro q
    exact (hSmooth q.2).comp (O q.1).symm.toContinuousLinearEquiv.contDiff
  · exact (the_actual_finite_cutoffs_normalize_on_their_same_cover
      (DeckGroup ν × I) V K ψ hOrbitSupport hOrbitPositive).2.2.2.1

/-! ### The transported transitions and the original ambient block action -/

private theorem orbit_deck_blocks_quaternionic {I : Type u} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) (w : I → E4 → SU2) (x : E4) :
    quaternionicConj (deckBlocks p w x) = deckBlocks p w x := by
  apply ((the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.2.2.2
    (deckBlocks p w x)).2
  have hRead (z : (I × Fin 2) → ℂ) (i : I) (a : Fin 2) :
      (deckBlocks p w x).mulVec z (p i, a) =
        (w i x : Matrix2).mulVec (fun b => z (i,b)) a := by
    exact deck_mul_column_entry p w x (fun j (_ : Unit) => z j) i a ()
  intro z
  funext j
  obtain ⟨j, a⟩ := j
  obtain ⟨i, rfl⟩ := p.surjective j
  change (deckBlocks p w x).mulVec (ambientQuaternionic z) (p i, a) =
    fiberQuaternionic (fun b => (deckBlocks p w x).mulVec z (p i, b)) a
  rw [hRead (ambientQuaternionic z) i a, funext (hRead z i)]
  exact congrFun (su2_quaternionic (w i x) (fun b => z (i,b))) a

theorem the_actual_deck_orbit_transitions_keep_their_literal_lifts_and_blocks :
    ExpectedActualDeckOrbitTransitionsKeepTheirLiteralLiftsAndBlocks.{u} := by
  intro ν ell hν I hI hDec O U a τ p V g' h B hOne hMul hLiftOne hLiftMul
  have hGauge (n : ℕ) (g : DeckGroup ν) (i : DeckGroup ν × I) (x : E4) :
      g' n (p g i) (O g x) = τ g * g' n i x * (τ g)⁻¹ := by
    change τ (g * i.1) * a n i.2 ((O (g * i.1)).symm (O g x)) * (τ (g * i.1))⁻¹ =
      τ g * (τ i.1 * a n i.2 ((O i.1).symm x) * (τ i.1)⁻¹) * (τ g)⁻¹
    rw [orbit_inverse_after_action O hMul, hLiftMul]
    group
  refine ⟨?_, hGauge, ?_, ?_, ?_⟩
  · intro n i x
    change τ 1 * a n i ((O 1).symm x) * (τ 1)⁻¹ = a n i x
    simp only [hLiftOne, orbit_inverse_one O hOne, one_mul, inv_one, mul_one]
  · intro n
    constructor
    · intro i x _
      exact mul_inv_cancel (g' n i x)
    · intro i j k x _ _ _
      change (g' n i x * (g' n j x)⁻¹) * (g' n j x * (g' n k x)⁻¹) =
        g' n i x * (g' n k x)⁻¹
      group
  · intro n g i j x
    simp only [h, hGauge]
    group
  · refine ⟨fun g => (O g).toContinuousLinearEquiv.contDiff, hMul, hOne, ?_, ?_, ?_⟩
    · intro g
      obtain ⟨hLeft, hRight, _⟩ := the_actual_deck_blocks_are_unitary_on_their_original_indices
        (DeckGroup ν × I) (p g) (fun _ _ => τ g) 0
      exact ⟨hLeft, hRight, orbit_deck_blocks_quaternionic (p g) (fun _ _ => τ g) 0⟩
    · intro g k
      have hPerm : (p k).trans (p g) = p (g * k) := by
        apply Equiv.ext
        rintro ⟨l,i⟩
        change (g * (k * l), i) = ((g * k) * l, i)
        rw [mul_assoc]
      change deckBlocks (p (g * k)) (fun _ _ => τ (g * k)) (0 : E4) =
        deckBlocks (p g) (fun _ _ => τ g) (0 : E4) *
          deckBlocks (p k) (fun _ _ => τ k) (0 : E4)
      rw [hLiftMul, ← hPerm]
      exact (the_actual_deck_blocks_compose_with_their_exact_fiber_actions
        (DeckGroup ν × I) (p g) (p k) (fun _ _ => τ g) (fun _ _ => τ k) 0 0).symm
    · have hPermOne : p 1 = Equiv.refl (DeckGroup ν × I) := by
        apply Equiv.ext
        rintro ⟨g,i⟩
        change (1 * g, i) = (g, i)
        rw [one_mul]
      change deckBlocks (p 1) (fun _ _ => τ 1) (0 : E4) = 1
      rw [hPermOne, hLiftOne, deck_identity]

end KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
