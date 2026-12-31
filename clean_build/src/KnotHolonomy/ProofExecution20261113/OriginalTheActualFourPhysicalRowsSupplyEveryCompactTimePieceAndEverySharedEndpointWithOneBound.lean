import KnotHolonomy.ProofExecution20261113.OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 166000000
set_option maxRecDepth 54000
set_option synthInstance.maxHeartbeats 1950000
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open scoped BoundedContinuousFunction
open OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
set_option maxHeartbeats 192000000
set_option maxRecDepth 63000
set_option synthInstance.maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFourPhysicalRowsSupplyEveryCompactTimePieceAndEverySharedEndpointWithOneBound

universe u

private def rowControl (p : ℝ) (nextStep : Prop) (K : Set E4) (L : ℝ)
    (f : E4 → Fin 4 → V) : Prop :=
  (∀ x ∈ K, ‖f x‖ ≤ L) ∧
  (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
  (nextStep →
    (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)

/-- The derivatives here are ambient derivatives. A time piece can be a singleton,
and restricting the bounds leaves the derivative itself unchanged. -/
private theorem restrict_rows
    {p L : ℝ} {nextStep : Prop} {K D : Set E4} {f : E4 → Fin 4 → V}
    (hD : D ⊆ K) (hf : rowControl p nextStep K L f) :
    rowControl p nextStep D L f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hf.1 x (hD hx)
  · intro x hx y hy
    exact hf.2.1 x (hD hx) y (hD hy)
  · intro h
    obtain ⟨hd, hpair⟩ := hf.2.2 h
    constructor
    · intro x hx
      exact hd x (hD hx)
    · intro x hx y hy
      exact hpair x (hD hx) y (hD hy)

/-- Use the same global inverse for the sequence and the limit. The derivative
stage is invoked only under the original implication. -/
private theorem decode_on_compact
    (Ω : Set E4) (read : (Fin 4 → V) ≃L[ℝ] C)
    (w : ℕ → E4 → C) (z : E4 → C) (p : ℝ) (nextStep : Prop)
    (hv : SameInteriorHolderLimit Ω p w z)
    (hd : nextStep →
      (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (w n) x) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ z x) ∧
      SameInteriorHolderLimit Ω p (fun n => fderiv ℝ (w n)) (fderiv ℝ z))
    (K : Set E4) (hc : IsCompact K) (hk : K ⊆ Ω) :
    let a := fun n x => read.symm (w n x)
    let b := fun x => read.symm (z x)
    TendstoUniformlyOn a b atTop K ∧
    (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ b) atTop K) ∧
    ∀ᶠ L : ℝ in atTop,
      (∀ n, rowControl p nextStep K L (a n)) ∧ rowControl p nextStep K L b := by
  intro a b
  have heq : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (∀ n, read (a n y) = w n y) ∧ read (b y) = z y := by
    intro x _
    exact Eventually.of_forall fun y =>
      ⟨fun n => read.apply_symm_apply (w n y), read.apply_symm_apply (z y)⟩
  obtain ⟨hu, hbounds⟩ := hv K hc hk
  have hmain :=
    the_inverse_color_operator_decodes_both_holder_estimates_and_the_same_convergent_frechet_derivatives
      read K p nextStep w z a b heq hu hbounds
  have hresult := hmain (by
    intro h
    obtain ⟨hw, hz, hlim⟩ := hd h
    exact ⟨fun n x hx => hw n x (hk hx), fun x hx => hz x (hk hx), hlim K hc hk⟩)
  exact ⟨hresult.1, fun h => (hresult.2.2 h).2.2, hresult.2.1⟩

/-- Use finiteness only for the lifted images. There is no finiteness condition
on the subpieces or on the approximating sequence. -/
private theorem common_lift_bound
    {J : Type u} (s : Finset J) (K : J → Set E4)
    (a : J → ℕ → E4 → Fin 4 → V) (b : J → E4 → Fin 4 → V)
    (p : ℝ) (nextStep : Prop)
    (hbounds : ∀ j ∈ s, ∀ᶠ L : ℝ in atTop,
      (∀ n, rowControl p nextStep (K j) L (a j n)) ∧ rowControl p nextStep (K j) L (b j)) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ j ∈ s, ∀ D ⊆ K j,
      (∀ n, rowControl p nextStep D L (a j n)) ∧ rowControl p nextStep D L (b j) := by
  have hall : ∀ᶠ L : ℝ in atTop, ∀ j ∈ s,
      (∀ n, rowControl p nextStep (K j) L (a j n)) ∧ rowControl p nextStep (K j) L (b j) :=
    (Filter.eventually_all_finset s).mpr hbounds
  refine ((eventually_gt_atTop (0 : ℝ)).and hall).mono ?_
  intro L hL
  refine ⟨hL.1, ?_⟩
  intro j hj D hD
  obtain ⟨ha, hb⟩ := hL.2 j hj
  exact ⟨fun n => restrict_rows hD (ha n), restrict_rows hD hb⟩


theorem the_same_interior_color_limits_supply_the_actual_rows_and_derivatives_on_each_finite_family_of_lifts :
  ∀ {I : Type u} (Ω : I → Set E4) (read : I → (Fin 4 → V) ≃L[ℝ] C)
      (w : I → ℕ → E4 → C) (z : I → E4 → C),
    let B := Metric.closedBall (0 : E4) (1/8)
    ∀ (W : I → ℕ → Fin 4 → (↥B →ᵇ V)) (Z : I → Fin 4 → (↥B →ᵇ V)),
    (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ Metric.ball (0 : E4) (1/8)) →
    (∀ i n (x : ↥B), w i n x.val = read i (fun j => W i n j x)) →
    (∀ i (x : ↥B), z i x.val = read i (fun j => Z i j x)) →
    let a := fun i n x => (read i).symm (w i n x)
    let b := fun i x => (read i).symm (z i x)
    (∀ i n (x : ↥B) j, a i n x.val j = W i n j x ∧ b i x.val j = Z i j x) ∧
    ∀ (p : ℝ) (nextStep : Prop),
    (∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)) →
    (nextStep → (∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
      ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x) ∧
      ∀ i, SameInteriorHolderLimit (Ω i) p (fun n => fderiv ℝ (w i n)) (fderiv ℝ (z i))) →
    let control := fun (K : Set E4) (L : ℝ) (f : E4 → Fin 4 → V) =>
      (∀ x ∈ K, ‖f x‖ ≤ L) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ i (K : Set E4), IsCompact K → K ⊆ Ω i →
      TendstoUniformlyOn (a i) (b i) atTop K ∧
      (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a i n)) (fderiv ℝ (b i)) atTop K)) ∧
    ∀ {J : Type u} (s : Finset J) (i : J → I) (K : J → Set E4),
      (∀ j ∈ s, IsCompact (K j) ∧ K j ⊆ Ω (i j)) →
      ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ j ∈ s, ∀ D ⊆ K j,
        (∀ n, control D L (a (i j) n)) ∧ control D L (b (i j)) := by
  intro I Ω read w z B W Z _ hW hZ a b
  constructor
  · intro i n x j
    have ha : a i n x.val = fun k => W i n k x := by
      change (read i).symm (w i n x.val) = _
      rw [hW i n x, (read i).symm_apply_apply]
    have hb : b i x.val = fun k => Z i k x := by
      change (read i).symm (z i x.val) = _
      rw [hZ i x, (read i).symm_apply_apply]
    exact ⟨congrFun ha j, congrFun hb j⟩
  · intro p nextStep hv hd control
    have localResult : ∀ i (K : Set E4), IsCompact K → K ⊆ Ω i →
        TendstoUniformlyOn (a i) (b i) atTop K ∧
        (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a i n)) (fderiv ℝ (b i)) atTop K) ∧
        ∀ᶠ L : ℝ in atTop, (∀ n, control K L (a i n)) ∧ control K L (b i) := by
      intro i K hc hk
      refine decode_on_compact (Ω i) (read i) (w i) (z i) p nextStep (hv i) ?_ K hc hk
      intro h
      obtain ⟨hdiff, hlim⟩ := hd h
      exact ⟨(hdiff i).1, (hdiff i).2, hlim i⟩
    constructor
    · intro i K hc hk
      obtain ⟨hu, hdu, _⟩ := localResult i K hc hk
      exact ⟨hu, hdu⟩
    · intro J s i K hK
      refine common_lift_bound s K (fun j => a (i j)) (fun j => b (i j)) p nextStep ?_
      intro j hj
      obtain ⟨hc, hk⟩ := hK j hj
      exact (localResult (i j) (K j) hc hk).2.2

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFourPhysicalRowsSupplyEveryCompactTimePieceAndEverySharedEndpointWithOneBound
