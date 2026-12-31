import KnotHolonomy.ProofExecution20261113.OriginalTwoLocalParametersForceEveryNearbySliceArrowToBeTrivial

noncomputable section
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

open KnotHolonomy.ProofExecution20261113.OriginalTwoLocalParametersForceEveryNearbySliceArrowToBeTrivial

namespace KnotHolonomy.ProofExecution20261113.OriginalASingleInteriorOrbitPieceControlsAllMovingArrows

universe u

section

variable {X : Type u} [NormedAddCommGroup X]

private theorem tendsOfShrinkingBalls (x : X) (a : ℕ → X)
    (ha : ∀ n : ℕ, a n ∈ Metric.ball x (1 / ((n : ℝ) + 1))) :
    Tendsto a atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  exact lt_trans (Metric.mem_ball.mp (ha n)) hn

end

theorem a_single_interior_orbit_piece_controls_all_moving_arrows :
    ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ Ad : (X → X) → Prop,
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ p, Ad (G p)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    ∀ J : P → X, ContinuousAt J 0 → J 0 = x → (∀ p, G (-p) (J p) = x) →
    ∀ O : Set X, x ∈ O → (∀ F, Ad F → F x ∈ O) →
    (∀ C : Set X, IsClosed C → (∀ᶠ p in 𝓝 0, J p ∈ C) →
      (∀ z ∈ C, ∃ p, G p z = x) →
      ∃ H : X → X, Ad H ∧ ContinuousAt H x ∧ ∀ᶠ y in 𝓝[O] x, H y ∈ C) →
    (∀ (F : ℕ → X → X) (a b : ℕ → X),
        (∀ n, Ad (F n)) → Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
        (∀ n, F n (a n) = b n) →
        (∀ n, a n - x ∈ R.ker) → (∀ n, b n - x ∈ R.ker) →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 x)) →
    ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ a ∈ D, ∀ b ∈ D,
      a - x ∈ R.ker → b - x ∈ R.ker → ∀ F, Ad F → F a = b → ∀ z, F z = z := by
  intro P X V _ _ _ _ _ _ _ _ _ G x U R e hG0 hsmooth hder he Ad hcomp hG hfree J hJ hJ0 hback
    O hxO hO hpiece hseq
  obtain ⟨C, hclosed, hJC, hC, hlocal⟩ :=
    two_local_parameters_force_every_nearby_slice_arrow_to_be_trivial
      P X V G x U R e hG0 hsmooth hder he Ad hcomp hG hfree J hJ hJ0 hback
  obtain ⟨H, hH, hcont, hrel⟩ := hpiece C hclosed hJC hC
  have hHx : H x ∈ C := hrel.self_of_nhdsWithin hxO
  by_contra hnone
  have hbad (n : ℕ) :
      ∃ (a b : X) (F : X → X),
        a ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∧ b ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∧
        a - x ∈ R.ker ∧ b - x ∈ R.ker ∧ Ad F ∧ F a = b ∧ ¬ ∀ z, F z = z := by
    by_contra hgood
    apply hnone
    refine ⟨Metric.ball x (1 / ((n : ℝ) + 1)), Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity), ?_⟩
    intro a ha b hb haK hbK F hF hab
    by_contra hne
    exact hgood ⟨a, b, F, ha, hb, haK, hbK, hF, hab, hne⟩
  choose a b F hdata using hbad
  have ha := tendsOfShrinkingBalls x a (fun n => (hdata n).1)
  have hb := tendsOfShrinkingBalls x b (fun n => (hdata n).2.1)
  have haK (n : ℕ) : a n - x ∈ R.ker := (hdata n).2.2.1
  have hbK (n : ℕ) : b n - x ∈ R.ker := (hdata n).2.2.2.1
  have hF (n : ℕ) : Ad (F n) := (hdata n).2.2.2.2.1
  have hab (n : ℕ) : F n (a n) = b n := (hdata n).2.2.2.2.2.1
  obtain ⟨τ, hτ, ht⟩ := hseq F a b hF ha hb hab haK hbK
  have htO : Tendsto (fun n => F (τ n) x) atTop (𝓝[O] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => hO _ (hF (τ n))⟩
  have hid := hlocal H hH hcont hHx (F ∘ τ) (a ∘ τ) (b ∘ τ)
    (fun n => hF (τ n)) (ha.comp hτ.tendsto_atTop) (hb.comp hτ.tendsto_atTop)
    (fun n => hab (τ n)) (fun n => haK (τ n)) (fun n => hbK (τ n))
    (htO.eventually hrel)
  obtain ⟨n, hn⟩ := hid.exists
  exact (hdata (τ n)).2.2.2.2.2.2 hn

private theorem checkedExpected :
  ∀ (P X V : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ Ad : (X → X) → Prop,
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ p, Ad (G p)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    ∀ J : P → X, ContinuousAt J 0 → J 0 = x → (∀ p, G (-p) (J p) = x) →
    ∀ O : Set X, x ∈ O → (∀ F, Ad F → F x ∈ O) →
    (∀ C : Set X, IsClosed C → (∀ᶠ p in 𝓝 0, J p ∈ C) →
      (∀ z ∈ C, ∃ p, G p z = x) →
      ∃ H : X → X, Ad H ∧ ContinuousAt H x ∧ ∀ᶠ y in 𝓝[O] x, H y ∈ C) →
    (∀ (F : ℕ → X → X) (a b : ℕ → X),
        (∀ n, Ad (F n)) → Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 x) →
        (∀ n, F n (a n) = b n) →
        (∀ n, a n - x ∈ R.ker) → (∀ n, b n - x ∈ R.ker) →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 x)) →
    ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ a ∈ D, ∀ b ∈ D,
      a - x ∈ R.ker → b - x ∈ R.ker → ∀ F, Ad F → F a = b → ∀ z, F z = z := a_single_interior_orbit_piece_controls_all_moving_arrows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASingleInteriorOrbitPieceControlsAllMovingArrows
