import KnotHolonomy.ProofExecution20261113.OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open scoped BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair forcingRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingProjectedPairsGiveAllStrongOrdersOnTheActualCore

-- The adjoint acts on the projected pairs before the signs are inserted.
-- Keeping this read literal avoids any regularity assumption on the gauge.
set_option maxHeartbeats 900000 in
private theorem signed_projection_vanishes
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (u : SU2) (f : PairValues) (hf : ∀ p, f p = 0) :
    (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
      colorRead b p.1 ((if p.2 = 0 then (-1 : ℝ) else 1) •
        forcingRead (fun j => actualAd u (f j)) p.2)) : C) = 0 := by
  have had (j : Fin 6) : actualAd u (f j) = 0 := by
    rw [hf j, map_zero]
  have hread (i : Fin 4) :
      forcingRead (fun j => actualAd u (f j)) i = 0 := by
    cases i using Fin.cases
    · rfl
    · simp only [forcingRead, Fin.cases_succ, had, smul_zero]
  have heq : (fun p : Fin 3 × Fin 4 =>
      colorRead b p.1 ((if p.2 = 0 then (-1 : ℝ) else 1) •
        forcingRead (fun j => actualAd u (f j)) p.2)) = 0 := by
    funext p
    simp only [hread, smul_zero, map_zero, Pi.zero_apply]
  exact congrArg (fun g : Fin 3 × Fin 4 → ℝ => (WithLp.toLp 2 g : C)) heq

-- The zero L² representative need only vanish almost everywhere.  This
-- integral identity works for both the test and its directional derivative.
set_option maxHeartbeats 900000 in
private theorem zero_pairing
    (μ : Measure E4) (v : E4 → C) :
    (∫ x, inner ℝ ((0 : Lp C 2 μ) x) (v x) ∂μ) = 0 := by
  calc
    _ = ∫ _ : E4, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero C 2 μ] with x hx
      change (0 : Lp C 2 μ) x = 0 at hx
      rw [hx, inner_zero_left]
    _ = 0 := by simp

set_option maxHeartbeats 900000 in
private theorem zero_ordered_family
    (O : Set E4) (k : ℕ) :
    OrderedWeakJets O k (fun _ => 0 : Slots O) := by
  intro l i _hl v _hv _hc _ht
  let μ := (volume : Measure E4).restrict O
  let dv := fun x => fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  change (∫ x, inner ℝ ((0 : Lp C 2 μ) x) (v x) ∂μ) =
    -(∫ x, inner ℝ ((0 : Lp C 2 μ) x) (dv x) ∂μ)
  rw [zero_pairing μ v, zero_pairing μ dv, neg_zero]

-- Restrict only the original null set.  The same slots work in every
-- order and in particular for the empty word and every one-letter word.
set_option maxHeartbeats 900000 in
private theorem zero_projected_slots
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (core O : Set E4) (hO : O ⊆ core)
    (U : ℕ → E4 → SU2) (f : ℕ → E4 → PairValues)
    (s : ℕ → ℕ)
    (hf : ∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict core,
      ∀ j, f (s n) z j = 0) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (U n z) (f n z p)) i)
    let μ := (volume : Measure E4).restrict O
    ∃ p : ℕ → Slots O, ∀ k : ℕ,
      (∀ n, OrderedWeakJets O k (p n) ∧
        ((fun z => p n [] z) =ᵐ[μ] R (s n))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l) := by
  intro enc R μ
  let p : ℕ → Slots O := fun _ _ => 0
  have hrep (n : ℕ) : (fun z => p n [] z) =ᵐ[μ] R (s n) := by
    have hrestricted : ∀ᵐ z ∂μ, ∀ j, f (s n) z j = 0 :=
      ae_restrict_of_ae_restrict_of_subset hO (hf n)
    filter_upwards [hrestricted, Lp.coeFn_zero C 2 μ] with z hz hz₀
    have hv : R (s n) z = 0 :=
      signed_projection_vanishes b (U (s n) z) (f (s n) z) hz
    exact (show p n [] z = 0 from hz₀).trans hv.symm
  refine ⟨p, fun k => ⟨fun n => ⟨zero_ordered_family O k, hrep n⟩, ?_⟩⟩
  intro l _hl
  have hconst : Tendsto (fun n => p n l) atTop (𝓝 (0 : Lp C 2 μ)) :=
    tendsto_const_nhds
  exact hconst.cauchySeq

-- Encode only words up to the requested order.  There are no estimates
-- required on the unused values of Slots outside that finite set.
set_option maxHeartbeats 900000 in
private theorem one_bound_on_all_short_words
    (k : ℕ) (f : List (Fin 4) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k → f l ≤ B := by
  let I := Σ j : Fin (k+1), Fin j.val → Fin 4
  let b (x : I) := |f (List.ofFn x.2)|
  have hb (x : I) : 0 ≤ b x := abs_nonneg _
  refine ⟨∑ x : I, b x, Finset.sum_nonneg (fun x _ => hb x), ?_⟩
  intro l hl
  let x : I := ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩
  have hx : b x = |f l| := by simp [b, x]
  calc
    f l ≤ |f l| := le_abs_self _
    _ = b x := hx.symm
    _ ≤ ∑ y : I, b y :=
      Finset.single_le_sum (f := b) (fun y _ => hb y) (Finset.mem_univ x)

set_option maxHeartbeats 900000 in
private theorem uniform_l2_control_of_convergent_words
    (D : Set E4) (k : ℕ) (v : ℕ → Slots D) (q : Slots D)
    (hlim : ∀ l : List (Fin 4), l.length ≤ k →
      Tendsto (fun n => v n l) atTop (𝓝 (q l))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k →
      ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := by
  have hpoint : ∀ l : List (Fin 4), ∃ b : ℝ, l.length ≤ k →
      ‖q l‖ ≤ b ∧ ∀ n, ‖v n l‖ ≤ b := by
    intro l
    by_cases hl : l.length ≤ k
    · obtain ⟨R, hR⟩ := (hlim l hl).norm.bddAbove_range
      refine ⟨max ‖q l‖ R, fun _ => ⟨le_max_left _ _, ?_⟩⟩
      intro n
      have hn : ‖v n l‖ ≤ R := hR ⟨n, rfl⟩
      exact hn.trans (le_max_right _ _)
    · exact ⟨0, fun h => (hl h).elim⟩
  choose b hb using hpoint
  obtain ⟨B, hB, hbound⟩ := one_bound_on_all_short_words k b
  refine ⟨B, hB, ?_⟩
  intro l hl
  have hbl := hbound l hl
  exact ⟨(hb l hl).1.trans hbl, fun n => ((hb l hl).2 n).trans hbl⟩

-- The W and w below are those of the chosen gauge.  In order k = 2
-- the same pair v,q includes the actual first reads as well as every
-- second and third word; no further extraction is involved.

set_option maxHeartbeats 9000000 in
theorem vanishing_projected_pairs_give_all_strong_orders_on_the_actual_core :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ (r : ℝ), 0 < r → r < 1 / 8 →
    Metric.closedBall (0 : E4) r ⊆ Ball →
    Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
    (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
    (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
      W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
    (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
    (∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict (Metric.ball 0 r),
      ∀ p, ξ (s n) z p = 0) →
    ∀ (y : E4) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
    ∀ (k : ℕ) (r₂ : ℝ), 0 < r₂ → r₂ < r₁ →
    let D := Metric.ball y r₂
    let muD := (volume : Measure E4).restrict D
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      (∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
        ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := by
  intro b
  obtain ⟨θ, hθ, hsmall, hgain⟩ :=
    the_true_projected_words_on_every_inner_ball_yield_one_more_strong_order_of_the_same_coulomb_field b
  refine ⟨θ, hθ, hsmall, ?_⟩
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ P h VA VJ ξ enc a da htr hselected
    r hr hr₈ hball hbox hsmooth hinv K₀ s W w hW hw hvanish
    y r₁ hr₁ hinside k r₂ hr₂ hlt D muD

  -- First supply the exact signed right hand side on the larger ball.
  let core := Metric.ball (0 : E4) r
  let O := Metric.ball y r₁
  have hO : O ⊆ core := Metric.ball_subset_closedBall.trans hinside
  obtain ⟨p, hp⟩ := zero_projected_slots b core O hO Us ξ s hvanish
  have hjet := (hp k).1
  have hcauchy := (hp k).2

  -- The parent returns one family for the whole order, including the
  -- weak test identities for the limit.  Preserve this choice unchanged.
  obtain ⟨v, q, hreads, hq, hrep, hlim⟩ :=
    hgain m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ htr hselected r hr hr₈ hball hbox hsmooth hinv
      s W w hW hw y r₁ hr₁ hinside k p hjet hcauchy r₂ hr₂ hlt
  refine ⟨v, q, hreads, hq, hrep, hlim, ?_⟩
  exact uniform_l2_control_of_convergent_words D (k+1) v q
    (fun l hl => (hlim l hl).2)

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ (r : ℝ), 0 < r → r < 1 / 8 →
    Metric.closedBall (0 : E4) r ⊆ Ball →
    Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
    (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
    (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
      W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
    (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
    (∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict (Metric.ball 0 r),
      ∀ p, ξ (s n) z p = 0) →
    ∀ (y : E4) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
    ∀ (k : ℕ) (r₂ : ℝ), 0 < r₂ → r₂ < r₁ →
    let D := Metric.ball y r₂
    let muD := (volume : Measure E4).restrict D
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      (∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
        ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := vanishing_projected_pairs_give_all_strong_orders_on_the_actual_core

end KnotHolonomy.ProofExecution20261113.OriginalVanishingProjectedPairsGiveAllStrongOrdersOnTheActualCore
