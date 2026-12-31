import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16

noncomputable section
open Filter Set KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)

def ExpectedActualTangentialProjectionGivesTheOriginalFixedCenter : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ y : E4),
    let z := x₀ + ASDGeometry.tangentialProjection (y - x₀)
    (∀ k : ℤ, integerDeck ν k (z - x₀) = z - x₀) ∧
    y - z = ASDGeometry.normalInclusion (ASDGeometry.normalProjection (y - x₀)) ∧
    ‖y - z‖ = ‖ASDGeometry.normalProjection (y - x₀)‖

def ExpectedActualOrderOneDeckAndLiftAreTrivial : Prop :=
  ∀ (ell : ℕ) (k : ℤ),
    (∀ x : E4, integerDeck 1 k x = x) ∧ integerLift 1 ell k = (1 : SU2) ∧
    ∀ i j : Fin 4, integerRotationEntry 1 k i j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j

def ExpectedActualOriginalFiniteDeckSeparatesItsMovingConcentration : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ : E4) (y : ℕ → E4) (ρ : ℕ → ℝ),
    (∀ n, 0 < ρ n) →
    let normRatio := fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n
    let z := fun n => x₀ + ASDGeometry.tangentialProjection (y n - x₀)
    let orbitCenter := fun n (γ : ZMod ν) =>
      x₀ + integerDeck ν (Int.ofNat γ.val) (y n - x₀)
    (∃ (s : ℕ → ℕ) (C : ℝ), StrictMono s ∧ 0 ≤ C ∧
      (∀ n k, integerDeck ν k (z (s n) - x₀) = z (s n) - x₀) ∧
      ∀ n, ‖y (s n) - z (s n)‖ ≤ C * ρ (s n)) ∨
    (Tendsto normRatio atTop atTop ∧
      ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
        (∀ γ δ : ZMod ν, γ ≠ δ →
          Disjoint (Metric.closedBall (orbitCenter n γ) (R * ρ n))
            (Metric.closedBall (orbitCenter n δ) (R * ρ n))) ∧
        ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbitCenter n γ) (R * ρ n) →
          ASDGeometry.normalProjection (x - x₀) ≠ 0)

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (normalRotation normalRotation_complex)
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open private tangential_apply normalInclusion_apply normalProjection_apply
  spatialRotation_proj
  from KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

set_option backward.isDefEq.respectTransparency false

private theorem normalInclusion_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ‖ASDGeometry.normalInclusion v‖ = ‖v‖ := by
  have hSq : ‖ASDGeometry.normalInclusion v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      Fin.sum_univ_two, normalInclusion_apply]
  nlinarith [norm_nonneg (ASDGeometry.normalInclusion v), norm_nonneg v]

private theorem normalProjection_le (v : E4) : ‖ASDGeometry.normalProjection v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
    Fin.sum_univ_two, normalProjection_apply]
  linarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem projection_complement (v : E4) :
    v - ASDGeometry.tangentialProjection v =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection v) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change v 0 - ASDGeometry.tangentialProjection v 0 =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection v) 0
    simp only [tangential_apply, normalInclusion_apply, sub_self]
  · change v 1 - ASDGeometry.tangentialProjection v 1 =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection v) 1
    simp only [tangential_apply, normalInclusion_apply, sub_self]
  · change v 2 - ASDGeometry.tangentialProjection v 2 =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection v) 2
    simp only [tangential_apply, normalInclusion_apply, normalProjection_apply, sub_zero]
  · change v 3 - ASDGeometry.tangentialProjection v 3 =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection v) 3
    simp only [tangential_apply, normalInclusion_apply, normalProjection_apply, sub_zero]

private theorem deck_fixes_tangential (ν : ℕ) (k : ℤ) (v : E4) :
    integerDeck ν k (ASDGeometry.tangentialProjection v) =
      ASDGeometry.tangentialProjection v := by
  let p := ASDGeometry.tangentialProjection v
  have hNormal : ASDGeometry.normalProjection p = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact (normalProjection_apply p).1.trans (tangential_apply v).2.2.1
    · exact (normalProjection_apply p).2.trans (tangential_apply v).2.2.2
  have hTang : ASDGeometry.tangentialProjection p = p := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact (tangential_apply p).1
    · exact (tangential_apply p).2.1
    · exact (tangential_apply p).2.2.1.trans (tangential_apply v).2.2.1.symm
    · exact (tangential_apply p).2.2.2.trans (tangential_apply v).2.2.2.symm
  change ASDAdjoint.deckCoordinates ν k p = p
  simp [ASDAdjoint.deckCoordinates, hNormal, hTang]

theorem the_actual_tangential_projection_gives_the_original_fixed_center :
    ExpectedActualTangentialProjectionGivesTheOriginalFixedCenter := by
  intro ν _ x₀ y z
  have hz : z - x₀ = ASDGeometry.tangentialProjection (y - x₀) := by
    dsimp [z]
    abel
  have hyz : y - z = ASDGeometry.normalInclusion (ASDGeometry.normalProjection (y - x₀)) := by
    calc
      y - z = (y - x₀) - ASDGeometry.tangentialProjection (y - x₀) := by
        dsimp [z]
        abel
      _ = _ := projection_complement _
  exact ⟨fun k => by rw [hz]; exact deck_fixes_tangential ν k (y - x₀),
    hyz, hyz ▸ normalInclusion_norm _⟩

theorem the_actual_order_one_deck_and_lift_are_trivial :
    ExpectedActualOrderOneDeckAndLiftAreTrivial := by
  intro ell k
  obtain ⟨O, hSpatial, _, _, hOne, _, hLift, hLiftOne, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions 1 ell
  have hIndex : Multiplicative.ofAdd (k : ZMod 1) = (1 : DeckGroup 1) :=
    Subsingleton.elim _ _
  have hDeck (x : E4) : integerDeck 1 k x = x := by
    change ASDAdjoint.deckCoordinates 1 k x = x
    rw [← hSpatial k x, hIndex, hOne]
  refine ⟨hDeck, ?_, ?_⟩
  · change KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell
      (ASDAdjoint.deckCircle 1 k) = 1
    rw [← hLift k, hIndex, hLiftOne]
  · intro i j
    rw [integerRotationEntry, hDeck]
    simp [S4StereographicMetric.basis, EuclideanSpace.inner_single_left, Matrix.one_apply, PiLp.single_apply]

private theorem deck_normal_read (ν : ℕ) (k : ℤ) (v : E4) :
    ASDGeometry.normalProjection (integerDeck ν k v) =
      normalRotation (ASDAdjoint.deckCircle ν k) (ASDGeometry.normalProjection v) :=
  spatialRotation_proj (ASDAdjoint.deckCircle ν k) v

private theorem deck_difference (ν : ℕ) (k l : ℤ) (v : E4) :
    integerDeck ν k v - integerDeck ν l v =
      ASDGeometry.normalInclusion
        (normalRotation (ASDAdjoint.deckCircle ν k) (ASDGeometry.normalProjection v) -
          normalRotation (ASDAdjoint.deckCircle ν l) (ASDGeometry.normalProjection v)) := by
  change ASDAdjoint.deckCoordinates ν k v - ASDAdjoint.deckCoordinates ν l v = _
  rw [ASDAdjoint.deckCoordinates, ASDAdjoint.deckCoordinates, map_sub]
  abel

private theorem complex_normal_norm (w : EuclideanSpace ℝ (Fin 2)) :
    ‖normalComplexCLM w‖ = ‖w‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map w

private theorem deck_difference_norm (ν : ℕ) (k l : ℤ) (v : E4) :
    ‖integerDeck ν k v - integerDeck ν l v‖ =
      ‖(ASDAdjoint.deckCircle ν k : ℂ) - (ASDAdjoint.deckCircle ν l : ℂ)‖ *
        ‖ASDGeometry.normalProjection v‖ := by
  rw [deck_difference, normalInclusion_norm, ← complex_normal_norm (_ - _),
    map_sub, normalRotation_complex, normalRotation_complex, ← sub_mul, norm_mul,
    complex_normal_norm]

private theorem off_axis_in_deck_ball (ν : ℕ) (k : ℤ) (x₀ y x : E4) (r : ℝ)
    (hAxisGap : r < ‖ASDGeometry.normalProjection (y - x₀)‖)
    (hx : x ∈ Metric.closedBall (x₀ + integerDeck ν k (y - x₀)) r) :
    ASDGeometry.normalProjection (x - x₀) ≠ 0 := by
  intro hxAxis
  let c := x₀ + integerDeck ν k (y - x₀)
  have hCenter : c - x₀ = integerDeck ν k (y - x₀) := by
    dsimp [c]
    abel
  have hDistance : ‖x - c‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hNormal : ‖ASDGeometry.normalProjection (x - c)‖ =
      ‖ASDGeometry.normalProjection (y - x₀)‖ := by
    have hRewrite : x - c = (x - x₀) - (c - x₀) := by abel
    rw [hRewrite, map_sub, hxAxis, zero_sub, norm_neg, hCenter, deck_normal_read,
      LinearIsometryEquiv.norm_map]
  exact (not_le_of_gt hAxisGap) (hNormal ▸ (normalProjection_le (x - c)).trans hDistance)

theorem the_same_actual_original_finite_deck_separates_its_moving_concentration :
    ExpectedActualOriginalFiniteDeckSeparatesItsMovingConcentration := by
  intro ν _ x₀ y ρ hρ normRatio z orbitCenter
  by_cases hTop : Tendsto normRatio atTop atTop
  · right
    refine ⟨hTop, ?_⟩
    intro R _
    obtain ⟨_, _, hInject, _⟩ :=
      the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
    have hPair : ∀ γ δ : ZMod ν, ∀ᶠ n in atTop,
        γ ≠ δ → Disjoint (Metric.closedBall (orbitCenter n γ) (R * ρ n))
          (Metric.closedBall (orbitCenter n δ) (R * ρ n)) := by
      intro γ δ
      by_cases hγδ : γ = δ
      · exact Filter.Eventually.of_forall fun _ h => (h hγδ).elim
      let a : ℝ := ‖(ASDAdjoint.deckCircle ν (Int.ofNat γ.val) : ℂ) -
        (ASDAdjoint.deckCircle ν (Int.ofNat δ.val) : ℂ)‖
      have ha : 0 < a := by
        apply norm_pos_iff.mpr
        intro hdiff
        have heq := sub_eq_zero.mp hdiff
        have hphase : ASDAdjoint.deckCircle ν (Int.ofNat γ.val) =
            ASDAdjoint.deckCircle ν (Int.ofNat δ.val) := Circle.ext heq
        exact hγδ (congrArg Multiplicative.toAdd
          (hInject (a₁ := Multiplicative.ofAdd γ) (a₂ := Multiplicative.ofAdd δ) hphase))
      filter_upwards [tendsto_atTop.mp hTop (2 * R / a + 1)] with n hn _
      have hn' : 2 * R / a < normRatio n := by linarith
      have hGap : 2 * (R * ρ n) <
          a * ‖ASDGeometry.normalProjection (y n - x₀)‖ := by
        have hScaled : (2 * R / a) * ρ n < ‖ASDGeometry.normalProjection (y n - x₀)‖ :=
          (lt_div_iff₀ (hρ n)).mp hn'
        have hProduct := mul_lt_mul_of_pos_left hScaled ha
        have hCancel : a * ((2 * R / a) * ρ n) = 2 * (R * ρ n) := by
          field_simp
        rwa [hCancel] at hProduct
      have hOrbit : dist (orbitCenter n γ) (orbitCenter n δ) =
          a * ‖ASDGeometry.normalProjection (y n - x₀)‖ := by
        rw [dist_eq_norm]
        calc
          _ = ‖integerDeck ν (Int.ofNat γ.val) (y n - x₀) -
              integerDeck ν (Int.ofNat δ.val) (y n - x₀)‖ := by
            congr 1
            dsimp only [orbitCenter]
            abel
          _ = _ := deck_difference_norm ν (Int.ofNat γ.val) (Int.ofNat δ.val) (y n - x₀)
      refine Set.disjoint_left.mpr ?_
      intro x hxγ hxδ
      have hdγ := Metric.mem_closedBall.mp hxγ
      have hdδ := Metric.mem_closedBall.mp hxδ
      have ht := dist_triangle_left (orbitCenter n γ) (orbitCenter n δ) x
      rw [hOrbit] at ht
      linarith
    have hAllPairs : ∀ᶠ n in atTop, ∀ γ δ : ZMod ν, γ ≠ δ →
        Disjoint (Metric.closedBall (orbitCenter n γ) (R * ρ n))
          (Metric.closedBall (orbitCenter n δ) (R * ρ n)) :=
      eventually_all.mpr fun γ => eventually_all.mpr (hPair γ)
    filter_upwards [hAllPairs, tendsto_atTop.mp hTop (R + 1)] with n hPairs hn
    refine ⟨hPairs, ?_⟩
    intro γ x hx
    have hn' : R < normRatio n := by linarith
    exact off_axis_in_deck_ball ν (Int.ofNat γ.val) x₀ (y n) x (R * ρ n)
      ((lt_div_iff₀ (hρ n)).mp hn') hx
  · left
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ¬(∀ᶠ n in atTop, C ≤ normRatio n) := by
      by_contra h
      push Not at h
      exact hTop (tendsto_atTop.mpr h)
    have hFrequently : ∃ᶠ n in atTop, normRatio n < C := by
      simpa only [not_le] using not_eventually.mp hC
    obtain ⟨s, hs, hBound⟩ := extraction_of_frequently_atTop hFrequently
    have hCnonneg : 0 ≤ C := (div_nonneg (norm_nonneg _) (hρ (s 0)).le).trans (hBound 0).le
    refine ⟨s, C, hs, hCnonneg, ?_, ?_⟩
    · intro n
      exact (the_actual_tangential_projection_gives_the_original_fixed_center ν x₀ (y (s n))).1
    · intro n
      rw [(the_actual_tangential_projection_gives_the_original_fixed_center ν x₀ (y (s n))).2.2]
      exact (div_le_iff₀ (hρ (s n))).mp (hBound n).le

end KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit
