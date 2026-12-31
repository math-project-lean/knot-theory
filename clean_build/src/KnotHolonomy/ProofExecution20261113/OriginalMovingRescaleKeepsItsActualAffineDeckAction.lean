import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingRescaleKeepsItsActualAffineDeckAction

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)

def ExpectedActualMovingRescaleKeepsItsSameAffineDeckAction : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (y : ℕ → E4) (ρ : ℕ → ℝ),
    (∀ n, 0 < ρ n) →
    let z := fun n => x₀ + ASDGeometry.tangentialProjection (y n - x₀)
    let ψ := fun n (x : E4) => y n + ρ n • x
    let ψaxis := fun n (x : E4) => z n + ρ n • x
    let off := fun n => (ρ n)⁻¹ • (y n - z n)
    let normRatio := fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n
    let τ := actualFiniteDeckLift ν ell
    ∃ O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
      let D := fun (g : DeckGroup ν) (x : E4) => x₀ + O g (x - x₀)
      let P := fun n (g : DeckGroup ν) (x : E4) => O g (x + off n) - off n
      (∀ k : ℤ, ∀ x : E4, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
      (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
      τ 1 = 1 ∧ (∀ g h : DeckGroup ν, τ (g * h) = τ g * τ h) ∧
      (∀ n g, O g (z n - x₀) = z n - x₀) ∧
      (∀ n x, ψaxis n (x + off n) = ψ n x) ∧
      (∀ n g x, ψ n (P n g x) = D g (ψ n x)) ∧
      (∀ n x, P n 1 x = x) ∧
      (∀ n (g h : DeckGroup ν) x, P n (g * h) x = P n g (P n h x)) ∧
      (∀ n g, Isometry (P n g) ∧ Function.Surjective (P n g) ∧
        MeasurePreserving (P n g) (volume : Measure E4) (volume : Measure E4)) ∧
      (∀ n g x R, P n g '' Metric.closedBall x R = Metric.closedBall (P n g x) R) ∧
      ((∃ (s : ℕ → ℕ) (b : E4),
        let Plim := fun (g : DeckGroup ν) (x : E4) => O g (x + b) - b
        StrictMono s ∧ Tendsto (off ∘ s) atTop (𝓝 b) ∧
        (∀ x, Plim 1 x = x) ∧
        (∀ (g h : DeckGroup ν) x, Plim (g * h) x = Plim g (Plim h x)) ∧
        (∀ n g x, ‖P (s n) g x - Plim g x‖ ≤ 2 * ‖off (s n) - b‖) ∧
        (∀ g, TendstoUniformly (fun n => P (s n) g) (Plim g) atTop)) ∨
        (Tendsto normRatio atTop atTop ∧
        ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ g h : DeckGroup ν, g ≠ h →
          Disjoint (Metric.closedBall (P n g 0) R) (Metric.closedBall (P n h 0) R)))

set_option Elab.async false
set_option maxHeartbeats 1200000

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_tangential_projection_gives_the_original_fixed_center
    the_same_actual_original_finite_deck_separates_its_moving_concentration)

private theorem deck_val_cast (ν : ℕ) [NeZero ν] (g : ZMod ν) :
    (↑(Int.ofNat g.val) : ZMod ν) = g :=
  (Int.cast_natCast _).trans (ZMod.natCast_zmod_val g)

private theorem translated_deck_laws {ν : ℕ} (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (hOne : ∀ x, O 1 x = x) (hMul : ∀ g h x, O (g * h) x = O g (O h x))
    (b : E4) :
    (∀ x, O 1 (x + b) - b = x) ∧
    ∀ g h x, O (g * h) (x + b) - b = O g ((O h (x + b) - b) + b) - b := by
  constructor
  · intro x
    rw [hOne, add_sub_cancel_right]
  · intro g h x
    rw [hMul, sub_add_cancel]

private theorem translated_deck_geometry (e : E4 ≃ₗᵢ[ℝ] E4) (b : E4) :
    let T := fun x => e (x + b) - b
    (Isometry T ∧ Function.Surjective T ∧
      MeasurePreserving T (volume : Measure E4) (volume : Measure E4)) ∧
      ∀ x R, T '' Metric.closedBall x R = Metric.closedBall (T x) R := by
  intro T
  have hIso : Isometry T := by
    simpa only [T, Function.comp_def, sub_eq_add_neg] using
      (isometry_add_right (-b)).comp (e.isometry.comp (isometry_add_right b))
  have hSurj : Function.Surjective T := by
    intro x
    refine ⟨e.symm (x + b) - b, ?_⟩
    simp only [T, sub_add_cancel, e.apply_symm_apply, add_sub_cancel_right]
  have hVolume : MeasurePreserving T (volume : Measure E4) (volume : Measure E4) := by
    simpa only [T, Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure E4) (-b)).comp
        (e.measurePreserving.comp (measurePreserving_add_right (volume : Measure E4) b))
  refine ⟨⟨hIso, hSurj, hVolume⟩, ?_⟩
  intro x R
  rw [← hIso.preimage_closedBall x R, Set.image_preimage_eq _ hSurj]

private theorem translated_deck_difference (e : E4 ≃ₗᵢ[ℝ] E4) (x a b : E4) :
    ‖(e (x + a) - a) - (e (x + b) - b)‖ ≤ 2 * ‖a - b‖ := by
  have hDiff : (e (x + a) - a) - (e (x + b) - b) = e (a - b) - (a - b) := by
    simp only [map_add, map_sub]
    abel
  calc
    _ = ‖e (a - b) - (a - b)‖ := congrArg norm hDiff
    _ ≤ ‖e (a - b)‖ + ‖a - b‖ := norm_sub_le _ _
    _ = _ := by rw [e.norm_map, two_mul]

private theorem positive_rescaling_dist (y x w : E4) (r : ℝ) (hr : 0 < r) :
    dist (y + r • x) (y + r • w) = r * dist x w := by
  have hDiff : (y + r • x) - (y + r • w) = r • (x - w) := by
    rw [smul_sub]
    abel
  simp only [dist_eq_norm, hDiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

theorem the_actual_moving_rescale_keeps_its_same_affine_deck_action :
    ExpectedActualMovingRescaleKeepsItsSameAffineDeckAction := by
  intro ν ell _ x₀ y ρ hρ z ψ ψaxis off normRatio τ
  obtain ⟨O, hSpatial, _, _, hOne, hMul, hLift, hLiftOne, hLiftMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  refine ⟨O, ?_⟩
  intro D P
  have hSpatialVal (g : DeckGroup ν) (x : E4) :
      O g x = integerDeck ν (Int.ofNat (Multiplicative.toAdd g).val) x := by
    change O (Multiplicative.ofAdd (Multiplicative.toAdd g)) x =
      ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd g).val) x
    simpa only [deck_val_cast] using
      hSpatial (Int.ofNat (Multiplicative.toAdd g).val) x
  have hFixed (n : ℕ) (g : DeckGroup ν) : O g (z n - x₀) = z n - x₀ := by
    rw [hSpatialVal]
    exact (the_actual_tangential_projection_gives_the_original_fixed_center ν x₀ (y n)).1 _
  have hTranslate (n : ℕ) (x : E4) : ψaxis n (x + off n) = ψ n x := by
    have hOff : ρ n • off n = y n - z n := by
      dsimp only [off]
      rw [smul_smul, mul_inv_cancel₀ (hρ n).ne', one_smul]
    dsimp only [ψaxis, ψ]
    rw [smul_add, hOff]
    abel
  have hAxisDeck (n : ℕ) (g : DeckGroup ν) (x : E4) :
      ψaxis n (O g x) = D g (ψaxis n x) := by
    have hCenter : z n + ρ n • x - x₀ = (z n - x₀) + ρ n • x := by abel
    dsimp only [ψaxis, D]
    rw [hCenter, map_add, map_smul, hFixed]
    abel
  have hConjugate (n : ℕ) (g : DeckGroup ν) (x : E4) :
      ψ n (P n g x) = D g (ψ n x) := by
    calc
      ψ n (P n g x) = ψaxis n (O g (x + off n)) := by
        rw [← hTranslate n (P n g x)]
        simp only [P, sub_add_cancel]
      _ = _ := by rw [hAxisDeck, hTranslate]
  refine ⟨hSpatial, hLift, hLiftOne, hLiftMul, hFixed, hTranslate, hConjugate,
    fun n => (translated_deck_laws O hOne hMul (off n)).1,
    fun n => (translated_deck_laws O hOne hMul (off n)).2,
    fun n g => (translated_deck_geometry (O g) (off n)).1,
    fun n g => (translated_deck_geometry (O g) (off n)).2, ?_⟩
  rcases the_same_actual_original_finite_deck_separates_its_moving_concentration
      ν x₀ y ρ hρ with hBounded | hEscaped
  · left
    obtain ⟨s, C, hs, _, _, hBound⟩ := hBounded
    have hInBall (n : ℕ) : (off ∘ s) n ∈ Metric.closedBall (0 : E4) C := by
      simp only [Metric.mem_closedBall, dist_zero_right, Function.comp_apply, off, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ (s n)))]
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ (hρ (s n))).mpr (hBound n)
    obtain ⟨b, _, t, ht, hLimit⟩ := (isCompact_closedBall (0 : E4) C).tendsto_subseq hInBall
    let Plim := fun (g : DeckGroup ν) (x : E4) => O g (x + b) - b
    have hEstimate (n : ℕ) (g : DeckGroup ν) (x : E4) :
        ‖P ((s ∘ t) n) g x - Plim g x‖ ≤ 2 * ‖off ((s ∘ t) n) - b‖ :=
      translated_deck_difference (O g) x (off ((s ∘ t) n)) b
    refine ⟨s ∘ t, b, hs.comp ht, hLimit, (translated_deck_laws O hOne hMul b).1,
      (translated_deck_laws O hOne hMul b).2, hEstimate, ?_⟩
    intro g
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hLimit (ε / 2) (by positivity)] with n hn
    intro x
    have hSmall : ‖off ((s ∘ t) n) - b‖ < ε / 2 := by
      simpa only [Function.comp_apply, dist_eq_norm] using hn
    rw [dist_comm, dist_eq_norm]
    exact (hEstimate n g x).trans_lt (by linarith)
  · right
    obtain ⟨hDiverges, hSeparate⟩ := hEscaped
    refine ⟨hDiverges, ?_⟩
    intro R hR
    filter_upwards [hSeparate R hR] with n hn
    intro g h hne
    have hCenter (a : DeckGroup ν) :
        ψ n (P n a 0) =
          x₀ + integerDeck ν (Int.ofNat (Multiplicative.toAdd a).val) (y n - x₀) := by
      rw [hConjugate]
      simp only [D, ψ, smul_zero, add_zero, hSpatialVal]
    have hImages (a : DeckGroup ν) {x : E4}
        (hx : x ∈ Metric.closedBall (P n a 0) R) :
        ψ n x ∈ Metric.closedBall
          (x₀ + integerDeck ν (Int.ofNat (Multiplicative.toAdd a).val) (y n - x₀))
          (R * ρ n) := by
      rw [← hCenter a, Metric.mem_closedBall]
      change dist (y n + ρ n • x) (y n + ρ n • P n a 0) ≤ R * ρ n
      rw [positive_rescaling_dist _ _ _ _ (hρ n), mul_comm R]
      exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (hρ n).le
    have hAddNe : Multiplicative.toAdd g ≠ Multiplicative.toAdd h := fun e =>
      hne (congrArg Multiplicative.ofAdd e)
    exact Set.disjoint_left.mpr fun _ hxg hxh =>
      Set.disjoint_left.mp (hn.1 _ _ hAddNe) (hImages g hxg) (hImages h hxh)

end KnotHolonomy.ProofExecution20261113.OriginalMovingRescaleKeepsItsActualAffineDeckAction