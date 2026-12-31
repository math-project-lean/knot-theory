import KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisRescaleCarriesItsActualMeasuredDeckRows

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift integerRotationEntry)

def axisNativeStage (z : ℕ → E4) (ρ : ℕ → ℝ) (A : ℕ → Fin 4 → E4 → V)
    (n : ℕ) (i : Fin 4) (x : E4) : V :=
  ρ n • A n i (z n + ρ n • x)

def ExpectedActualIntegerDeckRowsGiveTheSameFiniteInverseAction : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4),
    let τ := actualFiniteDeckLift ν ell
    (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) →
    (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) →
    (∀ x, O 1 x = x) → (∀ g h x, O (g * h) x = O g (O h x)) →
    τ 1 = 1 → (∀ g h, τ (g * h) = τ g * τ h) →
    ∀ (x₀ : E4) (M : Set E4) (A : Fin 4 → E4 → V),
      (∀ (k : ℤ) (i : Fin 4), A i =ᵐ[(volume : Measure E4).restrict M] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A j (x₀ + integerDeck ν k (x - x₀)))) →
      ∀ g, ∀ᵐ x ∂((volume : Measure E4).restrict M), ∀ i,
        A i x = ∑ j : Fin 4, rotationEntry (O g).symm j i •
          actualAd (τ g) (A j (x₀ + (O g).symm (x - x₀)))

def ExpectedActualAxisRescaleTransfersTheSameMeasuredZeroSlot : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
    (M : ℕ → Set E4) (A : ℕ → Fin 4 → E4 → V),
    let τ := actualFiniteDeckLift ν ell
    let ψ := fun n (x : E4) => z n + ρ n • x
    let D := fun g (x : E4) => x₀ + (O g).symm (x - x₀)
    (∀ n, 0 < ρ n ∧ IsOpen (M n)) →
    (∀ n g x, ψ n ((O g).symm x) = D g (ψ n x)) →
    (∀ n g, ∀ᵐ x ∂((volume : Measure E4).restrict (M n)), ∀ i,
      A n i x = ∑ j : Fin 4, rotationEntry (O g).symm j i • actualAd (τ g) (A n j (D g x))) →
    ∀ n g, ∀ᵐ x ∂((volume : Measure E4).restrict (ψ n ⁻¹' M n)), ∀ i,
      axisNativeStage z ρ A n i x = ∑ j : Fin 4,
        rotationEntry (O g).symm j i • actualAd (τ g) (axisNativeStage z ρ A n j ((O g).symm x))

def ExpectedActualAxisRescaleUsesTheIdenticalDeckSourceAtEveryActualOrbitChart : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
    (M : ℕ → Set E4) (A : ℕ → Fin 4 → E4 → V)
    (c : I → E4) (r : I → ℝ) (W : I → Set E4),
    let τ := actualFiniteDeckLift ν ell
    let ψ := fun n (x : E4) => z n + ρ n • x
    let D := fun g (x : E4) => x₀ + (O g).symm (x - x₀)
    let L' := fun q : DeckGroup ν × I => fun x : E4 => O q.1 (c q.2) + r q.2 • x
    let W' := orbitCoverOpen O W
    (∀ n, 0 < ρ n ∧ IsOpen (M n)) →
    (∀ n g x, ψ n ((O g).symm x) = D g (ψ n x)) →
    (∀ n g, ∀ᵐ x ∂((volume : Measure E4).restrict (M n)), ∀ i,
      A n i x = ∑ j : Fin 4, rotationEntry (O g).symm j i • actualAd (τ g) (A n j (D g x))) →
    (∀ i, 0 < r i ∧ IsOpen (W i)) → (∀ n q, ψ n '' (L' q '' W' q) ⊆ M n) →
    ∀ n (q : DeckGroup ν × I), ∀ᵐ x ∂((volume : Measure E4).restrict (W' q)), ∀ i,
      (∑ j : Fin 4, rotationEntry (O q.1).symm j i •
        actualAd (τ q.1) (axisNativeStage z ρ A n j ((O q.1).symm (L' q x)))) =
      axisNativeStage z ρ A n i (L' q x)


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)

set_option Elab.async false

theorem the_actual_integer_deck_rows_give_the_same_finite_inverse_action :
    ExpectedActualIntegerDeckRowsGiveTheSameFiniteInverseAction := by
  intro ν ell hν O τ hSpatial hLift hOne hMul hLiftOne hLiftMul x₀ M A hRows g
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g⁻¹)
  have hRep : Multiplicative.ofAdd (k : ZMod ν) = g⁻¹ :=
    congrArg Multiplicative.ofAdd hk
  have hDeck (x : E4) : integerDeck ν k x = (O g).symm x := by
    rw [← hSpatial k, hRep]
    apply (O g).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hMul, mul_inv_cancel, hOne]
  have hInverseLift : (integerLift ν ell k)⁻¹ = τ g := by
    rw [← hLift k, hRep]
    have hProduct : τ g⁻¹ * τ g = 1 := by
      rw [← hLiftMul, inv_mul_cancel, hLiftOne]
    exact (eq_inv_of_mul_eq_one_right hProduct).symm
  have hEntry (j i : Fin 4) :
      integerRotationEntry ν k j i = rotationEntry (O g).symm j i := by
    rw [integerRotationEntry, rotationEntry, hDeck]
  filter_upwards [ae_all_iff.2 (hRows k)] with x hx i
  simpa only [hEntry, hInverseLift, hDeck] using hx i

private theorem pull_ae_along_positive_affine (z : E4) (s : ℝ) (W : Set E4)
    (hs : 0 < s) (hW : IsOpen W) {P : E4 → Prop}
    (h : ∀ᵐ y ∂((volume : Measure E4).restrict ((fun x : E4 => z + s • x) '' W)), P y) :
    ∀ᵐ x ∂((volume : Measure E4).restrict W), P (z + s • x) := by
  obtain ⟨hEmbedding, _, hMap, _⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor z s W hs hW.measurableSet
  apply (hEmbedding.ae_map_iff (p := P)).mp
  rw [hMap]
  exact Measure.ae_smul_measure h _

theorem the_actual_axis_rescale_transfers_the_same_measured_zero_slot :
    ExpectedActualAxisRescaleTransfersTheSameMeasuredZeroSlot := by
  intro ν ell hν O x₀ z ρ M A τ ψ D hWindow hCommute hRows n g
  have hOpen : IsOpen (ψ n ⁻¹' M n) :=
    (hWindow n).2.preimage (by
      change Continuous (fun x : E4 => z n + ρ n • x)
      fun_prop)
  have hImage : ψ n '' (ψ n ⁻¹' M n) ⊆ M n := Set.image_preimage_subset _ _
  have hPull := pull_ae_along_positive_affine (z n) (ρ n) (ψ n ⁻¹' M n)
    (hWindow n).1 hOpen
    (ae_mono (Measure.restrict_mono hImage le_rfl) (hRows n g))
  filter_upwards [hPull] with x hx i
  change ρ n • A n i (ψ n x) =
    ∑ j : Fin 4, rotationEntry (O g).symm j i •
      actualAd (τ g) (ρ n • A n j (ψ n ((O g).symm x)))
  rw [hCommute n g x, hx i, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_comm (ρ n)]

theorem the_actual_axis_rescale_uses_the_identical_deck_source_at_every_actual_orbit_chart :
    ExpectedActualAxisRescaleUsesTheIdenticalDeckSourceAtEveryActualOrbitChart.{u} := by
  intro ν ell hν I O x₀ z ρ M A c r W τ ψ D L' W' hWindow hCommute hRows hChart hPhysical n q
  have hStage := the_actual_axis_rescale_transfers_the_same_measured_zero_slot
    ν ell O x₀ z ρ M A hWindow hCommute hRows n q.1
  have hOpen : IsOpen (W' q) := by
    change IsOpen (O q.1 '' W q.2)
    exact (O q.1).toHomeomorph.isOpenMap _ (hChart q.2).2
  have hImage : L' q '' W' q ⊆ ψ n ⁻¹' M n := by
    intro y hy
    exact hPhysical n q (Set.mem_image_of_mem (ψ n) hy)
  have hPull := pull_ae_along_positive_affine (O q.1 (c q.2)) (r q.2) (W' q)
    (hChart q.2).1 hOpen
    (ae_mono (Measure.restrict_mono hImage le_rfl) hStage)
  filter_upwards [hPull] with x hx i
  exact (hx i).symm

end KnotHolonomy.ProofExecution20261113.OriginalAxisRescaleCarriesItsActualMeasuredDeckRows
