import KnotHolonomy.ProofExecution20261113.OriginalDeckImagesPreserveTheirActualNativeEnergy
import KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature

noncomputable section
open Set MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeCutoffEnergyDensity)

def ExpectedActualNativeWeakDeckSourceKeepsEveryPhysicalImageMass : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (K O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let D := fun (h : ℤ) (x : E4) => x₀ + integerDeck ν h (x - x₀)
    let R := fun h : ℤ => (integerRotationEntry ν h : Matrix (Fin 4) (Fin 4) ℝ)
    let e := nativeCutoffEnergyDensity K θ g A J
    let obs := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x))
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K →
    Continuous θ → (∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K) → (∀ x ∈ K, (g x).PosDef) →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    (∀ h x, x ∈ U ∩ D h ⁻¹' U → ∀ i j : Fin 4,
      g (D h x) i j = ∑ p : Fin 4, ∑ q : Fin 4, (R h) i p * g x p q * (R h) j q) →
    (∀ (h : ℤ) i, A i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ q : Fin 4, (R h) q i • actualAd (integerLift ν ell h)⁻¹ (A q (D h x))) →
    Integrable e (volume : Measure E4) ∧ (∀ x, 0 ≤ e x) ∧
    (∀ h, (fun x => e (D h x)) =ᵐ[((volume : Measure E4).restrict (U ∩ D h ⁻¹' U))] e) ∧
    ∀ h (S : Set E4), MeasurableSet S → S ⊆ U → D h '' S ⊆ U →
      MeasurableSet (D h '' S) ∧
      (∫ x in D h '' S, e x) = (∫ x in S, e x) ∧ obs (D h '' S) = obs S

def ExpectedActualNativeDisjointDeckOrbitCountsTheSamePhysicalMass : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (K O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let D := fun (h : ℤ) (x : E4) => x₀ + integerDeck ν h (x - x₀)
    let R := fun h : ℤ => (integerRotationEntry ν h : Matrix (Fin 4) (Fin 4) ℝ)
    let e := nativeCutoffEnergyDensity K θ g A J
    let obs := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x))
    IsCompact K → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K →
    Continuous θ → (∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K) → (∀ x ∈ K, (g x).PosDef) →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    (∀ h x, x ∈ U ∩ D h ⁻¹' U → ∀ i j : Fin 4,
      g (D h x) i j = ∑ p : Fin 4, ∑ q : Fin 4, (R h) i p * g x p q * (R h) j q) →
    (∀ (h : ℤ) i, A i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ q : Fin 4, (R h) q i • actualAd (integerLift ν ell h)⁻¹ (A q (D h x))) →
    ∀ (S : Set E4),
      let orbit := fun γ : ZMod ν => D (Int.ofNat γ.val) '' S
      MeasurableSet S → S ⊆ U → (∀ γ, orbit γ ⊆ U) →
      Pairwise (fun γ γ' => Disjoint (orbit γ) (orbit γ')) →
      (∀ γ, (∫ x in orbit γ, e x) = (∫ x in S, e x) ∧ obs (orbit γ) = obs S) ∧
      MeasurableSet (⋃ γ, orbit γ) ∧
      (∫ x in ⋃ γ, orbit γ, e x) = (ν : ℝ) * (∫ x in S, e x) ∧
      obs (⋃ γ, orbit γ) = (ν : ℝ≥0∞) * obs S


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (the_actual_native_curvature_cutoff_keeps_its_own_energy)
open OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
  (the_same_actual_native_zero_slot_deck_equivariance_determines_its_curvature)
open OriginalDeckImagesPreserveTheirActualNativeEnergy
  (the_same_actual_deck_curvature_preserves_its_cutoff_density
    the_same_actual_deck_images_keep_their_physical_energy_mass)

theorem the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass :
    ExpectedActualNativeWeakDeckSourceKeepsEveryPhysicalImageMass := by
  intro ν ell hν x₀ K O U θ g A J D R e obs hK hO hU hUO hOK hθ hθRange hθOne
    hMetricContinuous hMetricPositive hRows hA hDeckMetric hDeckA
  have hUK : U ⊆ K := hUO.trans hOK
  obtain ⟨_, he, hNonneg, _, _, _⟩ := the_actual_native_curvature_cutoff_keeps_its_own_energy
    K U θ g A J hK hUK hθ hθRange hθOne hMetricContinuous hMetricPositive hA hRows.2.1
  have hMetricMatrix (h : ℤ) (x : E4) (hx : x ∈ U ∩ D h ⁻¹' U) :
      let T : Matrix (Fin 4) (Fin 4) ℝ := R h
      g (D h x) = T * g x * T.transpose := by
    intro T
    ext i j
    rw [hDeckMetric h x hx i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hInvariant (h : ℤ) :
      (fun x => e (D h x)) =ᵐ[((volume : Measure E4).restrict (U ∩ D h ⁻¹' U))] e := by
    have hCurv := (the_same_actual_native_zero_slot_deck_equivariance_determines_its_curvature
      ν ell x₀ K O U A J h hK hO hU hUO hOK hRows (hDeckA h)).2
    exact the_same_actual_deck_curvature_preserves_its_cutoff_density ν ell x₀ K U θ g A J h
      hU.measurableSet hUK hθOne (fun x hx => hMetricPositive x (hUK hx)) (hMetricMatrix h) hCurv
  refine ⟨he, hNonneg, hInvariant, ?_⟩
  intro h
  exact (the_same_actual_deck_images_keep_their_physical_energy_mass ν x₀ U e h
    hU.measurableSet he hNonneg (hInvariant h)).2

theorem the_same_actual_native_disjoint_deck_orbit_counts_its_physical_mass :
    ExpectedActualNativeDisjointDeckOrbitCountsTheSamePhysicalMass := by
  classical
  intro ν ell hν x₀ K O U θ g A J D R e obs hK hO hU hUO hOK hθ hθRange hθOne
    hMetricContinuous hMetricPositive hRows hA hDeckMetric hDeckA S orbit hS hSU hOrbitU hDisjoint
  obtain ⟨he, _, _, hImages⟩ :=
    the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass
      ν ell x₀ K O U θ g A J hK hO hU hUO hOK hθ hθRange hθOne
        hMetricContinuous hMetricPositive hRows hA hDeckMetric hDeckA
  have hEach (γ : ZMod ν) :
      MeasurableSet (orbit γ) ∧
        (∫ x in orbit γ, e x) = (∫ x in S, e x) ∧ obs (orbit γ) = obs S :=
    hImages (Int.ofNat γ.val) S hS hSU (hOrbitU γ)
  have hMeas (γ : ZMod ν) : MeasurableSet (orbit γ) := (hEach γ).1
  have hReal (γ : ZMod ν) : (∫ x in orbit γ, e x) = ∫ x in S, e x := (hEach γ).2.1
  have hObs (γ : ZMod ν) : obs (orbit γ) = obs S := (hEach γ).2.2
  refine ⟨fun γ => (hEach γ).2, MeasurableSet.iUnion hMeas, ?_, ?_⟩
  · calc
      (∫ x in ⋃ γ, orbit γ, e x) = ∑ γ : ZMod ν, ∫ x in orbit γ, e x :=
        integral_iUnion_fintype hMeas hDisjoint (fun _ => he.integrableOn)
      _ = ∑ _γ : ZMod ν, ∫ x in S, e x := Finset.sum_congr rfl fun γ _ => hReal γ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · rw [measure_iUnion hDisjoint hMeas]
    simp only [hObs, tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

end KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
