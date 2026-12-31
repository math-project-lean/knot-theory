import KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals
import KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
set_option maxHeartbeats 16000000

open KnotHolonomy.ProofExecution20261113
open OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals
open OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion

namespace KnotHolonomy.ProofExecution20261113.OriginalArbitraryLinearChartsRetainTheirActualProjectedBoundsAndOrdinaryDeck

open private continuous_inverse_on_actual_compact from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

private theorem projected_measurable (K : Set E4) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hK : MeasurableSet K) (hg : ContinuousOn g K) (hp : ∀ x ∈ K, (g x).PosDef)
    (hA : ∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K))
    (hJ : ∀ i j, MemLp (J i j) 2 ((volume : Measure E4).restrict K)) (p : Fin 6) :
    AEStronglyMeasurable (fun x => positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => A i x) (fun i j => J i j x))) p)
      ((volume : Measure E4).restrict K) := by
  have hi := continuous_inverse_on_actual_compact hg hp
  have he (i j : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hi
  have hc (q : Fin 6) : ContinuousOn (fun x => _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) p q) K := by
    simp_rw [_root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
    apply (Real.continuous_sqrt.comp_continuousOn'
      (continuous_id.matrix_det.comp_continuousOn' hg)).mul
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((he _ _).mul (he _ _)).mul continuousOn_const
  let b := fun x => nativePairRead (curvatureRow (fun i => A i x) (fun i j => J i j x))
  have hb (q : Fin 6) : AEStronglyMeasurable (fun x => b x q)
      ((volume : Measure E4).restrict K) :=
    (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_weak_curvature_has_its_local_l2_read K A J hA hJ
      (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q)).aestronglyMeasurable
  have hs : AEStronglyMeasurable
      (fun x => ∑ q : Fin 6, _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) p q • b x q)
      ((volume : Measure E4).restrict K) :=
    Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
      ((hc q).aemeasurable hK).aestronglyMeasurable.smul (hb q)
  exact (aestronglyMeasurable_const (b := (1 / 2 : ℝ))).smul ((hb p).add hs)

private theorem trivial_deck_action (k : ℤ) :
    (∀ x : E4, integerDeck 1 k x = x) ∧ integerLift 1 0 k = 1 ∧
    ∀ i j : Fin 4, integerRotationEntry 1 k i j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  obtain ⟨_, hSpatial, _, _, hOne, _, hLift, hLiftOne, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions 1 0
  have hIndex : Multiplicative.ofAdd (k : ZMod 1) = (1 : DeckGroup 1) :=
    Subsingleton.elim _ _
  have hDeck (x : E4) : integerDeck 1 k x = x := by
    change ASDAdjoint.deckCoordinates 1 k x = x
    rw [← hSpatial k x, hIndex, hOne]
  refine ⟨hDeck, ?_, ?_⟩
  · change KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge 0
      (ASDAdjoint.deckCircle 1 k) = 1
    rw [← hLift k, hIndex, hLiftOne]
  · intro i j
    rw [integerRotationEntry, hDeck]
    simp [S4StereographicMetric.basis, EuclideanSpace.inner_single_left, Matrix.one_apply,
      PiLp.single_apply]

private theorem trivial_adjoint (v : V) : actualAd 1 v = v := by
  have h := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  simpa using h.2.2.2.2 1 v

theorem the_actual_linear_chart_has_its_physical_projected_envelope_and_the_exact_order_one_deck_identities :
  ∀ (c : E4) (K O U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    IsCompact K → IsOpen O → U ⊆ O → O ⊆ K →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ j, OriginalNativeAffineWeakRows K O (A j) (J j)) →
    (∀ j i, MemLp (A j i) 4 ((volume : Measure E4).restrict K)) →
    P.det = LinearMap.det L.toLinearEquiv.toLinearMap →
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) →
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) →
    ∀ M : ℝ, 0 ≤ M →
    (∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        let F := curvatureRow (fun i => A n i x) (fun i j => J n i j x)
        let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
        ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) →
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) ∧
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck 1 k (x - x₀)
      (∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry 1 k i p * g₀ x p q * integerRotationEntry 1 k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry 1 k l i •
          actualAd (integerLift 1 0 k)⁻¹ (A₀ j l (centered k x))) := by
  intro c K O U g A J L P x₀ g₀ A₀ J₀ F₀ d₀ hK hO hUO hOK hgp hweak hA hdet hgc hpos M hM hb
  constructor
  · intro n p
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    obtain ⟨hw, hA', hae, _⟩ :=
      the_same_linear_chart_transfers_the_actual_weak_rows_null_sets_and_jacobians
        L K O (A n) (J n) hdet hK hO hOK (hweak n) (hA n)
    have hcurv :=
      (the_same_linear_normalization_keeps_the_actual_curvature_rows_and_mass_on_every_subregion
        L g K O (A n) (J n) hgp hdet hK hO hOK (hweak n) (hA n)).2.2.1
    have hK' := hK.measurableSet.preimage L.continuous.measurable
    have hsub : L ⁻¹' U ⊆ L ⁻¹' K := Set.preimage_mono (hUO.trans hOK)
    have hcont : ContinuousOn g₀ (L ⁻¹' K) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 (hgc i)
    have hac : physicalVolume (L ⁻¹' U) d₀ ≪ (volume : Measure E4).restrict (L ⁻¹' K) :=
      (withDensity_absolutelyContinuous ((volume : Measure E4).restrict (L ⁻¹' U))
        (fun x => ENNReal.ofReal (d₀ x))).trans
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl))
    have hm : AEStronglyMeasurable (fun x => ξ₀ n x p) (physicalVolume (L ⁻¹' U) d₀) :=
      (projected_measurable (L ⁻¹' K) g₀ (A₀ n) (J₀ n) hK' hcont hpos hA' hw.2.1 p).mono_ac hac
    have hbound : ∀ᵐ x ∂physicalVolume (L ⁻¹' U) d₀, ‖ξ₀ n x p‖ ≤ M := by
      apply hac.ae_le
      filter_upwards [hae K _ (hb n), ae_restrict_mem (μ := (volume : Measure E4)) hK'] with x hx hxK
      have heq : F₀ n x = (fun i j => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) •
          curvatureRow (fun k => A n k (L x)) (fun k l => J n k l (L x)) a b) :=
        funext fun i => funext fun j => hcurv x hxK i j
      change ‖positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x)) p‖ ≤ M
      rw [heq]
      exact hx p
    refine ⟨memLp_top_of_bound hm M hbound, ?_⟩
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_bound hbound
  · intro centered
    have hc (k : ℤ) (x : E4) : centered k x = x := by
      dsimp only [centered]
      rw [(trivial_deck_action k).1, add_comm, sub_add_cancel]
    constructor
    · intro k x _ _ i j
      have he := (trivial_deck_action k).2.2
      simp [hc, he, Matrix.one_apply]
    · intro j k i
      obtain ⟨_, hl, he⟩ := trivial_deck_action k
      exact Filter.Eventually.of_forall fun x => by
        simp [hc, hl, he, Matrix.one_apply, trivial_adjoint]

end KnotHolonomy.ProofExecution20261113.OriginalArbitraryLinearChartsRetainTheirActualProjectedBoundsAndOrdinaryDeck
