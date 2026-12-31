import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

noncomputable section
open Set MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckImagesPreserveTheirActualNativeEnergy

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)

def ExpectedActualOrthogonalChangePreservesItsNativeCurvatureContraction : Prop :=
  ∀ (O H : Matrix (Fin 4) (Fin 4) ℝ) (U : SU2) (F : Fin 4 → Fin 4 → V),
    let pulled := fun i j => ∑ p : Fin 4, ∑ q : Fin 4,
      (O p i * O q j) • actualAd U (F p q)
    metricTwoSquare (O * H * O.transpose) F = metricTwoSquare H pulled

def ExpectedActualDeckCurvaturePreservesItsOwnCutoffDensity : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ : E4) (K U : Set E4)
    (θ : E4 → ℝ) (g : MetricField) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (h : ℤ),
    let D := fun x : E4 => x₀ + integerDeck ν h (x - x₀)
    let O : Matrix (Fin 4) (Fin 4) ℝ := integerRotationEntry ν h
    let F := fun x => curvatureRow (fun i => A i x) (fun i j => J i j x)
    let e := nativeCutoffEnergyDensity K θ g A J
    MeasurableSet U → U ⊆ K → (∀ x ∈ U, θ x = 1) →
    (∀ x ∈ U, (g x).PosDef) →
    (∀ x ∈ U ∩ D ⁻¹' U, g (D x) = O * g x * O.transpose) →
    (∀ᵐ x ∂((volume : Measure E4).restrict (U ∩ D ⁻¹' U)), ∀ i j,
      F x i j = ∑ p : Fin 4, ∑ q : Fin 4,
        (O p i * O q j) • actualAd (integerLift ν ell h)⁻¹ (F (D x) p q)) →
    (fun x => e (D x)) =ᵐ[((volume : Measure E4).restrict (U ∩ D ⁻¹' U))] e

def ExpectedActualDeckImagesKeepTheirSamePhysicalEnergyMass : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ : E4) (U : Set E4) (e : E4 → ℝ) (h : ℤ),
    let D := fun x : E4 => x₀ + integerDeck ν h (x - x₀)
    let obs := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x))
    MeasurableSet U → Integrable e (volume : Measure E4) → (∀ x, 0 ≤ e x) →
    (fun x => e (D x)) =ᵐ[((volume : Measure E4).restrict (U ∩ D ⁻¹' U))] e →
    MeasurePreserving D (volume : Measure E4) (volume : Measure E4) ∧
    ∀ (S : Set E4), MeasurableSet S → S ⊆ U → D '' S ⊆ U →
      MeasurableSet (D '' S) ∧
      (∫ x in D '' S, e x) = (∫ x in S, e x) ∧ obs (D '' S) = obs S


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)

private def tensorWeight (H : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  fun a b => H a.1 b.1 * H a.2 b.2

private theorem tensorWeight_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    tensorWeight (A * B) = tensorWeight A * tensorWeight B := by
  ext a b
  simp only [tensorWeight, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

private theorem tensorWeight_transpose (O : Matrix (Fin 4) (Fin 4) ℝ) :
    tensorWeight O.transpose = (tensorWeight O).transpose :=
  rfl

private theorem weighted_inner_change {ι : Type*} [Fintype ι]
    (B H : Matrix ι ι ℝ) (F : ι → V) :
    let pull := fun i => ∑ a : ι, B a i • F a
    (∑ a : ι, ∑ b : ι, (B * H * B.transpose) a b * inner ℝ (F a) (F b)) =
      ∑ i : ι, ∑ j : ι, H i j * inner ℝ (pull i) (pull j) := by
  intro pull
  let C := B * H
  have hRight (v : V) (j : ι) : inner ℝ v (pull j) =
      ∑ b : ι, B b j * inner ℝ v (F b) := by
    change inner ℝ v (∑ b : ι, B b j • F b) = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun b _ => real_inner_smul_right v (F b) (B b j)
  have hLeft (v : V) (i : ι) : inner ℝ (pull i) v =
      ∑ a : ι, B a i * inner ℝ (F a) v := by
    change inner ℝ (∑ a : ι, B a i • F a) v = _
    rw [sum_inner]
    exact Finset.sum_congr rfl fun a _ => real_inner_smul_left (F a) v (B a i)
  calc
    (∑ a : ι, ∑ b : ι, (B * H * B.transpose) a b * inner ℝ (F a) (F b)) =
        ∑ a : ι, ∑ j : ι, C a j * inner ℝ (F a) (pull j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        (∑ b : ι, (C * B.transpose) a b * inner ℝ (F a) (F b)) =
            ∑ b : ι, ∑ j : ι, (C a j * B b j) * inner ℝ (F a) (F b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          change (∑ j : ι, C a j * B b j) * inner ℝ (F a) (F b) = _
          rw [Finset.sum_mul]
        _ = ∑ j : ι, ∑ b : ι, (C a j * B b j) * inner ℝ (F a) (F b) := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hRight, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
    _ = ∑ j : ι, ∑ a : ι, C a j * inner ℝ (F a) (pull j) := Finset.sum_comm
    _ = ∑ j : ι, ∑ i : ι, H i j * inner ℝ (pull i) (pull j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (∑ a : ι, C a j * inner ℝ (F a) (pull j)) =
            ∑ a : ι, ∑ i : ι, (B a i * H i j) * inner ℝ (F a) (pull j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          change (∑ i : ι, B a i * H i j) * inner ℝ (F a) (pull j) = _
          rw [Finset.sum_mul]
        _ = ∑ i : ι, ∑ a : ι, (B a i * H i j) * inner ℝ (F a) (pull j) := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hLeft, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm (B a i) (H i j), mul_assoc]
    _ = _ := Finset.sum_comm


theorem the_actual_orthogonal_change_preserves_its_native_curvature_contraction :
    ExpectedActualOrthogonalChangePreservesItsNativeCurvatureContraction := by
  intro O H U F pulled
  let FAd := fun a : Fin 4 × Fin 4 => actualAd U (F a.1 a.2)
  let P := fun i : Fin 4 × Fin 4 => ∑ a : Fin 4 × Fin 4, tensorWeight O a i • FAd a
  calc
    metricTwoSquare (O * H * O.transpose) F =
        (1 / 2 : ℝ) * ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
          tensorWeight (O * H * O.transpose) a b * inner ℝ (FAd a) (FAd b) := by
      simp only [metricTwoSquare, Fintype.sum_prod_type, tensorWeight, FAd,
        LinearIsometryEquiv.inner_map_map]
    _ = (1 / 2 : ℝ) * ∑ i : Fin 4 × Fin 4, ∑ j : Fin 4 × Fin 4,
          tensorWeight H i j * inner ℝ (P i) (P j) := by
      rw [tensorWeight_mul, tensorWeight_mul, tensorWeight_transpose]
      exact congrArg ((1 / 2 : ℝ) * ·)
        (weighted_inner_change (tensorWeight O) (tensorWeight H) FAd)
    _ = metricTwoSquare H pulled := by
      simp only [metricTwoSquare, Fintype.sum_prod_type, tensorWeight, FAd, P, pulled]

private theorem actual_deck_linear_isometry (ν : ℕ) [NeZero ν] (h : ℤ) :
    ∃ L : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, L x = integerDeck ν h x := by
  obtain ⟨O, hO, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  exact ⟨O (Multiplicative.ofAdd (h : ZMod ν)), hO h⟩

private theorem actual_deck_rotation_orthogonal (ν : ℕ) [NeZero ν] (h : ℤ) :
    let O : Matrix (Fin 4) (Fin 4) ℝ := integerRotationEntry ν h
    O.transpose * O = 1 := by
  classical
  intro O
  obtain ⟨L, hL⟩ := actual_deck_linear_isometry ν h
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hBasis (i : Fin 4) : b i = S4StereographicMetric.basis i :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hCoeff (i j : Fin 4) :
      integerRotationEntry ν h i j = inner ℝ (b i) (L (b j)) := by
    simp only [integerRotationEntry, hBasis, hL]
  ext i j
  change (∑ p : Fin 4, integerRotationEntry ν h p i * integerRotationEntry ν h p j) =
    (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  simp_rw [hCoeff]
  calc
    (∑ p : Fin 4, inner ℝ (b p) (L (b i)) * inner ℝ (b p) (L (b j))) =
        ∑ p : Fin 4, inner ℝ (L (b i)) (b p) * inner ℝ (b p) (L (b j)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [real_inner_comm (b p) (L (b i))]
    _ = inner ℝ (L (b i)) (L (b j)) := b.sum_inner_mul_inner _ _
    _ = _ := by
      rw [L.inner_map_map]
      simpa only [Matrix.one_apply] using orthonormal_iff_ite.mp b.orthonormal i j

theorem the_same_actual_deck_curvature_preserves_its_cutoff_density :
    ExpectedActualDeckCurvaturePreservesItsOwnCutoffDensity := by
  classical
  intro ν ell hν x₀ K U θ g A J h D O F e hU hUK hθ _hPos hMetric hCurv
  obtain ⟨L, hL⟩ := actual_deck_linear_isometry ν h
  have hDCont : Continuous D := by
    change Continuous (fun x : E4 => x₀ + integerDeck ν h (x - x₀))
    have hCont : Continuous (fun x : E4 => x₀ + L (x - x₀)) :=
      continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
    simpa only [hL] using hCont
  have hRegion : MeasurableSet (U ∩ D ⁻¹' U) := hU.inter (hU.preimage hDCont.measurable)
  have hOtO : O.transpose * O = 1 := actual_deck_rotation_orthogonal ν h
  have hOOt : O * O.transpose = 1 := mul_eq_one_comm.mp hOtO
  have hInvO : O⁻¹ = O.transpose := Matrix.inv_eq_left_inv hOtO
  have hInvOt : (O.transpose)⁻¹ = O := Matrix.inv_eq_left_inv hOOt
  have hCutoff (x : E4) (hx : x ∈ U) : e x = nativeObservedEnergyDensity g A J x := by
    change K.indicator (fun y => θ y * nativeObservedEnergyDensity g A J y) x =
      nativeObservedEnergyDensity g A J x
    rw [Set.indicator_of_mem (hUK hx), hθ x hx, one_mul]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hRegion, hCurv] with x hx hFx
  have hInv : (g (D x))⁻¹ = O * (g x)⁻¹ * O.transpose := by
    rw [hMetric x hx, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hInvO, hInvOt, ← Matrix.mul_assoc]
  have hDet : (g (D x)).det = (g x).det := by
    rw [hMetric x hx, Matrix.det_mul_right_comm, hOOt, one_mul]
  have hPull : (fun i j => ∑ p : Fin 4, ∑ q : Fin 4,
      (O p i * O q j) • actualAd (integerLift ν ell h)⁻¹ (F (D x) p q)) = F x :=
    funext fun i => funext fun j => (hFx i j).symm
  have hEnergy : metricTwoSquare (g (D x))⁻¹ (F (D x)) =
      metricTwoSquare (g x)⁻¹ (F x) := by
    rw [hInv]
    exact (the_actual_orthogonal_change_preserves_its_native_curvature_contraction O (g x)⁻¹
      (integerLift ν ell h)⁻¹ (F (D x))).trans (congrArg (metricTwoSquare (g x)⁻¹) hPull)
  have hDx : D x ∈ U := hx.2
  change e (D x) = e x
  rw [hCutoff (D x) hDx, hCutoff x hx.1]
  change Real.sqrt ((g (D x)).det) * (Real.sqrt (metricTwoSquare (g (D x))⁻¹ (F (D x)))) ^ 2 =
    Real.sqrt ((g x).det) * (Real.sqrt (metricTwoSquare (g x)⁻¹ (F x))) ^ 2
  rw [hDet, hEnergy]

theorem the_same_actual_deck_images_keep_their_physical_energy_mass :
    ExpectedActualDeckImagesKeepTheirSamePhysicalEnergyMass := by
  classical
  intro ν hν x₀ U e h D obs _hU he hNonneg hInvariant
  obtain ⟨L, hL⟩ := actual_deck_linear_isometry ν h
  let DEquiv := ((MeasurableEquiv.addRight (-x₀)).trans L.toMeasurableEquiv).trans
    (MeasurableEquiv.addLeft x₀)
  have hDEquiv : (DEquiv : E4 → E4) = D := by
    funext x
    change x₀ + L (x + -x₀) = x₀ + integerDeck ν h (x - x₀)
    rw [← sub_eq_add_neg, hL]
  have hPresEquiv : MeasurePreserving DEquiv (volume : Measure E4) (volume : Measure E4) :=
    (measurePreserving_add_left volume x₀).comp
      (L.measurePreserving.comp (measurePreserving_add_right volume (-x₀)))
  have hPres : MeasurePreserving D (volume : Measure E4) (volume : Measure E4) :=
    hDEquiv ▸ hPresEquiv
  have hEmb : MeasurableEmbedding D := hDEquiv ▸ DEquiv.measurableEmbedding
  refine ⟨hPres, ?_⟩
  intro S hS hSU hImageU
  have hImage : MeasurableSet (D '' S) := hEmb.measurableSet_image.2 hS
  have hRegion : S ⊆ U ∩ D ⁻¹' U :=
    fun x hx => ⟨hSU hx, hImageU ⟨x, hx, rfl⟩⟩
  have hInvariantOnS : (fun x => e (D x)) =ᵐ[((volume : Measure E4).restrict S)] e :=
    ae_mono (Measure.restrict_mono_set volume hRegion) hInvariant
  have hMass : (∫ x in D '' S, e x) = ∫ x in S, e x :=
    (hPres.setIntegral_image_emb hEmb e S).trans (integral_congr_ae hInvariantOnS)
  have hDensity (T : Set E4) (hT : MeasurableSet T) :
      obs T = ENNReal.ofReal (∫ x in T, e x) := by
    calc
      obs T = ∫⁻ x in T, ENNReal.ofReal (e x) := withDensity_apply _ hT
      _ = ENNReal.ofReal (∫ x in T, e x) :=
        (ofReal_integral_eq_lintegral_ofReal he.integrableOn (Filter.Eventually.of_forall hNonneg)).symm
  exact ⟨hImage, hMass, by rw [hDensity (D '' S) hImage, hDensity S hS, hMass]⟩

end KnotHolonomy.ProofExecution20261113.OriginalDeckImagesPreserveTheirActualNativeEnergy
