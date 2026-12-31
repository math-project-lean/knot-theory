import KnotHolonomy.Dots.Development.SphereIntegration.EuclideanMetric
import KnotHolonomy.Dots.Development.SphereIntegration.RadialFubini
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

noncomputable section
open Set MeasureTheory Metric
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket actualAd)
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges

abbrev E₃ := EuclideanSpace ℝ (Fin 3)
abbrev capBasis (i : Fin 3) : E₃ := EuclideanSpace.basisFun (Fin 3) ℝ i
abbrev capBall : Set E₃ := Metric.ball 0 (1/2 : ℝ)
abbrev capVolume : Measure E₃ := (volume : Measure E₃).restrict capBall
abbrev CapL2 (T : Type) [NormedAddCommGroup T] : Type := Lp T 2 capVolume
abbrev CapL4 (T : Type) [NormedAddCommGroup T] : Type := Lp T 4 capVolume

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E4) 1)
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

def actualCapChart (p : S3) (x : E₃) : S3 :=
  rotatedChart p (SphereChart.euclideanCoordinates.symm ((5:ℝ) • x))

def nativeCapFactor (x : E₃) : ℝ := 20 / (25 * ‖x‖ ^ 2 + 4)

def actualCapDerivative (p : S3) (x : E₃) : E₃ →L[ℝ] E4 :=
  fderiv ℝ (fun y : E₃ => (actualCapChart p y : E4)) x

/-- The genuine pullback of the same ordered native one-form, no independent
connection and no new physical radius. -/
def actualCapConnection (p : S3) (B : IntrinsicOneFormCoefficients) (i : Fin 3)
    (x : E₃) : V :=
  ∑ k : Fin 3, ⟪X k (actualCapChart p x : E4), actualCapDerivative p x (capBasis i)⟫_ℝ •
      B k (actualCapChart p x)

def actualCapCurvature (p : S3) (B : IntrinsicOneFormCoefficients)
    (i j : Fin 3) (x : E₃) : V :=
  ∑ k : Fin 3, ∑ l : Fin 3,
    (⟪X k (actualCapChart p x : E4), actualCapDerivative p x (capBasis i)⟫_ℝ *
      ⟪X l (actualCapChart p x : E4), actualCapDerivative p x (capBasis j)⟫_ℝ) •
        nativeCurvature B (actualCapChart p x) k l

def actualRoundCurvatureMass (B : IntrinsicOneFormCoefficients) : ℝ≥0∞ :=
  ∫⁻ p : S3, ENNReal.ofReal (nativeNonlinearCurvatureDensity B p) ∂sphereSurfaceMeasure

def actualSouthPole : S3 :=
  ⟨-(SphereChart.northPole : E4), by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg]
    exact (dist_zero_right (SphereChart.northPole : E4)).symm.trans
      (Metric.mem_sphere.1 SphereChart.northPole.property)
    ⟩

/-- The same ordinary product split, on the actual four-dimensional Hilbert
coordinates. Its first coordinate is artificial and never indexes the source
sphere on which B is given. -/
def actualSlabSpatialProjection : E4 →L[ℝ] E₃ :=
  (SphereChart.euclideanCoordinates.toContinuousLinearMap.comp angularPart).comp
    ambientCoordinates.toContinuousLinearMap

def actualSlabConnection (p : S3) (B : IntrinsicOneFormCoefficients) : Fin 4 → E4 → V :=
  Fin.cases (fun _ => 0) (fun i z => actualCapConnection p B i (actualSlabSpatialProjection z))

def actualCapOutwardFirstMatrix (p : S3) (x : E₃) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.cases ((actualCapChart p x : E4) j)
    (fun k => actualCapDerivative p x (capBasis k) j) i

def actualCapFrameSquare (p : S3) (B : IntrinsicOneFormCoefficients) (x : E₃) : ℝ :=
  (1/2:ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖actualCapCurvature p B i j x‖ ^ 2

open KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature originalBallCurvatureEnergy)

def ExactB2811ActualScaledCapSlabGeometry : Prop :=
  (actualCapChart SphereChart.northPole '' capBall ∪
    actualCapChart actualSouthPole '' capBall = (univ : Set S3)) ∧
  (∀ p : S3, ∀ x : E₃, 0 < nativeCapFactor x ∧ nativeCapFactor x ≤ 5 ∧
    (actualCapOutwardFirstMatrix p x).det = nativeCapFactor x ^ 3) ∧
  (∀ p : S3, ∀ f : S3 → ℝ≥0∞, Measurable f →
    (∫⁻ q : S3, f q ∂sphereSurfaceMeasure) =
      ∫⁻ x : E₃, ENNReal.ofReal (nativeCapFactor x ^ 3) * f (actualCapChart p x)) ∧
  ∀ (p : S3) (B : IntrinsicOneFormCoefficients),
    (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) →
    (∀ i, ContDiff ℝ ∞ (actualSlabConnection p B i)) ∧
    (∀ z j, originalCurvature (actualSlabConnection p B) 0 j z = 0 ∧
      originalCurvature (actualSlabConnection p B) j 0 z = 0) ∧
    (∀ z i j, originalCurvature (actualSlabConnection p B) i.succ j.succ z =
      actualCapCurvature p B i j (actualSlabSpatialProjection z)) ∧
    (∀ x, actualCapFrameSquare p B x =
      nativeCapFactor x ^ 4 * nativeNonlinearCurvatureDensity B (actualCapChart p x)) ∧
    originalBallCurvatureEnergy (fun _ => 1) (fun _ => 1) (actualSlabConnection p B) 1 ≤
      (10:ℝ≥0∞) * actualRoundCurvatureMass B

private theorem scaledEuclideanRadius (y : E₃) :
    OrientedSphereChart.squaredRadius (SphereChart.euclideanCoordinates.symm y) = ‖y‖ ^ 2 := by
  have h := sourceEuclideanCoordinates_pairing y y
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq] at h
  simpa only [OrientedSphereChart.squaredRadius,pow_two] using h

private theorem scaledEuclideanRadius_five (x : E₃) :
    OrientedSphereChart.squaredRadius (SphereChart.euclideanCoordinates.symm ((5:ℝ) • x)) =
      25 * ‖x‖ ^ 2 := by
  rw [scaledEuclideanRadius,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (5:ℝ))]
  ring

theorem nativeCapFactor_pos (x : E₃) : 0 < nativeCapFactor x := by
  unfold nativeCapFactor
  positivity

theorem nativeCapFactor_le_five (x : E₃) : nativeCapFactor x ≤ 5 := by
  unfold nativeCapFactor
  apply (div_le_iff₀ (by positivity : 0 < (25:ℝ) * ‖x‖ ^ 2 + 4)).2
  linarith only [sq_nonneg ‖x‖]

theorem nativeCapFactor_ge_on_closed_unit_ball (x : E₃) (hx : ‖x‖ ≤ 1) :
    (20/29:ℝ) ≤ nativeCapFactor x := by
  have h := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1)).2 hx
  unfold nativeCapFactor
  apply (le_div_iff₀ (by positivity : 0 < (25:ℝ) * ‖x‖ ^ 2 + 4)).2
  linarith only [h]

theorem actualCapChart_smooth (p : S3) :
    ContMDiff 𝓘(ℝ,E₃) (𝓡 3) ∞ (actualCapChart p) := by
  unfold actualCapChart
  have hs : ContDiff ℝ ∞ (fun x : E₃ => (5:ℝ) • x) := contDiff_id.const_smul 5
  have h := SphereChart.euclideanCoordinates.symm.contDiff.comp hs
  exact (rotatedChart_contMDiff p).comp h.contMDiff

private theorem actualCapChart_ambient_eq (p : S3) (x : E₃) :
    (actualCapChart p x : E4) = rotatedEuclideanMap p ((5:ℝ) • x) := rfl

theorem actualCapDerivative_has_its_scaled_original_Gram (p : S3) (x u v : E₃) :
    ⟪actualCapDerivative p x u, actualCapDerivative p x v⟫_ℝ =
      nativeCapFactor x ^ 2 * ⟪u, v⟫_ℝ := by
  have hR : ContDiff ℝ ∞ (rotatedEuclideanMap p) :=
    (rotatedAmbientMap_contDiff p).comp SphereChart.euclideanCoordinates.symm.contDiff
  have hscale : HasFDerivAt (fun z : E₃ => (5:ℝ) • z)
      ((5:ℝ) • ContinuousLinearMap.id ℝ E₃) x := by
    change HasFDerivAt ((5:ℝ) • ⇑(ContinuousLinearMap.id ℝ E₃)) _ x
    exact ((ContinuousLinearMap.id ℝ E₃).hasFDerivAt (x := x)).const_smul 5
  have hD := ((hR.differentiable (by simp) ((5:ℝ) • x)).hasFDerivAt.comp x hscale).fderiv
  have hDA : actualCapDerivative p x =
      fderiv ℝ (rotatedEuclideanMap p) ((5:ℝ) • x) ∘SL ((5:ℝ) • ContinuousLinearMap.id ℝ E₃) := hD
  rw [hDA]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [real_inner_smul_left,real_inner_smul_right,rotatedEuclideanMap_derivative_inner,scaledEuclideanRadius_five]
  unfold nativeCapFactor
  ring

theorem actualCapChart_same_pole_coordinate (p : S3) (x : E₃) :
    ⟪(p : E4), (actualCapChart p x : E4)⟫_ℝ =
      (25 * ‖x‖ ^ 2 - 4) / (25 * ‖x‖ ^ 2 + 4) := by
  let y := SphereChart.euclideanCoordinates.symm ((5:ℝ) • x)
  change ⟪(p : E4), poleRotation p (OrientedSphereChart.ambientMap y)⟫_ℝ = _
  have hrot : poleRotation p (SphereChart.northPole : E4) = (p : E4) :=
    congrArg (fun u : S3 => (u : E4)) (poleRotation_sphere_north p)
  rw [← hrot,(poleRotation p).inner_map_map,
    OrientedSphereChart.ambientMap_formula]
  change ⟪EuclideanSpace.single 0 1, _⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]
  simp only [Matrix.cons_val_zero, map_one, one_mul]
  rw [show OrientedSphereChart.squaredRadius y = 25 * ‖x‖ ^ 2 from scaledEuclideanRadius_five x]

private theorem capPoleCoordinate_lt_iff (p : S3) (x : E₃) :
    ⟪(p : E4), (actualCapChart p x : E4)⟫_ℝ < (9/41:ℝ) ↔ ‖x‖ < (1/2:ℝ) := by
  rw [actualCapChart_same_pole_coordinate, div_lt_iff₀ (by positivity : 0 < (25:ℝ) * ‖x‖^2 + 4)]
  constructor
  · intro h
    have hx : ‖x‖ ^ 2 < (1/2:ℝ) ^ 2 := by linarith only [h]
    exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1/2)).1 hx
  · intro h
    have hx := (sq_lt_sq₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1/2)).2 h
    linarith only [hx]

theorem actualCapChart_is_the_native_overlapping_pole_patch (p q : S3) :
    q ∈ actualCapChart p '' capBall ↔ ⟪(p : E4), (q : E4)⟫_ℝ < (9/41:ℝ) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (capPoleCoordinate_lt_iff p x).2 (by simpa only [capBall,Metric.mem_ball,dist_zero_right] using hx)
  · intro h
    have hq : q ≠ p := by
      intro e
      have hp : ‖(p : E4)‖ = 1 :=
        (dist_zero_right (p:E4)).symm.trans (Metric.mem_sphere.1 p.property)
      rw [e,real_inner_self_eq_norm_sq,hp] at h
      norm_num at h
    let x : E₃ := (1/5:ℝ) • SphereChart.euclideanCoordinates (rotatedChartInverse p q)
    have hx : actualCapChart p x = q := by
      unfold actualCapChart
      rw [show (5:ℝ) • x = SphereChart.euclideanCoordinates (rotatedChartInverse p q) by
        dsimp [x]
        rw [smul_smul,show (5:ℝ)*(1/5:ℝ)=1 by norm_num,one_smul]]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact rotatedChart_right_inv p q hq
    have hnx : ‖x‖ < (1/2:ℝ) := (capPoleCoordinate_lt_iff p x).1 (by simpa only [hx] using h)
    exact ⟨x,by simpa only [capBall,Metric.mem_ball,dist_zero_right] using hnx,hx⟩

theorem actualNativeCaps_cover_the_same_sphere :
    actualCapChart SphereChart.northPole '' capBall ∪
    actualCapChart actualSouthPole '' capBall = (univ : Set S3) := by
  apply Set.eq_univ_iff_forall.2
  intro q
  by_cases h : ⟪(SphereChart.northPole : E4),(q : E4)⟫_ℝ < (9/41:ℝ)
  · exact Or.inl ((actualCapChart_is_the_native_overlapping_pole_patch _ q).2 h)
  · apply Or.inr
    apply (actualCapChart_is_the_native_overlapping_pole_patch _ q).2
    change ⟪-(SphereChart.northPole : E4),(q:E4)⟫_ℝ < (9/41:ℝ)
    rw [inner_neg_left]
    linarith only [le_of_not_gt h]

private theorem actualCapDerivative_basis_as_old_row (p : S3) (x : E₃) (i : Fin 3) :
    actualCapDerivative p x (capBasis i) =
      (5:ℝ) • fderiv ℝ (rotatedAmbientMap p)
        (SphereChart.euclideanCoordinates.symm ((5:ℝ) • x)) (Pi.single i 1) := by
  have hR : ContDiff ℝ ∞ (rotatedEuclideanMap p) :=
    (rotatedAmbientMap_contDiff p).comp SphereChart.euclideanCoordinates.symm.contDiff
  have hscale : HasFDerivAt (fun z : E₃ => (5:ℝ) • z)
      ((5:ℝ) • ContinuousLinearMap.id ℝ E₃) x := by
    change HasFDerivAt ((5:ℝ) • ⇑(ContinuousLinearMap.id ℝ E₃)) _ x
    exact ((ContinuousLinearMap.id ℝ E₃).hasFDerivAt (x := x)).const_smul 5
  have hD := ((hR.differentiable (by simp) ((5:ℝ) • x)).hasFDerivAt.comp x hscale).fderiv
  have hi : SphereChart.euclideanCoordinates.symm (capBasis i) = Pi.single i (1:ℝ) := by
    rw [capBasis,EuclideanSpace.basisFun_apply]
    rfl
  have hDA : actualCapDerivative p x =
      fderiv ℝ (rotatedEuclideanMap p) ((5:ℝ) • x) ∘SL ((5:ℝ) • ContinuousLinearMap.id ℝ E₃) := hD
  rw [hDA, rotatedEuclideanMap_fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, hi]

theorem actualCap_has_its_positive_ordered_outward_determinant (p : S3) (x : E₃) :
    (actualCapOutwardFirstMatrix p x).det = nativeCapFactor x ^ 3 := by
  let y := SphereChart.euclideanCoordinates.symm ((5:ℝ) • x)
  let R := Matrix.diagonal (Fin.cases (1:ℝ) (fun _ : Fin 3 => (5:ℝ)))
  have he : actualCapOutwardFirstMatrix p x = R * rotatedOutwardFirstFrame p y := by
    ext i j
    rw [Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun k => ?_) i
    · change (actualCapChart p x : E4) j =
        (1:ℝ) * ((rotatedChart p y : S3) : E4) j
      rw [one_mul]
      rfl
    · have hrow : rotatedOutwardFirstFrame p y k.succ j =
          (fderiv ℝ (rotatedAmbientMap p) y (Pi.single k 1)) j := by
        fin_cases k <;> rfl
      rw [hrow]
      change actualCapDerivative p x (capBasis k) j =
        (5:ℝ) * (fderiv ℝ (rotatedAmbientMap p) y (Pi.single k 1)) j
      rw [actualCapDerivative_basis_as_old_row]
      rfl
  have hR : R.det = (5:ℝ)^3 := by
    norm_num [R,Matrix.det_diagonal,Fin.prod_univ_succ]
  rw [he, Matrix.det_mul, hR, rotatedOutwardFirstFrame_det]
  change (5:ℝ)^3 * (4 / (OrientedSphereChart.squaredRadius y + 4)) ^ 3 =
    nativeCapFactor x ^ 3
  rw [show OrientedSphereChart.squaredRadius y = 25*‖x‖^2 from scaledEuclideanRadius_five x]
  unfold nativeCapFactor
  ring

theorem actualCap_reads_the_same_native_measure_with_its_cubed_factor (p : S3)
    (f : S3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : S3, f q ∂sphereSurfaceMeasure) =
      ∫⁻ x : E₃, ENNReal.ofReal (nativeCapFactor x ^ 3) * f (actualCapChart p x) := by
  let r : R3 → ℝ≥0∞ := fun u => ENNReal.ofReal (chartDensity u) * f (rotatedChart p u)
  let e := SphereChart.euclideanCoordinates.symm
  let h : E₃ → ℝ≥0∞ := r ∘ e
  let S : E₃ → E₃ := fun x => (5:ℝ) • x
  let K : ℝ≥0∞ := ENNReal.ofReal ((5:ℝ)^3)
  let J : ℝ≥0∞ := ENNReal.ofReal (((5:ℝ)^3)⁻¹)
  have hp : Measurable (rotatedChart p) := (rotatedChart_contMDiff p).continuous.measurable
  have hρ : Measurable (fun u : R3 => ENNReal.ofReal (chartDensity u)) :=
    chartDensity_continuous.measurable.ennreal_ofReal
  have hr : Measurable r := hρ.mul (hf.comp hp)
  have he : MeasurePreserving e := sourceEuclideanCoordinates_symm_measurePreserving
  have hh : Measurable h := hr.comp he.measurable
  have hS : Measurable S := (continuous_const_smul (5:ℝ)).measurable
  have hOne : (∫⁻ q : S3, f q ∂sphereSurfaceMeasure) = ∫⁻ y : R3, r y := by
    rw [sphereSurfaceMeasure_eq_toSphere, toSphere_eq_map_rotatedChart p, lintegral_map hf hp]
    exact lintegral_withDensity_eq_lintegral_mul (volume : Measure R3) hρ (hf.comp hp)
  have hTwo : (∫⁻ y : R3, r y) = ∫⁻ x : E₃, h x := by
    change (∫⁻ y : R3, r y) = ∫⁻ x : E₃, r (e x)
    rw [← lintegral_map hr he.measurable,he.map_eq]
  have hScale : Measure.map S (volume : Measure E₃) = J • (volume : Measure E₃) := by
    have h := Measure.map_addHaar_smul (volume : Measure E₃) (by norm_num : (5:ℝ) ≠ 0)
    have hdim : Module.finrank ℝ E₃ = 3 := by simp [E₃]
    rw [hdim,abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (5:ℝ)^3))] at h
    exact h
  have hIntegral : (∫⁻ x : E₃, h (S x)) = J * (∫⁻ y : E₃, h y) := by
    rw [← lintegral_map hh hS,hScale,lintegral_smul_measure,smul_eq_mul]
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCancel : K * J = 1 := by
    dsimp only [K,J]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (5:ℝ)^3),
      mul_inv_cancel₀ (by norm_num : (5:ℝ)^3 ≠ 0),ENNReal.ofReal_one]
  have hScale' : (∫⁻ y : E₃, h y) = K * (∫⁻ x : E₃, h (S x)) := by
    calc
      _ = (K*J) * (∫⁻ y : E₃, h y) := by rw [hCancel,one_mul]
      _ = _ := by rw [mul_assoc,← hIntegral]
  rw [hOne,hTwo,hScale',← lintegral_const_mul' K (fun x => h (S x)) hKtop]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((5:ℝ)^3) *
      (ENNReal.ofReal (chartDensity (SphereChart.euclideanCoordinates.symm ((5:ℝ) • x))) *
        f (actualCapChart p x)) = _
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ (5:ℝ)^3)]
  congr 2
  unfold chartDensity nativeCapFactor
  rw [scaledEuclideanRadius_five]
  ring

open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
  (frame3 frame4 row3 originalF)
open private frame_inner frame_first
  from KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
open private liftRadial liftRadial_smoothAt actual_frame_vector_expansion actual_frame_OB actual_frame_OB_eq
  from KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open private evaluateCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
open private physicalForm physicalForm_apply physicalForm_on_basis physicalForm_smooth physicalForm_jet_basis physical_bilinear_read
  from KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature

private abbrev puncturedAmbient : Set E4 := {(0:E4)}ᶜ

private theorem puncturedAmbient_open : IsOpen puncturedAmbient := isClosed_singleton.isOpen_compl

private theorem actualSpherePoint_ne_zero (q : S3) : (q:E4) ≠ 0 := by
  have hn : ‖(q:E4)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using q.property
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)

private theorem radialDirection_on_this_sphere (q : S3) : radialDirection (q:E4) = q := by
  simpa only [one_smul] using radialDirection_pos_smul (1:ℝ) (by norm_num) q

/-- The actual ambient one-form extending the given native B near the unit
sphere. No smoothness of the radial extension at the origin is asserted. -/
private def sameAmbientExtension (B : IntrinsicOneFormCoefficients) (j : Fin 4) (z : E4) : V :=
  ∑ k : Fin 3, (X k z : E4) j • liftRadial (B k) z

private theorem sameAmbientExtension_smooth (B : IntrinsicOneFormCoefficients)
    (hB : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B k)) (j : Fin 4) :
    ContDiffOn ℝ ∞ (sameAmbientExtension B j) puncturedAmbient := by
  unfold sameAmbientExtension
  refine ContDiffOn.sum fun k _ => ?_
  have hL : ContDiff ℝ ∞ (fun z : E4 => (X k z : E4) j) :=
    ((EuclideanSpace.proj j).comp (X k)).contDiff
  apply hL.contDiffOn.smul
  intro z hz
  exact (liftRadial_smoothAt (hB k) (by simpa [puncturedAmbient] using hz)).contDiffWithinAt

private theorem physicalForm_of_sameAmbientExtension (B : IntrinsicOneFormCoefficients) (q : S3)
    (w : E4) :
    physicalForm (sameAmbientExtension B) (q:E4) w =
      ∑ k : Fin 3, ⟪X k (q:E4), w⟫_ℝ • B k q := by
  rw [physicalForm_apply]
  simp only [sameAmbientExtension,liftRadial,radialDirection_on_this_sphere,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1

private theorem sameAmbientExtension_recovers_B (B : IntrinsicOneFormCoefficients) :
    actualNativePulledOneForm (0:E4) 1 (sameAmbientExtension B) = B := by
  funext i q
  unfold actualNativePulledOneForm
  simp only [one_smul,zero_add]
  rw [← physicalForm_apply,← the_same_native_X_is_its_actual_positive_frame,
    physicalForm_of_sameAmbientExtension]
  have h (k : Fin 3) :
      ⟪X k (q:E4), X i (q:E4)⟫_ℝ = if k = i then 1 else 0 := by
    rw [the_same_native_X_is_its_actual_positive_frame,the_same_native_X_is_its_actual_positive_frame]
    simpa only [frame3,Fin.succ_inj] using frame_inner q k.succ i.succ
  rw [Finset.sum_eq_single i]
  · have hii : ⟪X i (q:E4), X i (q:E4)⟫_ℝ = 1 := (h i).trans (by simp)
    rw [hii,one_smul]
  · intro k _ hki
    simp [h,hki]
  · simp

private def ambientCartanBilin (A : Fin 4 → E4 → V) (z : E4) : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V :=
  let F := physicalForm A z
  let D := fderiv ℝ (physicalForm A) z
  LinearMap.mk₂ ℝ (fun u w => D u w - D w u + bracket (F u) (F w))
    (by intro u w v; simp only [map_add,_root_.add_apply]; abel)
    (by intro t u v; simp only [map_smul,_root_.smul_apply,smul_sub,smul_add])
    (by intro u w v; simp only [map_add,_root_.add_apply]; abel)
    (by intro u t v; simp only [map_smul,_root_.smul_apply,smul_sub,smul_add])

private theorem ambientCartanBilin_coordinate (A : Fin 4 → E4 → V) (O : Set E4)
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (z : E4) (hz : z ∈ O)
    (i j : Fin 4) :
    ambientCartanBilin A z (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
      originalCurvature A i j z := by
  unfold ambientCartanBilin originalCurvature
  simp only [LinearMap.mk₂_apply,physicalForm_jet_basis A O hO hA z hz,physicalForm_on_basis]

private theorem sameAmbientExtension_actual_native_Cartan
    (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (q : S3) (i j : Fin 3) :
    ambientCartanBilin (sameAmbientExtension B) (q:E4) (X i (q:E4)) (X j (q:E4)) =
      nativeCurvature B q i j := by
  let A := sameAmbientExtension B
  let J (k l : Fin 4) (z : E4) := fderiv ℝ (A l) z (S4StereographicMetric.basis k)
  have hA (k : Fin 4) : ContDiffOn ℝ ∞ (A k) puncturedAmbient :=
    sameAmbientExtension_smooth B hB k
  have hP (p : S3) : (0:E4) + (1:ℝ) • (p:E4) ∈ puncturedAmbient := by
    simpa [puncturedAmbient] using actualSpherePoint_ne_zero p
  obtain ⟨C,ε,hC,hε,hSupply⟩ :=
    the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs
  have hPull := (hSupply (0:E4) 1 puncturedAmbient A J (by norm_num) puncturedAmbient_open
    hP hA (by intro p i j; rfl)).2.1 q i j
  rw [sameAmbientExtension_recovers_B B] at hPull
  rw [hPull]
  rw [the_same_native_X_is_its_actual_positive_frame,the_same_native_X_is_its_actual_positive_frame]
  rw [physical_bilinear_read]
  unfold row3 evaluateCurvature originalF
  simp only [zero_add,one_smul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact ambientCartanBilin_coordinate A puncturedAmbient puncturedAmbient_open hA (q:E4)
    (by simpa [puncturedAmbient] using actualSpherePoint_ne_zero q) k l

private theorem actualNativeTangent_expansion (q : S3) (u : E4) (hu : ⟪u,(q:E4)⟫_ℝ = 0) :
    (∑ k : Fin 3, ⟪X k (q:E4), u⟫_ℝ • X k (q:E4)) = u := by
  have h := actual_frame_vector_expansion q u
  have hu' : ⟪(q:E4),u⟫_ℝ = 0 := (real_inner_comm u (q:E4)).trans hu
  rw [Fin.sum_univ_succ,frame_first,hu',zero_smul,zero_add] at h
  simpa only [frame3,the_same_native_X_is_its_actual_positive_frame] using h

private theorem ambientCartan_tangential_equals_native_pairs (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (q : S3) (u w : E4)
    (hu : ⟪u,(q:E4)⟫_ℝ = 0) (hw : ⟪w,(q:E4)⟫_ℝ = 0) :
    ambientCartanBilin (sameAmbientExtension B) (q:E4) u w =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (⟪X i (q:E4),u⟫_ℝ * ⟪X j (q:E4),w⟫_ℝ) • nativeCurvature B q i j := by
  conv_lhs => rw [← actualNativeTangent_expansion q u hu,← actualNativeTangent_expansion q w hw]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [sameAmbientExtension_actual_native_Cartan B hB, mul_comm]

private theorem ambientActualCap_smooth (p : S3) :
    ContDiff ℝ ∞ (fun x : E₃ => (actualCapChart p x : E4)) := by
  have hR : ContDiff ℝ ∞ (rotatedEuclideanMap p) :=
    (rotatedAmbientMap_contDiff p).comp SphereChart.euclideanCoordinates.symm.contDiff
  change ContDiff ℝ ∞ (rotatedEuclideanMap p ∘ fun x : E₃ => (5:ℝ) • x)
  exact hR.comp (contDiff_id.const_smul (5:ℝ))

private theorem actualCapDerivative_tangent (p : S3) (x u : E₃) :
    ⟪actualCapDerivative p x u,(actualCapChart p x : E4)⟫_ℝ = 0 := by
  let F : E₃ → E4 := fun z => actualCapChart p z
  have hF : ContDiff ℝ ∞ F := ambientActualCap_smooth p
  have hConst : (fun z : E₃ => ⟪F z,F z⟫_ℝ) = fun _ : E₃ => (1:ℝ) := by
    funext z
    have hn : ‖F z‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right,F] using (actualCapChart p z).property
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hD := fderiv_inner_apply ℝ (hF.differentiable (by simp) x) (hF.differentiable (by simp) x) u
  rw [hConst] at hD
  change (fderiv ℝ (Function.const E₃ (1:ℝ)) x) u = _ at hD
  have hzero : (fderiv ℝ (Function.const E₃ (1:ℝ)) x) u = 0 := by simp
  rw [hzero] at hD
  change ⟪fderiv ℝ F x u,F x⟫_ℝ = 0
  linarith only [hD, real_inner_comm (F x) (fderiv ℝ F x u)]

private theorem actualCapConnection_as_same_ambient_pullback (p : S3)
    (B : IntrinsicOneFormCoefficients) (i : Fin 3) (x : E₃) :
    actualCapConnection p B i x =
      physicalForm (sameAmbientExtension B) (actualCapChart p x : E4)
        (actualCapDerivative p x (capBasis i)) :=
  (physicalForm_of_sameAmbientExtension B (actualCapChart p x) _).symm

private theorem actualCapConnection_smooth (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (i : Fin 3) :
    ContDiff ℝ ∞ (actualCapConnection p B i) := by
  let F : E₃ → E4 := fun z => actualCapChart p z
  have hF : ContDiff ℝ ∞ F := ambientActualCap_smooth p
  let L := physicalForm (sameAmbientExtension B)
  have hDf : ContDiff ℝ ∞ (fun x : E₃ => actualCapDerivative p x (capBasis i)) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hm : MapsTo F univ puncturedAmbient := by
    intro x _
    simpa only [F,puncturedAmbient,mem_compl_iff,mem_singleton_iff] using
      actualSpherePoint_ne_zero (actualCapChart p x)
  have hL : ContDiff ℝ ∞ (L ∘ F) := contDiffOn_univ.mp
    ((physicalForm_smooth (sameAmbientExtension B) puncturedAmbient
      (sameAmbientExtension_smooth B hB)).comp hF.contDiffOn hm)
  have hs : actualCapConnection p B i = fun x => (L ∘ F) x (actualCapDerivative p x (capBasis i)) :=
    funext (actualCapConnection_as_same_ambient_pullback p B i)
  rw [hs]
  exact hL.clm_apply hDf

private theorem capConnection_actual_second_derivative_cancel (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (x : E₃) (i j : Fin 3) :
    fderiv ℝ (actualCapConnection p B j) x (capBasis i) -
      fderiv ℝ (actualCapConnection p B i) x (capBasis j) +
      bracket (actualCapConnection p B i x) (actualCapConnection p B j x) =
    actualCapCurvature p B i j x := by
  let F : E₃ → E4 := fun z => actualCapChart p z
  have hF : ContDiff ℝ ∞ F := ambientActualCap_smooth p
  let A := sameAmbientExtension B
  let L := physicalForm A
  have hx : F x ∈ puncturedAmbient := by
    simpa only [F,puncturedAmbient,mem_compl_iff,mem_singleton_iff] using
      actualSpherePoint_ne_zero (actualCapChart p x)
  have hL : DifferentiableAt ℝ L (F x) :=
    ((physicalForm_smooth A puncturedAmbient
      (sameAmbientExtension_smooth B hB)).differentiableOn (by simp) _ hx).differentiableAt
        (puncturedAmbient_open.mem_nhds hx)
  have hF' : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiable (by simp) x).hasFDerivAt
  have hL' : HasFDerivAt L (fderiv ℝ L (F x)) (F x) := hL.hasFDerivAt
  have hOuter : HasFDerivAt (L ∘ F) ((fderiv ℝ L (F x)).comp (fderiv ℝ F x)) x :=
    HasFDerivAt.comp (f := F) (g := L) x hL' hF'
  have readJet (k l : Fin 3) :
    fderiv ℝ (actualCapConnection p B l) x (capBasis k) =
      (fderiv ℝ L (F x) (fderiv ℝ F x (capBasis k))) (fderiv ℝ F x (capBasis l)) +
        L (F x) ((fderiv ℝ (fderiv ℝ F) x (capBasis k)) (capBasis l)) := by
    have hd := (hF.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
    rw [show actualCapConnection p B l = fun y => (L ∘ F) y (fderiv ℝ F y (capBasis l)) by
      funext y
      exact actualCapConnection_as_same_ambient_pullback p B l y]
    rw [fderiv_clm_apply hOuter.differentiableAt (hd.clm_apply (differentiableAt_const _)),
      hOuter.fderiv,fderiv_clm_apply hd (differentiableAt_const _)]
    have hzConst : fderiv ℝ (fun _ : E₃ => capBasis l) x = 0 := by
      change fderiv ℝ (Function.const E₃ (capBasis l)) x = 0
      simp
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
      hzConst, _root_.zero_apply, map_zero, zero_add, Function.comp_apply]
    abel
  have hSmoothAt : ContDiffAt ℝ ∞ F x := hF.contDiffAt
  have hSymm := (hSmoothAt.isSymmSndFDerivAt (by simp)).eq (capBasis i) (capBasis j)
  rw [readJet i j,readJet j i,hSymm,
    actualCapConnection_as_same_ambient_pullback,actualCapConnection_as_same_ambient_pullback]
  rw [add_sub_add_right_eq_sub]
  change ambientCartanBilin A (F x) (actualCapDerivative p x (capBasis i))
    (actualCapDerivative p x (capBasis j)) = _
  exact ambientCartan_tangential_equals_native_pairs B hB (actualCapChart p x) _ _
    (actualCapDerivative_tangent p x (capBasis i)) (actualCapDerivative_tangent p x (capBasis j))

private theorem actualSlabSpatialProjection_apply (z : E4) (i : Fin 3) :
    actualSlabSpatialProjection z i = z i.succ := rfl

private theorem spatialProjection_zero_axis :
    actualSlabSpatialProjection (S4StereographicMetric.basis 0) = 0 := by
  ext i
  rw [actualSlabSpatialProjection_apply]
  simp [S4StereographicMetric.basis]

private theorem spatialProjection_space_axis (i : Fin 3) :
    actualSlabSpatialProjection (S4StereographicMetric.basis i.succ) = capBasis i := by
  ext j
  rw [actualSlabSpatialProjection_apply]
  simp [S4StereographicMetric.basis,capBasis,EuclideanSpace.basisFun_apply]

private theorem actualSlabConnection_on_space_derivative (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (z u : E4) (i : Fin 3) :
    fderiv ℝ (actualSlabConnection p B i.succ) z u =
      fderiv ℝ (actualCapConnection p B i) (actualSlabSpatialProjection z)
        (actualSlabSpatialProjection u) := by
  have hd := ((actualCapConnection_smooth p B hB i).differentiable (by simp)
    (actualSlabSpatialProjection z)).hasFDerivAt
  have d := (hd.comp z actualSlabSpatialProjection.hasFDerivAt).fderiv
  change fderiv ℝ (actualCapConnection p B i ∘ actualSlabSpatialProjection) z u = _
  rw [d,ContinuousLinearMap.comp_apply]

private theorem actualSlabConnection_smooth_global (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (i : Fin 4) :
    ContDiff ℝ ∞ (actualSlabConnection p B i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact contDiff_const
  · exact (actualCapConnection_smooth p B hB i).comp actualSlabSpatialProjection.contDiff

private theorem actualSlabCurvature_zero_mixed (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (z : E4) (j : Fin 4) :
   originalCurvature (actualSlabConnection p B) 0 j z = 0 ∧
     originalCurvature (actualSlabConnection p B) j 0 z = 0 := by
  let A := actualSlabConnection p B
  have hZero : A 0 = Function.const E4 0 := rfl
  have hZA : A 0 z = 0 := rfl
  have hD (v : E4) : fderiv ℝ (A 0) z v = 0 := by rw [hZero]; simp
  have hL (v : V) : bracket 0 v = 0 := by
    have hObj := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
    have hZ : matrixRead (0:V) = 0 := by
      have hz := hObj.2.1 (0:V) 0
      simpa only [sub_self] using hz
    apply hObj.1
    rw [hObj.2.2.2.1,hZ,zero_mul,mul_zero,sub_zero]
  have hR (v : V) : bracket v 0 = 0 := (bracket v).map_zero
  have hT (j : Fin 4) : fderiv ℝ (A j) z (S4StereographicMetric.basis 0) = 0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hD _
    · exact (actualSlabConnection_on_space_derivative p B hB z _ i).trans
        (by rw [spatialProjection_zero_axis,map_zero])
  change (fderiv ℝ (A j) z (S4StereographicMetric.basis 0) -
      fderiv ℝ (A 0) z (S4StereographicMetric.basis j) + bracket (A 0 z) (A j z) = 0) ∧
    (fderiv ℝ (A 0) z (S4StereographicMetric.basis j) -
      fderiv ℝ (A j) z (S4StereographicMetric.basis 0) + bracket (A j z) (A 0 z) = 0)
  constructor
  · rw [hT,hD,hZA,hL,sub_zero,add_zero]
  · rw [hT,hD,hZA,hR,sub_zero,add_zero]

private theorem actualSlabCurvature_literal_angular (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (z : E4) (i j : Fin 3) :
    originalCurvature (actualSlabConnection p B) i.succ j.succ z =
      actualCapCurvature p B i j (actualSlabSpatialProjection z) := by
  unfold originalCurvature
  rw [actualSlabConnection_on_space_derivative p B hB z _ j,
    actualSlabConnection_on_space_derivative p B hB z _ i,
    spatialProjection_space_axis,spatialProjection_space_axis]
  exact capConnection_actual_second_derivative_cancel p B hB (actualSlabSpatialProjection z) i j

private theorem actual_parseval_for_linear_values_of_two_frames
    {ι κ T W : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : OrthonormalBasis ι ℝ T) (f : OrthonormalBasis κ ℝ T) (L : T →ₗ[ℝ] W) :
    (∑ i, ‖L (e i)‖ ^ 2) = ∑ j, ‖L (f j)‖ ^ 2 := by
  classical
  have hE (v : T) : L v = ∑ i, ⟪e i,v⟫_ℝ • L (e i) := by
    conv_lhs => rw [← e.sum_repr' v]
    simp only [map_sum,map_smul]
  have hF (v : T) : L v = ∑ j, ⟪f j,v⟫_ℝ • L (f j) := by
    conv_lhs => rw [← f.sum_repr' v]
    simp only [map_sum,map_smul]
  calc
    _ = ∑ i, ∑ j, ⟪f j,e i⟫_ℝ * ⟪L (f j),L (e i)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← real_inner_self_eq_norm_sq]
      calc
        ⟪L (e i), L (e i)⟫_ℝ = ⟪(∑ j, ⟪f j,e i⟫_ℝ • L (f j)), L (e i)⟫_ℝ :=
          congrArg (fun w : W => ⟪w,L (e i)⟫_ℝ) (hF (e i))
        _ = _ := by simp only [sum_inner,real_inner_smul_left]
    _ = ∑ j, ∑ i, ⟪f j,e i⟫_ℝ * ⟪L (f j),L (e i)⟫_ℝ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← real_inner_self_eq_norm_sq]
      calc
        _ = ⟪L (f j),(∑ i, ⟪e i,f j⟫_ℝ • L (e i))⟫_ℝ := by
          rw [inner_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_smul_right,real_inner_comm (f j) (e i)]
        _ = _ := congrArg (fun w : W => ⟪L (f j),w⟫_ℝ) (hE (f j)).symm

private def fixed_right_linear_value (K : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V) (v : E4) : E4 →ₗ[ℝ] V where
  toFun u := K u v
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

private theorem actual_parseval_for_bilinear_values_of_two_physical_frames
    (e f : OrthonormalBasis (Fin 4) ℝ E4) (K : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V) :
    (∑ i, ∑ j, ‖K (e i) (e j)‖ ^ 2) = ∑ i, ∑ j, ‖K (f i) (f j)‖ ^ 2 := by
  calc
    _ = ∑ j, ∑ i, ‖K (e i) (e j)‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ‖K (f i) (e j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ =>
        actual_parseval_for_linear_values_of_two_frames e f (fixed_right_linear_value K (e j))
    _ = ∑ i, ∑ j, ‖K (f i) (e j)‖ ^ 2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ =>
      actual_parseval_for_linear_values_of_two_frames e f (K (f i))

private def fixed_tangent_projection (q : S3) : E4 →ₗ[ℝ] E4 where
  toFun v := v - ⟪(q:E4),v⟫_ℝ • (q:E4)
  map_add' u v := by rw [inner_add_right,add_smul]; abel
  map_smul' c v := by
    rw [real_inner_smul_right,smul_sub,smul_smul]
    rfl

private theorem fixed_tangent_projection_read (q : S3) (u : E4)
    (hu : ⟪u,(q:E4)⟫_ℝ = 0) : fixed_tangent_projection q u = u := by
  unfold fixed_tangent_projection
  dsimp
  rw [(real_inner_comm u (q:E4)).trans hu,zero_smul,sub_zero]

private theorem fixed_tangent_projection_radial_zero (q : S3) : fixed_tangent_projection q q = 0 := by
  have hn : ‖(q:E4)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using q.property
  show (q:E4) - ⟪(q:E4),(q:E4)⟫_ℝ • (q:E4) = 0
  rw [real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self]

private def only_tangential_bilinear_value (q : S3) (K : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V) :
    E4 →ₗ[ℝ] E4 →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun u v => K (fixed_tangent_projection q u) (fixed_tangent_projection q v))
    (by intro a b v; simp only [map_add]; rfl)
    (by intro c a v; simp only [map_smul]; rfl)
    (by intro u a b; simp only [map_add])
    (by intro u c a; simp only [map_smul])

private def capNormalizedFrame (p : S3) (x : E₃) : Fin 4 → E4 :=
  Fin.cases (actualCapChart p x : E4)
    (fun i => (nativeCapFactor x)⁻¹ • actualCapDerivative p x (capBasis i))

private theorem capNormalizedFrame_tangent (p : S3) (x : E₃) (i : Fin 3) :
    ⟪capNormalizedFrame p x i.succ,(actualCapChart p x : E4)⟫_ℝ = 0 := by
  change ⟪(nativeCapFactor x)⁻¹ • actualCapDerivative p x (capBasis i),(actualCapChart p x : E4)⟫_ℝ = 0
  rw [real_inner_smul_left,actualCapDerivative_tangent,mul_zero]

private theorem capNormalizedFrame_orthonormal (p : S3) (x : E₃) :
    Orthonormal ℝ (capNormalizedFrame p x) := by
  have hn : ‖(actualCapChart p x : E4)‖ = 1 :=
    by simpa only [Metric.mem_sphere,dist_zero_right] using (actualCapChart p x).property
  have hb (i j : Fin 3) : ⟪capBasis i,capBasis j⟫_ℝ = if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j
  apply orthonormal_iff_ite.2
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [capNormalizedFrame,hn]
    · rw [real_inner_comm]
      simpa only [capNormalizedFrame,Fin.cases_zero,Ne.symm (Fin.succ_ne_zero j),ite_false]
        using capNormalizedFrame_tangent p x j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [capNormalizedFrame,Fin.cases_zero,Fin.succ_ne_zero,ite_false]
        using capNormalizedFrame_tangent p x i
    · simp only [capNormalizedFrame,Fin.cases_succ,Fin.succ_inj,real_inner_smul_left,
        real_inner_smul_right,actualCapDerivative_has_its_scaled_original_Gram,hb]
      split
      · field_simp [(nativeCapFactor_pos x).ne']
      · ring

private def capNormalizedOrthonormalBasis (p : S3) (x : E₃) : OrthonormalBasis (Fin 4) ℝ E4 :=
  let o := capNormalizedFrame_orthonormal p x
  let b := basisOfLinearIndependentOfCardEqFinrank o.linearIndependent (by simp [E4])
  b.toOrthonormalBasis (by
    have h : ⇑b = capNormalizedFrame p x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    rw [h]
    exact o)

private theorem capNormalizedOrthonormalBasis_read (p : S3) (x : E₃) :
    ⇑(capNormalizedOrthonormalBasis p x) = capNormalizedFrame p x := by
  unfold capNormalizedOrthonormalBasis
  rw [Module.Basis.coe_toOrthonormalBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

private theorem capFrame_casts_to_true_curvature_scale (p : S3) (B : IntrinsicOneFormCoefficients)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (x : E₃) :
    actualCapFrameSquare p B x =
      nativeCapFactor x ^ 4 * nativeNonlinearCurvatureDensity B (actualCapChart p x) := by
  let q := actualCapChart p x
  let a := capNormalizedOrthonormalBasis p x
  let f := actual_frame_OB q
  let K := ambientCartanBilin (sameAmbientExtension B) (q:E4)
  let T := only_tangential_bilinear_value q K
  have ha0 : a 0 = (q:E4) := by simp [a,q,capNormalizedOrthonormalBasis_read,capNormalizedFrame]
  have hf0 : f 0 = (q:E4) := by simp [f,actual_frame_OB_eq,frame_first]
  have haT (i : Fin 3) : ⟪a i.succ,(q:E4)⟫_ℝ = 0 := by
    simpa only [a,q,capNormalizedOrthonormalBasis_read] using capNormalizedFrame_tangent p x i
  have hfX (i : Fin 3) : f i.succ = X i (q:E4) := by
    rw [the_same_native_X_is_its_actual_positive_frame]
    simp [f,frame3,actual_frame_OB_eq]
  have hfT (i : Fin 3) : ⟪f i.succ,(q:E4)⟫_ℝ = 0 := by
    simpa only [f,actual_frame_OB_eq,frame_first,Fin.succ_ne_zero,ite_false] using frame_inner q i.succ 0
  have h0L (v : E4) : T (q:E4) v = 0 := by
    change K (fixed_tangent_projection q q) (fixed_tangent_projection q v) = _
    rw [fixed_tangent_projection_radial_zero,map_zero,LinearMap.zero_apply]
  have h0R (v : E4) : T v (q:E4) = 0 := by
    change K (fixed_tangent_projection q v) (fixed_tangent_projection q q) = _
    rw [fixed_tangent_projection_radial_zero,map_zero]
  have hNative (i j : Fin 3) : T (f i.succ) (f j.succ) = nativeCurvature B q i j := by
    change K (fixed_tangent_projection q (f i.succ)) (fixed_tangent_projection q (f j.succ)) = _
    rw [fixed_tangent_projection_read q _ (hfT i),fixed_tangent_projection_read q _ (hfT j),
      hfX i,hfX j]
    exact sameAmbientExtension_actual_native_Cartan B hB q i j
  have hDA (i : Fin 3) :
      actualCapDerivative p x (capBasis i) = nativeCapFactor x • a i.succ := by
    simp only [a,capNormalizedOrthonormalBasis_read,capNormalizedFrame,Fin.cases_succ,
      smul_smul,mul_inv_cancel₀ (nativeCapFactor_pos x).ne',one_smul]
  have hCap (i j : Fin 3) :
      ‖actualCapCurvature p B i j x‖ ^ 2 =
        nativeCapFactor x ^ 4 * ‖T (a i.succ) (a j.succ)‖ ^ 2 := by
    rw [show actualCapCurvature p B i j x = K
      (actualCapDerivative p x (capBasis i)) (actualCapDerivative p x (capBasis j))
      from (ambientCartan_tangential_equals_native_pairs B hB q _ _
        (actualCapDerivative_tangent p x (capBasis i)) (actualCapDerivative_tangent p x (capBasis j))).symm]
    have hSigned : T (a i.succ) (a j.succ) = K (a i.succ) (a j.succ) := by
      change K (fixed_tangent_projection q (a i.succ)) (fixed_tangent_projection q (a j.succ)) = _
      rw [fixed_tangent_projection_read q _ (haT i),fixed_tangent_projection_read q _ (haT j)]
    rw [hSigned,hDA i,hDA j]
    simp only [map_smul,LinearMap.smul_apply,smul_smul,norm_smul]
    rw [Real.norm_of_nonneg (mul_nonneg (nativeCapFactor_pos x).le (nativeCapFactor_pos x).le)]
    ring
  have eqS := actual_parseval_for_bilinear_values_of_two_physical_frames a f T
  have eqSpace :
      (∑ i : Fin 3, ∑ j : Fin 3, ‖T (a i.succ) (a j.succ)‖ ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3, ‖nativeCurvature B q i j‖ ^ 2 := by
    have drop (b : Fin 4 → E4) (hb : b 0 = (q:E4)) :
        (∑ i : Fin 4, ∑ j : Fin 4, ‖T (b i) (b j)‖ ^ 2) =
          ∑ i : Fin 3, ∑ j : Fin 3, ‖T (b i.succ) (b j.succ)‖ ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [hb,h0L,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [hb,h0R,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rw [drop a ha0,drop f hf0] at eqS
    simpa only [hNative] using eqS
  unfold actualCapFrameSquare nativeNonlinearCurvatureDensity
  simp_rw [hCap]
  have hfactor : (∑ i : Fin 3, ∑ j : Fin 3, nativeCapFactor x ^ 4 * ‖T (a i.succ) (a j.succ)‖ ^ 2) =
      nativeCapFactor x ^ 4 * (∑ i : Fin 3, ∑ j : Fin 3, ‖T (a i.succ) (a j.succ)‖ ^ 2) := by
    simp only [Finset.mul_sum]
  rw [hfactor,eqSpace]
  ring

open KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (curvatureSize weightedBallVolume)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (coordinateTwoSquare metricTwoSquare)
open private identity_pair_inner_sum
  from KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
open private native_curvatureDensity_continuous
  from KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

/-- Same literal radius-first coordinate split, used here as an artificial
Cartesian product, not to replace the actual input sphere by another radius. -/
def actualSlabCoordinates : E4 ≃ᵐ ℝ × E₃ :=
  ambientCoordinates.toHomeomorph.toMeasurableEquiv.trans
    (radialSplit.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      SphereChart.euclideanCoordinates.toHomeomorph.toMeasurableEquiv))

private theorem actualSlabCoordinates_apply (z : E4) :
    actualSlabCoordinates z = (z 0,actualSlabSpatialProjection z) := rfl

private theorem actualSlabCoordinates_measurePreserving :
    MeasurePreserving actualSlabCoordinates (volume : Measure E4)
      ((volume : Measure ℝ).prod (volume : Measure E₃)) := by
  unfold actualSlabCoordinates
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    sourceEuclideanCoordinates_measurePreserving).comp
      (radialSplit_measurePreserving.comp ambientCoordinates_measurePreserving)

private theorem inUnitBall_tau_is_in_length_two_interval {z : E4}
    (hz : z ∈ Metric.ball (0:E4) 1) :
    z ∈ actualSlabCoordinates ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set E₃)) := by
  have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hAxis : |z 0| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 4)
  have hc : |z 0| < 1 := hAxis.trans_lt hz'
  change (actualSlabCoordinates z).1 ∈ Ioo (-1:ℝ) 1 ∧
    (actualSlabCoordinates z).2 ∈ (univ : Set E₃)
  simpa only [actualSlabCoordinates_apply,mem_Ioo,Prod.fst,Prod.snd,mem_univ,and_true] using abs_lt.mp hc

private theorem actualFlatSlab_curvature_square_read (p : S3)
    (B : IntrinsicOneFormCoefficients) (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i))
    (z : E4) :
    (curvatureSize (fun _ => 1) (actualSlabConnection p B) z) ^ 2 =
      nativeCapFactor (actualSlabSpatialProjection z) ^ 4 *
        nativeNonlinearCurvatureDensity B (actualCapChart p (actualSlabSpatialProjection z)) := by
  let C := fun i j => originalCurvature (actualSlabConnection p B) i j z
  have hIdentity : metricTwoSquare 1 C = coordinateTwoSquare C := by
    unfold metricTwoSquare coordinateTwoSquare
    simp_rw [identity_pair_inner_sum]
  have h3 : coordinateTwoSquare C = actualCapFrameSquare p B (actualSlabSpatialProjection z) := by
    unfold coordinateTwoSquare actualCapFrameSquare
    have hL (i : Fin 4) : C 0 i = 0 := (actualSlabCurvature_zero_mixed p B hB z i).1
    have hR (i : Fin 4) : C i 0 = 0 := (actualSlabCurvature_zero_mixed p B hB z i).2
    have hA (i j : Fin 3) : C i.succ j.succ = actualCapCurvature p B i j (actualSlabSpatialProjection z) :=
      actualSlabCurvature_literal_angular p B hB z i j
    rw [Fin.sum_univ_succ]
    simp only [hL,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [hR,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,hA]
  change (Real.sqrt (metricTwoSquare ((1:Matrix (Fin 4) (Fin 4) ℝ)⁻¹) C)) ^ 2 = _
  rw [show ((1:Matrix (Fin 4) (Fin 4) ℝ)⁻¹) = 1 by simp,hIdentity,
    Real.sq_sqrt (by unfold coordinateTwoSquare; positivity),h3]
  exact capFrame_casts_to_true_curvature_scale p B hB _

private theorem actualSlab_energy_same_native_sphere_with_factor_ten (p : S3)
    (B : IntrinsicOneFormCoefficients) (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) :
    originalBallCurvatureEnergy (fun _ => 1) (fun _ => 1) (actualSlabConnection p B) 1 ≤
      (10:ℝ≥0∞) * actualRoundCurvatureMass B := by
  let f : S3 → ℝ≥0∞ := fun q => ENNReal.ofReal (nativeNonlinearCurvatureDensity B q)
  let F : E₃ → ℝ≥0∞ := fun x => ENNReal.ofReal (nativeCapFactor x ^ 4) * f (actualCapChart p x)
  let J := Ioo (-1:ℝ) 1
  have hf : Measurable f := (native_curvatureDensity_continuous B hB).measurable.ennreal_ofReal
  have hφ : Measurable (actualCapChart p) := (actualCapChart_smooth p).continuous.measurable
  have hFactor : Continuous nativeCapFactor := continuous_const.div
    (continuous_const.mul (continuous_norm.pow 2) |>.add continuous_const) (by
      intro x
      positivity)
  have hF : Measurable F := (hFactor.pow 4).measurable.ennreal_ofReal.mul (hf.comp hφ)
  have hPoint (z : E4) :
      ENNReal.ofReal ((curvatureSize (fun _ => 1) (actualSlabConnection p B) z) ^ 2) =
        F (actualSlabSpatialProjection z) := by
    rw [actualFlatSlab_curvature_square_read p B hB z,ENNReal.ofReal_mul (by positivity)]
  have hBound (x : E₃) :
      F x ≤ (5:ℝ≥0∞) * (ENNReal.ofReal (nativeCapFactor x ^ 3) * f (actualCapChart p x)) := by
    have hFactor₀ := (nativeCapFactor_pos x).le
    have hFactor₄ : nativeCapFactor x ^ 4 = nativeCapFactor x * nativeCapFactor x ^ 3 := by ring
    dsimp only [F]
    rw [hFactor₄,ENNReal.ofReal_mul hFactor₀,mul_assoc]
    gcongr
    simpa using ENNReal.ofReal_le_ofReal (nativeCapFactor_le_five x)
  have hVol : (volume : Measure ℝ) J = (2:ℝ≥0∞) := by norm_num [J,Real.volume_Ioo]
  have hS : MeasurableSet (J ×ˢ (univ : Set E₃)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hChange := actualSlabCoordinates_measurePreserving.setLIntegral_comp_preimage
    (s := J ×ˢ (univ : Set E₃)) hS (hF.comp measurable_snd)
  simp only [Function.comp_def,actualSlabCoordinates_apply] at hChange
  have hProd :
      (∫⁻ z in J ×ˢ (univ : Set E₃), F z.2 ∂((volume : Measure ℝ).prod (volume : Measure E₃))) =
        (2:ℝ≥0∞) * ∫⁻ x : E₃, F x := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    have v := lintegral_prod_mul (f := fun _ : ℝ => (1:ℝ≥0∞)) (g := F)
      (μ := (volume : Measure ℝ).restrict J) (ν := (volume : Measure E₃))
      measurable_const.aemeasurable hF.aemeasurable
    simp only [one_mul,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,hVol] at v
    exact v
  unfold originalBallCurvatureEnergy weightedBallVolume
  have hOneDensity : (fun _ : E4 => (1:ℝ≥0∞)) = 1 := rfl
  simp only [ENNReal.ofReal_one,hOneDensity,withDensity_one,hPoint]
  calc
    _ ≤ ∫⁻ z in actualSlabCoordinates ⁻¹' (J ×ˢ (univ : Set E₃)), F (actualSlabSpatialProjection z) :=
      lintegral_mono_set (fun _ hz => inUnitBall_tau_is_in_length_two_interval hz)
    _ = (2:ℝ≥0∞) * ∫⁻ x : E₃, F x := hChange.trans hProd
    _ ≤ (2:ℝ≥0∞) * ∫⁻ x : E₃,
      (5:ℝ≥0∞) * (ENNReal.ofReal (nativeCapFactor x ^ 3) * f (actualCapChart p x)) := by
        gcongr
        exact hBound _
    _ = (10:ℝ≥0∞) * actualRoundCurvatureMass B := by
      rw [lintegral_const_mul' (5:ℝ≥0∞)
        (fun x : E₃ => ENNReal.ofReal (nativeCapFactor x ^ 3) * f (actualCapChart p x)) (by norm_num),
        ← mul_assoc, ← actualCap_reads_the_same_native_measure_with_its_cubed_factor p f hf]
      norm_num [f,actualRoundCurvatureMass]

/-- Original physical chart pullback, native surface measure and artificial
Cartesian extension energy, all for the very same given one-form. -/
theorem the_same_native_round_form_has_its_actual_scaled_cap_slab_geometry :
    ExactB2811ActualScaledCapSlabGeometry := by
  refine ⟨actualNativeCaps_cover_the_same_sphere,?_ ,
    actualCap_reads_the_same_native_measure_with_its_cubed_factor,?_⟩
  · intro p x
    exact ⟨nativeCapFactor_pos x,nativeCapFactor_le_five x,
      actualCap_has_its_positive_ordered_outward_determinant p x⟩
  · intro p B hB
    exact ⟨actualSlabConnection_smooth_global p B hB,actualSlabCurvature_zero_mixed p B hB,
      actualSlabCurvature_literal_angular p B hB,capFrame_casts_to_true_curvature_scale p B hB,
      actualSlab_energy_same_native_sphere_with_factor_ten p B hB⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
