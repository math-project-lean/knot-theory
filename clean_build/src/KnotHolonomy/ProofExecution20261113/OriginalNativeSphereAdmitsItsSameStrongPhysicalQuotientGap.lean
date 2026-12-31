import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereHasItsSameJointChernAndAxisCharge
import KnotHolonomy.ProofExecution20261113.OriginalRoundASDCurvatureHasItsPhysicalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalCyclicQuotientHasItsPhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalSameKernelExcludesSubthresholdQuotientCurvatureEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function MeasureTheory CategoryTheory DifferentialGeometry.Topology Module KnotHolonomy.Topology.CircleFundamentalGroup
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle MeasureTheory Interval ENNReal unitInterval

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap
universe u v

theorem the_same_continuous_original_energy_is_integrable_on_the_round_sphere :
    (
  let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;

      ∀ energyUp : S → ℝ, Continuous energyUp → Integrable energyUp μ
) := by
  intro S μ energyUp hContinuous
  let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S := S4RoundVolume.borelSpace
  let : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  exact hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace energyUp)

theorem the_same_nonnegative_round_energy_vanishes_pointwise_exactly_at_zero_total :
    (
  let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;

      ∀ energyUp : S → ℝ, Continuous energyUp → (∀ p, 0 ≤ energyUp p) →
        ((∫ p, energyUp p ∂μ) = 0 ↔ ∀ p, energyUp p = 0)
) := by
  intro S μ energyUp hContinuous hNonnegative
  let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S := S4RoundVolume.borelSpace
  let : Measure.IsOpenPosMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.2
  have hIntegrable :=
    the_same_continuous_original_energy_is_integrable_on_the_round_sphere energyUp hContinuous
  constructor
  · intro hZero p
    by_contra hNonzero
    have hPositive := integral_pos_of_integrable_nonneg_nonzero
      hContinuous hIntegrable hNonnegative hNonzero
    exact (ne_of_gt hPositive) hZero
  · intro hZero
    exact integral_eq_zero_of_ae (Eventually.of_forall hZero)

theorem the_same_actual_native_energy_integral_reads_its_identical_oriented_wedge_mass :
    (
  let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;

      ∀ (up : S → ℂ) (energyUp : S → ℝ), Continuous energyUp →
        (∀ p, up p = ((2 * energyUp p : ℝ) : ℂ)) →
        (∫ p, energyUp p ∂μ) =
          (4 * Real.pi ^ 2) * ((∫ p, up p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re
) := by
  intro S μ up energyUp hContinuous hDensity
  let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S := S4RoundVolume.borelSpace
  have hUpContinuous : Continuous up := by
    have hEq : up = fun p => ((2 * energyUp p : ℝ) : ℂ) := funext hDensity
    rw [hEq]
    exact Complex.continuous_ofReal.comp (continuous_const.mul hContinuous)
  let : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hUpIntegrable : Integrable up S4RoundVolume.roundVolume :=
    hUpContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace up)
  have hReal (p) : energyUp p = (up p).re / 2 := by
    rw [hDensity p, Complex.ofReal_re]
    ring
  have hMass :=
    OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_b924_density_reads_the_actual_exterior_energy_in_the_original_normalization
      up energyUp hUpIntegrable hReal 1 Nat.one_pos
  simpa only [Nat.cast_one, div_one, one_div, inv_mul_eq_div] using hMass

theorem the_actual_false_stereographic_axis_has_one_measurable_literal_read :
    (
  let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let emb := fun x : E2 => (!₂[x 0, x 1, 0, 0] : E4);
let weight := (volume : Measure E2).withDensity
  (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x)) ^ 2));

      ∃ ax : E2 → Axis, Measurable ax ∧
        (∀ x, (ax x : S) = S4StereographicMetric.sphereMap false (emb x)) ∧
        ∀ heatAxis : E2 → Axis,
          (∀ x, (heatAxis x : S) = S4StereographicMetric.sphereMap false (emb x)) →
          heatAxis = ax ∧ Measure.map heatAxis weight = Measure.map ax weight
) := by
  intro S E4 E2 Axis
  let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S := S4RoundVolume.borelSpace
  intro emb weight
  have hEmb : Continuous emb := by
    unfold emb
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    · exact continuous_const
    · exact continuous_const
  let sigma := fun x : E2 => S4StereographicMetric.sphereMap false (emb x)
  have hSigma : Continuous sigma :=
    (S4StereographicMetric.sphereMap_smooth false 0).continuous.comp hEmb
  have hAxis (x : E2) : sigma x ∈ RoundS4CyclicGeometry.axis := by
    change (2 * (emb x) 2 / S4StereographicMetric.denominator (emb x) = 0) ∧
      (2 * (emb x) 3 / S4StereographicMetric.denominator (emb x) = 0)
    have hTwo : (emb x) 2 = 0 := rfl
    have hThree : (emb x) 3 = 0 := rfl
    simp [hTwo, hThree]
  let ax : E2 → Axis := fun x => ⟨sigma x, hAxis x⟩
  have hRead (x : E2) : (ax x : S) = sigma x := rfl
  refine ⟨ax, hSigma.measurable.subtype_mk, hRead, ?_⟩
  intro heatAxis hHeatChart
  exact OriginalNativeSphereHasItsSameJointChernAndAxisCharge.the_same_literal_false_stereographic_axis_gives_the_same_pushed_area
    heatAxis ax hHeatChart hRead

theorem the_same_pushforward_axis_area_transfers_the_actual_complex_line_integral :
    (
  let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let emb := fun x : E2 => (!₂[x 0, x 1, 0, 0] : E4);
let weight := (volume : Measure E2).withDensity
  (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x)) ^ 2));

      ∀ (heatAxis chargeAxis : E2 → Axis) (line : Axis → ℂ),
        (∀ x, (heatAxis x : S) = S4StereographicMetric.sphereMap false (emb x)) →
        (∀ x, (chargeAxis x : S) = S4StereographicMetric.sphereMap false (emb x)) →
        (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p, line p ∂(Measure.map heatAxis weight)) =
          (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p, line p ∂(Measure.map chargeAxis weight))
) := by
  intro S E4 E2 Axis emb weight heatAxis chargeAxis line hHeatChart hChargeChart
  have hArea :=
    (OriginalNativeSphereHasItsSameJointChernAndAxisCharge.the_same_literal_false_stereographic_axis_gives_the_same_pushed_area
      heatAxis chargeAxis hHeatChart hChargeChart).2
  rw [hArea]

theorem the_same_continuous_upstairs_energy_supplies_the_complete_original_quotient_measure :
    (
  let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let A := {p : S | z5 p = 0};
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  ∀ q : ContinuousMap S S,
    (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p) = normal ν (z5 p)) →
    ∀ (up down : S → ℂ) (energyUp : S → ℝ),
      Integrable down μ → Continuous energyUp →
      (∀ p, 0 ≤ energyUp p ∧ up p = ((2 * energyUp p : ℝ) : ℂ)) →
      (∀ p ∈ Aᶜ, up p = (ν : ℂ) * down (q p)) →
      (∀ p ∈ A, down p = 0) →
      let quotientVolume := (ν : ℝ≥0∞)⁻¹ • Measure.map q μ;
      let energyDown := fun p : S => ((ν : ℝ) / 2) * (down p).re;
      Surjective q ∧ μ A = 0 ∧ MeasurePreserving q μ μ ∧
      quotientVolume = (ν : ℝ≥0∞)⁻¹ • μ ∧ quotientVolume A = 0 ∧
      Integrable energyDown quotientVolume ∧
      (∀ p, 0 ≤ energyDown p) ∧
      (∀ p ∈ Aᶜ, energyDown (q p) = energyUp p) ∧
      (∫ p, energyDown p ∂quotientVolume) = (∫ p, energyUp p ∂μ) / (ν : ℝ) ∧
      ((∫ p, energyDown p ∂quotientVolume) = 0 ↔ (∫ p, energyUp p ∂μ) = 0)
) := by
  intro E5 S μ z5 normal A ν ell hPos hLt q hQuotient
    up down energyUp hDown hContinuous hPoint hRegular hAxis
  exact OriginalCyclicQuotientHasItsPhysicalEnergyMeasure.the_original_quotient_round_volume_integrates_its_same_exterior_energy
    ν ell hPos hLt q hQuotient up down energyUp hDown
    (the_same_continuous_original_energy_is_integrable_on_the_round_sphere energyUp hContinuous)
    hPoint hRegular hAxis

theorem the_same_positive_quotient_energy_with_original_signed_charge_forces_the_strong_gap :
    (
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
        ∀ (a b : ℤ) (sumEnergy : ℝ), 0 ≤ a → 0 ≤ b →
        let w := (ell : ℝ) / (ν : ℝ);
        let floor := min (1 - 2 * w) (2 * w);
        sumEnergy = (4 * Real.pi ^ 2) * ((1 - 2 * w) * (a : ℝ) + 2 * w * (b : ℝ)) →
        (0 < sumEnergy → (4 * Real.pi ^ 2) * floor ≤ sumEnergy) ∧
        (sumEnergy < (4 * Real.pi ^ 2) * floor → a = 0 ∧ b = 0 ∧ sumEnergy = 0)
) := by
  intro ν ell hPos hLt a b sumEnergy ha hb w floor hEnergy
  have hν : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hEll : (0 : ℝ) < ell := by exact_mod_cast (show 0 < ell by omega)
  have hOrder : (2 : ℝ) * ell < ν := by exact_mod_cast hLt
  have hw : 0 < w := div_pos hEll hν
  have hwHalf : w < 1 / 2 := by
    change (ell : ℝ) / (ν : ℝ) < 1 / 2
    exact (div_lt_iff₀ hν).2 (by linarith)
  have hLeft : 0 ≤ 1 - 2 * w := by linarith
  have hRight : 0 ≤ 2 * w := by positivity
  have haReal : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hbReal : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hFloorLe (hNonzero : a ≠ 0 ∨ b ≠ 0) :
      (4 * Real.pi ^ 2) * floor ≤ sumEnergy := by
    rw [hEnergy]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hNonzero with hA | hB
    · have haOne : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      calc
        floor ≤ 1 - 2 * w := min_le_left _ _
        _ ≤ (1 - 2 * w) * (a : ℝ) := le_mul_of_one_le_right hLeft haOne
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hRight hbReal)
    · have hbOne : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      calc
        floor ≤ 2 * w := min_le_right _ _
        _ ≤ 2 * w * (b : ℝ) := le_mul_of_one_le_right hRight hbOne
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hLeft haReal)
  have hZero (hA : a = 0) (hB : b = 0) : sumEnergy = 0 := by
    rw [hEnergy, hA, hB]
    simp
  constructor
  · intro hPositive
    apply hFloorLe
    by_cases haZero : a = 0
    · exact Or.inr (fun hbZero => (ne_of_gt hPositive) (hZero haZero hbZero))
    · exact Or.inl haZero
  · intro hSmall
    have haZero : a = 0 := by
      by_contra hA
      exact (not_le_of_gt hSmall) (hFloorLe (Or.inl hA))
    have hbZero : b = 0 := by
      by_contra hB
      exact (not_le_of_gt hSmall) (hFloorLe (Or.inr hB))
    exact ⟨haZero, hbZero, hZero haZero hbZero⟩

theorem the_same_native_connection_and_heat_kernel_enters_the_complete_original_strong_quotient_gap :
    (
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Sect := (p : S) → E.Fiber p;
let Smooth := fun (s : Sect) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
∀ (hC : ∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → Smooth s →
    ∀ (p : S) (v : Vec p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p),
∀ (hHerm : ∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)),
∀ (hDet : ∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
      E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v]),
∀ (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν),
let θ := 2 * Real.pi / (ν : ℝ);
let R := RoundS4CyclicGeometry.sphereRotate θ;
let _rotate := RoundS4CyclicGeometry.normalRotate θ;
∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
∀ (hLiftDet : ∀ (p : S) (v w : E.Fiber p), E.determinant (R p) ![lift p v, lift p w] =
    E.determinant p ![v, w]),
∀ (hTransport : ∀ sigmaNative : Sect, Smooth sigmaNative → ∃ tauNative : Sect, Smooth tauNative ∧
    (∀ p : S, tauNative (R p) = lift p (sigmaNative p)) ∧
    ∀ (p : S) (v : Vec p),
      A tauNative (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A sigmaNative p v)),
let _Γ := fun (s : Fin 2 → Sect) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let _push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
let tauNative : K := Matrix.diagonal ![(Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ (-(ell : ℤ)),
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ ell];
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let _radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let _scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let d : (p : Axis) → E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber (p : S) := fun p =>
  Eq.mp (congrArg (fun q : S => E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber q)
    (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property)) (lift (p : S));
∀ (hSpec : ∀ p : Axis, ∃ e : Module.Basis (Fin 2) ℂ (E.Fiber (p : S)),
  d p (e 0) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) • e 0 ∧
  d p (e 1) = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) • e 1),
let E5 := S4StereographicMetric.E5;
let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (hAdapted : ∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (Vec (p : S)), Adapted p b),
∀ (hLiftSmooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
  (fun w : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R w.proj) (lift w.proj w.snd))),
let proj : (p : Axis) → E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S) :=
  fun p => (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
    ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S) →ₗ[ℂ] E.Fiber (p : S));
let readProj := fun (a : S) (p : Axis) =>
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((chart.continuousLinearMapAt ℂ (p : S)).toLinearMap.comp
      ((proj p).comp (chart.symmL ℂ (p : S)).toLinearMap));
∀ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (Vec (p : S))) (lineCurvature : Axis → ℂ),
  ∀ (hBiv : ∀ (p : Axis) (b : Basis (Fin 4) ℝ (Vec (p : S))), Adapted p b →
    axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]),
  ∀ (hCurv : ∀ (a : S) (p : Axis) (hp : (p : S) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    let c := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S) hp (axisBivector p);
    lineCurvature p = Matrix.trace (readProj a p * c)),
∀ (hContinuous : Continuous lineCurvature),
let upCurv := fun (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : Vec p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
∀ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
  ∀ (hUpWedge : ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v : Fin 4 → Vec p),
    upWedge p v = (2 : ℂ) * Matrix.trace
      (upCurv a p hp (v 0) (v 1) * upCurv a p hp (v 2) (v 3) -
        upCurv a p hp (v 0) (v 2) * upCurv a p hp (v 1) (v 3) +
        upCurv a p hp (v 0) (v 3) * upCurv a p hp (v 1) (v 2))),
  ∀ (hUpDensity : ∀ (p : S) (v : Fin 4 → Vec p),
    upWedge p v = (S4OutwardRoundVolume.outwardRoundVolume p v : ℂ) * upDensity p),
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let heatMeasure := S4RoundVolume.roundVolume;
let n := 2 * ν;
∀ (VK : Type v) [AddCommGroup VK] [Module ℂ VK] [FiniteDimensional ℂ VK]
  (rep : Representation ℂ (Multiplicative (ZMod n)) VK),
∀ (axHeat : E2 → Axis),
  ∀ (hHeatChart : ∀ x : E2, (axHeat x : S) = S4StereographicMetric.sphereMap false (emb x)),
∀ (hHeatMeas : Measurable axHeat),
  let heatArea := Measure.map axHeat ((volume : Measure E2).withDensity
    (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2)));
  let heatLineMass := (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂heatArea);
∀ (hHeatRank : (Module.finrank ℂ VK : ℂ) = (∫ p : S, upDensity p ∂heatMeasure) / (8 * (Real.pi : ℂ)^2)),
∀ (hGenerator : rep (Multiplicative.ofAdd (ν : ZMod n)) = -(LinearMap.id : VK →ₗ[ℂ] VK)),
  ∀ (hHeatTrace : ∀ r : ℕ, 0 < r → r < ν →
    let θr := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
    LinearMap.trace ℂ VK (rep (Multiplicative.ofAdd (r : ZMod n))) =
      heatLineMass * ((Real.sin ((ell : ℝ) * θr) : ℂ) / (Real.sin (θr / 2) : ℂ))),
∀ (energyUp : S → ℝ),
  Continuous energyUp →
  (∀ p, 0 ≤ energyUp p ∧ upDensity p = ((2 * energyUp p : ℝ) : ℂ)) →
  (∀ p : S, energyUp p = 0 ↔
    ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (v z : Vec p), upCurv a p hp v z = 0) →
let liftTotal := fun w : Bundle.TotalSpace F E.Fiber =>
  Bundle.TotalSpace.mk' F (R w.proj) (lift w.proj w.snd);
liftTotal^[ν] = id →
let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
let one : Fin ν := ⟨1, by omega⟩;
let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
∃ (L : (j : Fin ν) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p))
    (hLDet : ∀ j p (v w : E.Fiber p), E.determinant (Sector j p) ![L j p v, L j p w] = E.determinant p ![v,w])
    (hLSmooth : ∀ j (sigmaNative : Sect), Smooth sigmaNative → ∃ σj : Sect, Smooth σj ∧ ∀ p, σj (Sector j p) = L j p (sigmaNative p))
    (hLOne : ∀ p (v : E.Fiber p), HEq (L one p v) (lift p v))
    (hLNext : ∀ j p (v : E.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v))
    (hInt : Integrable energyUp heatMeasure)
    (hPoint : ∀ p, 0 ≤ energyUp p ∧ upDensity p = ((2 * energyUp p : ℝ) : ℂ))
    (hMass : (∫ p, energyUp p ∂heatMeasure) =
      (4 * Real.pi ^ 2) * ((∫ p, upDensity p ∂heatMeasure) / (8 * (Real.pi : ℂ) ^ 2)).re)
    (hZero : (∫ p, energyUp p ∂heatMeasure) = 0 ↔
      ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v z : Vec p), upCurv a p hp v z = 0),
    type_of% (@OriginalSameKernelExcludesSubthresholdQuotientCurvatureEnergy.the_same_kernel_excludes_subthreshold_physical_quotient_energy.{u,v}
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec hAdapted hLiftSmooth
      axisBivector lineCurvature hBiv hCurv hContinuous upWedge upDensity hUpWedge hUpDensity
      VK _ _ _ rep axHeat hHeatChart hHeatMeas hHeatRank hGenerator hHeatTrace energyUp hInt hPoint hMass hZero
      L hLDet hLSmooth hLOne hLNext)
) := by
  intro E A hA S F E4 K Vec Sect Smooth hC hHerm hDet ν ell hPos hLt θ R _rotate
    lift hLiftDet hTransport _Γ _push E2 Axis tauNative emb _radial _scale d hSpec
    E5 eigFirst eigOther Adapted hAdapted hLiftSmooth proj readProj
    axisBivector lineCurvature hBiv hCurv hContinuous upCurv upWedge upDensity hUpWedge hUpDensity
  let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S := S4RoundVolume.borelSpace
  intro heatMeasure n VK _ _ _ rep axHeat hHeatChart hHeatMeas heatArea heatLineMass
    hHeatRank hGenerator hHeatTrace energyUp hEnergyContinuous hPoint hPointZero liftTotal hIterate
  have hInt :=
    the_same_continuous_original_energy_is_integrable_on_the_round_sphere energyUp hEnergyContinuous
  have hMass :=
    the_same_actual_native_energy_integral_reads_its_identical_oriented_wedge_mass
      upDensity energyUp hEnergyContinuous (fun p => (hPoint p).2)
  have hZero : (∫ p, energyUp p ∂heatMeasure) = 0 ↔
      ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v z : Vec p), upCurv a p hp v z = 0 := by
    exact (the_same_nonnegative_round_energy_vanishes_pointwise_exactly_at_zero_total
      energyUp hEnergyContinuous (fun p => (hPoint p).1)).trans
      (show (∀ p, energyUp p = 0) ↔ _ from
        ⟨fun h a p hp v z => (hPointZero p).1 (h p) a hp v z,
         fun h p => (hPointZero p).2 (fun a hp v z => h a p hp v z)⟩)
  have hSectors :=
    OriginalNativeSphereHasItsSameJointChernAndAxisCharge.the_same_native_generator_builds_its_actual_finite_cyclic_lift_family
      E A hA hC ν ell hPos hLt lift hSpec hAdapted hLiftSmooth hTransport hHerm hDet hLiftDet hIterate
  choose L hLDet hLSmooth hLOne hLNext _hLiftRead using hSectors
  exact ⟨L, hLDet, hLSmooth, hLOne, hLNext, hInt, hPoint, hMass, hZero,
    @OriginalSameKernelExcludesSubthresholdQuotientCurvatureEnergy.the_same_kernel_excludes_subthreshold_physical_quotient_energy.{u,v}
      E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec hAdapted hLiftSmooth
      axisBivector lineCurvature hBiv hCurv hContinuous upWedge upDensity hUpWedge hUpDensity
      VK _ _ _ rep axHeat hHeatChart hHeatMeas hHeatRank hGenerator hHeatTrace energyUp hInt hPoint hMass hZero
      L hLDet hLSmooth hLOne hLNext⟩


/-- Produce the upstairs energy input from the same native ASD curvature.
The published round-frame result supplies both its six-pair formula and its
pointwise zero test. The integral uses the same oriented wedge density. -/
theorem the_same_native_asd_curvature_supplies_the_six_pair_energy_input_for_the_gap
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ)
      (s : (p : S4StereographicMetric.S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
      ∀ (p : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • s q) p v = f p • A s p v + mvfderiv (𝓡 4) f p v • s p) :
    let S := S4StereographicMetric.S4
    let Vec := fun p : S => TangentSpace (𝓡 4) p
    let curv := fun (a p : S)
      (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v w : Vec p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v, w])
    ∀ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (e : Fin 4 → Vec p), upWedge p e = (2 : ℂ) * Matrix.trace
          (curv a p hp (e 0) (e 1) * curv a p hp (e 2) (e 3) -
            curv a p hp (e 0) (e 2) * curv a p hp (e 1) (e 3) +
            curv a p hp (e 0) (e 3) * curv a p hp (e 1) (e 2))) →
      (∀ (p : S) (e : Fin 4 → Vec p),
        upWedge p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * upDensity p) →
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : Vec p), (curv a p hp v w).conjTranspose = -curv a p hp v w) →
      letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
      letI : BorelSpace S := S4RoundVolume.borelSpace
      let μ := S4RoundVolume.roundVolume
      ∃ energyUp : S → ℝ,
        Continuous energyUp ∧
        (∀ p, 0 ≤ energyUp p ∧ upDensity p = ((2 * energyUp p : ℝ) : ℂ)) ∧
        (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
          (b : Basis (Fin 4) ℝ (Vec p)),
          (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
          energyUp p = ∑ j : Fin 6, S4StereographicMetric.physicalFiberSquare
            (curv a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) ∧
        (∀ p, energyUp p = 0 ↔
          ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0) ∧
        (∫ p, energyUp p ∂μ) =
          (4 * Real.pi ^ 2) * ((∫ p, upDensity p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re := by
  intro S Vec curv upWedge upDensity hUpWedge hUpDensity hASD hSkew μ
  have hSelf (p : S) : p ∈ (S4LocalTwistedCharts.fundamentalChart E p).baseSet :=
    (S4LocalTwistedCharts.plus_base_cover E p).2
  obtain ⟨energyUp, hContinuous, _hInt, hPoint, hSixPairs, hSquarePairs, _⟩ :=
    OriginalRoundASDCurvatureHasItsPhysicalEnergy.the_actual_round_asd_curvature_has_its_original_exterior_energy
      E A hA hC upWedge upDensity hUpWedge hUpDensity hASD
      (fun p => ⟨p, hSelf p, hSkew p p (hSelf p)⟩)
  have hPointZero (p : S) : energyUp p = 0 ↔
      ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : Vec p), curv a p hp v w = 0 := by
    obtain ⟨b, hb⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
    constructor
    · intro hZero a hp
      exact (hSquarePairs a p hp b hb (hSkew a p hp)).2.2.mp hZero
    · intro hFlat
      exact (hSquarePairs p p (hSelf p) b hb (hSkew p p (hSelf p))).2.2.mpr (hFlat p (hSelf p))
  exact ⟨energyUp, hContinuous, hPoint, hSixPairs, hPointZero,
    the_same_actual_native_energy_integral_reads_its_identical_oriented_wedge_mass
      upDensity energyUp hContinuous (fun p => (hPoint p).2)⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereAdmitsItsSameStrongPhysicalQuotientGap
