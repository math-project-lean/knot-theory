import KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing
import KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)

abbrev threeDual : ℝ≥0∞ := ENNReal.ofReal (3 / 2 : ℝ)
abbrev fourDual : ℝ≥0∞ := ENNReal.ofReal (4 / 3 : ℝ)
abbrev sixDual : ℝ≥0∞ := ENNReal.ofReal (6 / 5 : ℝ)
abbrev twelveDual : ℝ≥0∞ := ENNReal.ofReal (12 / 11 : ℝ)

private theorem ofReal_atLeastOne {r : ℝ} (h : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h⟩

private theorem holder_of_real {p q : ℝ} (hp : 1 < p) (hInv : p⁻¹ + q⁻¹ = 1) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  (Real.holderConjugate_iff.mpr ⟨hp, hInv⟩).ennrealOfReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance : Fact (1 ≤ threeDual) := ofReal_atLeastOne (by norm_num)
local instance : Fact (1 ≤ fourDual) := ofReal_atLeastOne (by norm_num)
local instance : Fact (1 ≤ sixDual) := ofReal_atLeastOne (by norm_num)
local instance : Fact (1 ≤ twelveDual) := ofReal_atLeastOne (by norm_num)

local instance : ENNReal.HolderConjugate 3 threeDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 3) (q := 3 / 2) (by norm_num) (by norm_num)

local instance : ENNReal.HolderConjugate 4 fourDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 4) (q := 4 / 3) (by norm_num) (by norm_num)

local instance : ENNReal.HolderConjugate 6 sixDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 6) (q := 6 / 5) (by norm_num) (by norm_num)

local instance : ENNReal.HolderConjugate 12 twelveDual := by
  simpa only [ENNReal.ofReal_ofNat] using
    holder_of_real (p := 12) (q := 12 / 11) (by norm_num) (by norm_num)

abbrev Graph3 := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 threeDual 12 twelveDual
abbrev Graph6 := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 6 sixDual 6 sixDual

def expectedPhysicalDensity (ρ : E4 → ℝ) : Prop :=
  ∀ x ∈ ClosedBall, 1 / 2 ≤ ρ x ∧ ρ x ≤ 2

def ExpectedActualNearbyMetricsGiveTheSameUniformDensity : Prop :=
  ∃ η : ℝ, 0 < η ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ‖g x - 1‖ < η) →
      expectedPhysicalDensity ρ

def ExpectedActualOriginalThresholdAbsorbsTheSameCoefficients : Prop :=
  ∀ (m : ℕ) (T : ℝ), 0 < T →
    ∃ E : ℝ, 0 < E ∧ ∀ Q : ℝ, 0 ≤ Q →
      ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, 0 ≤ B → B ≤ δ →
        T * ((m : ℝ) * (16 * E + 4 * (((4 * m : ℕ) : ℝ) *
          (Q * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * B)))))) ≤ (1 / 2 : ℝ)

def ExpectedActualSmallCoulombFieldHasItsSameLocalW16 : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (η δ E Q : ℝ), 0 < η ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧
      ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
        (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
        actualTraceGraph X tr → (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
        (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
        (∀ x ∈ ClosedBall, ‖g x - 1‖ < η) →
        ∃ (Z C₃ C₆ C_sec : ℝ), 0 ≤ Z ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
          ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
            (F : Fin 4 → Fin 4 → E4 → V) (U : E4 → SU2) (ξ : E4 → PairValues) (M : ℝ),
            Measurable U → 0 ≤ M → ‖a₄‖ ≤ δ →
            (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
            metricDelta ρ G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
            (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ∧
              eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
            (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
            (∀ᵐ x ∂μ, ∀ i j,
              curvatureRow (fun i => (a i).val.1 x) (fun j i => (a i).val.2 j x) i j =
                actualAd (U x) (F i j x)) →
            let O₁ := Metric.ball (0 : E4) (1 / 2)
            let O₂ := Metric.ball (0 : E4) (1 / 4)
            let μ₀ : Measure E4 := volume
            let u := fieldColor b a
            let J := derivativeColor b a
            let M_u := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * ‖a₄‖)
            let R₃ := C₃ * (2 * M + (1 + E + Z) * M_u)
            let R₆ := C₆ * (2 * M + (1 + E + Z) * R₃ + Q * R₃ ^ 2)
            ∃ (hu₁ : ∀ c i, MemLp (u c i) 12 (μ₀.restrict O₁))
              (hJ₁ : ∀ c j i, MemLp (J c j i) 3 (μ₀.restrict O₁))
              (hu₂ : ∀ c i, MemLp (u c i) 6 (μ₀.restrict O₂))
              (hJ₂ : ∀ c j i, MemLp (J c j i) 6 (μ₀.restrict O₂)),
              (∀ c i, ‖(hu₁ c i).toLp (u c i)‖ ≤ R₃) ∧
              (∀ c j i, ‖(hJ₁ c j i).toLp (J c j i)‖ ≤ R₃) ∧
              (∀ c i, ‖(hu₂ c i).toLp (u c i)‖ ≤ C_sec * R₃) ∧
              (∀ c j i, ‖(hJ₂ c j i).toLp (J c j i)‖ ≤ R₆) ∧
              (∀ c i, MemLp (u c i) 12 (physicalVolume O₁ ρ)) ∧
              (∀ c j i, MemLp (J c j i) 3 (physicalVolume O₁ ρ)) ∧
              (∀ c i, MemLp (u c i) 6 (physicalVolume O₂ ρ)) ∧
              (∀ c j i, MemLp (J c j i) 6 (physicalVolume O₂ ρ)) ∧
              ∃ (v₃ : Fin m → Graph3) (v₆ : Fin m → Graph6),
                ‖v₃‖ ≤ R₃ ∧
                (∀ c i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x) =ᵐ[μ₀.restrict O₁] u c i) ∧
                (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x) =ᵐ[μ₀.restrict O₁] J c j i) ∧
                (∀ c i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).1 i x) =ᵐ[μ₀.restrict O₂] u c i) ∧
                (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).2 j i x) =ᵐ[μ₀.restrict O₂] J c j i)

open scoped NNReal

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram flatPrincipal flatSymbol)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets)
open OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
  (principalColor lowerColor quadraticColor forcingColor
    the_same_actual_coulomb_colors_read_the_original_equation
    the_same_actual_coulomb_colors_have_uniform_principal_and_bracket_bounds
    the_same_actual_coulomb_colors_have_their_supported_lp_extensions)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalPhysicalCoulombHasItsSameLocalW16
  (the_same_physical_density_preserves_the_actual_weak_jet
    the_same_physical_weak_coulomb_solution_has_its_local_w16)

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

local instance : ENNReal.HolderTriple 4 12 3 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((12 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

local instance : ENNReal.HolderTriple 12 12 6 := ⟨by
  change (((12 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((12 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((6 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

theorem the_actual_nearby_coulomb_metrics_give_their_uniform_density :
    ExpectedActualNearbyMetricsGiveTheSameUniformDensity := by
  have hd : Continuous (fun A : Gram => Real.sqrt A.det) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  obtain ⟨η, hη, hNear⟩ := Metric.continuousAt_iff.mp
    (hd.continuousAt (x := (1 : Gram))) (1 / 2) (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro g G ρ n hRows hg x hx
  have h := hNear (x := g x) (by simpa only [dist_eq_norm] using hg x hx)
  rw [Matrix.det_one, Real.sqrt_one, ← (hRows.2.2.1 x hx).2.1, Real.dist_eq] at h
  obtain ⟨hLower, hUpper⟩ := abs_lt.mp h
  exact ⟨by linarith, by linarith⟩

private theorem quarter_budget (A : ℝ) (hA : 0 ≤ A) :
    ∃ s : ℝ, 0 < s ∧ A * s ≤ 1 / 4 := by
  have hDen : 0 < 4 * (A + 1) := by positivity
  refine ⟨1 / (4 * (A + 1)), one_div_pos.mpr hDen, ?_⟩
  rw [mul_one_div, div_le_iff₀ hDen]
  linarith

theorem the_actual_original_coulomb_threshold_absorbs_the_same_coefficients :
    ExpectedActualOriginalThresholdAbsorbsTheSameCoefficients := by
  intro m T hT
  let A := T * (m : ℝ) * 16
  obtain ⟨E, hE, hFirst⟩ := quarter_budget A (by dsimp [A]; positivity)
  refine ⟨E, hE, ?_⟩
  intro Q hQ
  let D := T * (m : ℝ) * 4 * ((4 * m : ℕ) : ℝ) * Q *
    (2 : ℝ) ^ (1 / 4 : ℝ) * 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨δ, hδ, hSecond⟩ := quarter_budget D hD
  refine ⟨δ, hδ, ?_⟩
  intro B _hB hBδ
  have hSmallB : D * B ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hBδ hD).trans hSecond
  calc
    _ = A * E + D * B := by dsimp [A, D]; ring
    _ ≤ 1 / 2 := by linarith

theorem the_same_actual_small_coulomb_field_has_its_local_w16 :
    ExpectedActualSmallCoulombFieldHasItsSameLocalW16 := by
  intro m b
  obtain ⟨T, hT, hForMetric⟩ :=
    the_same_physical_weak_coulomb_solution_has_its_local_w16
      2 threeDual fourDual twelveDual sixDual m
  obtain ⟨Ebound, hE, hChooseδ⟩ :=
    the_actual_original_coulomb_threshold_absorbs_the_same_coefficients m T hT
  obtain ⟨ηCoeffs, Qbound, hηCoeffs, hQ, hCoeffs⟩ :=
    the_same_actual_coulomb_colors_have_uniform_principal_and_bracket_bounds m b Ebound hE
  obtain ⟨δ, hδ, hAbsorb⟩ := hChooseδ Qbound hQ
  obtain ⟨ηDensity, hηDensity, hDensity⟩ :=
    the_actual_nearby_coulomb_metrics_give_their_uniform_density
  refine ⟨min ηCoeffs ηDensity, δ, Ebound, Qbound, lt_min hηCoeffs hηDensity, hδ, hE, hQ, ?_⟩
  intro X tr g G ρ n hGraph hSmooth hPosDef hRows hNear
  have hρ := hDensity g G ρ n hRows
    (fun x hx => (hNear x hx).trans_le (min_le_right _ _))
  have hBallDensity : ∀ x ∈ Ball, (1 / 2 : ℝ) ≤ ρ x ∧ ρ x ≤ 2 :=
    fun x hx => hρ x (Metric.ball_subset_closedBall hx)
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hHalfInv : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
  obtain ⟨C₃, C₆, C_sec, hC₃, hC₆, hC_sec, hBootstrap⟩ :=
    hForMetric ρ (1 / 2) 2 hRows.1.contDiffOn hHalf hBallDensity
  have hBallCoeffs (x : E4) (hx : x ∈ Ball) := hCoeffs (g x)
    ((hNear x (Metric.ball_subset_closedBall hx)).trans_le (min_le_left _ _))
  obtain ⟨Zbound, E, Z, q, hZ, hESlots, hZSlots, hqSlots⟩ :=
    the_same_actual_coulomb_colors_have_their_supported_lp_extensions
      m b g G ρ n Ebound Qbound hSmooth hPosDef hRows hE.le hQ
      (fun x hx => (hBallCoeffs x hx).1) (fun x hx => (hBallCoeffs x hx).2)
  obtain ⟨hPhysAC, _, hMem, _, hLpBounds, hWeak⟩ :=
    the_same_physical_density_preserves_the_actual_weak_jet Ball ρ (1 / 2) 2
      Metric.isOpen_ball hRows.1.contDiffOn hHalf hBallDensity
  refine ⟨Zbound, C₃, C₆, C_sec, hZ, hC₃, hC₆, hC_sec, ?_⟩
  intro a a₄ F U ξ M hU hM ha₄ hRead hDelta hξ hProject hCurvature
  obtain ⟨hProjected, _, _, hForcing⟩ :=
    OriginalGaugeCarriesItsActualSelfDualForcing.the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing
      g G ρ n F (fun i => (a i).val) U ξ M hRows hU hM hξ hProject hCurvature
  let ξU := fun x => conjugateForcing (U x) (ξ x)
  let ζ := fun c k x => forcingColor b (ξU x) c k
  obtain ⟨hValues, hJets⟩ :=
    the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets m b X tr a a₄ hGraph hRead
  have hExp : (4 : ℝ≥0∞).toReal⁻¹ = (1 / 4 : ℝ) := by norm_num
  have hFactor : ENNReal.ofReal 2 ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hValuePhys (c : Fin m) (i : Fin 4) :
      eLpNorm (fieldColor b a c i) 4 (physicalVolume Ball ρ) ≤ ENNReal.ofReal (2 * ‖a₄‖) := by
    have hBound := (hLpBounds (fieldColor b a c i) 4 (by norm_num)).2
    rw [hExp] at hBound
    refine hBound.trans ((mul_le_mul' hFactor (hValues c i).2).trans_eq ?_)
    exact (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hActualEq := the_same_actual_coulomb_colors_read_the_original_equation
    m b X a g G ρ n ξU hRows hDelta hProjected
  have hERead : ∀ᵐ x ∂μ, ∀ c k d j i, E c k d j i x = principalColor m (g x) c k d j i := by
    simpa only [EventuallyEq, ae_all_iff] using fun c k d j i => (hESlots c k d j i).2.1
  have hZRead : ∀ᵐ x ∂μ, ∀ c k d i, Z c k d i x = lowerColor m ρ G x c k d i := by
    simpa only [EventuallyEq, ae_all_iff] using fun c k d i => (hZSlots c k d i).2
  have hqRead : ∀ᵐ x ∂μ, ∀ c k d j f i, q c k d j f i x = quadraticColor b (g x) c k d j f i := by
    simpa only [EventuallyEq, ae_all_iff] using fun c k d j f i => (hqSlots c k d j f i).2
  have hSmall := hAbsorb ‖a₄‖ (norm_nonneg _) ha₄
  have hResult := hBootstrap E Z q ζ (fieldColor b a) (derivativeColor b a)
      Ebound Zbound Qbound (2 * M) (2 * ‖a₄‖) hE.le hZ hQ
      (by positivity) (by positivity)
      (fun c k d j i => (hESlots c k d j i).1)
      (fun c k d j i => (hESlots c k d j i).2.2)
      (fun c k d i => (hZSlots c k d i).1)
      (fun c k d j f i => (hqSlots c k d j f i).1)
      (fun c k => (hForcing m b c k).1) (fun c k => (hForcing m b c k).2)
      (fun c i => (hMem _ 4).2 (hValues c i).1) hValuePhys
      (fun c j i => (hMem _ 2).2 (hJets c j i).1)
      (fun c j i => (hWeak _ _ _).2 (hJets c j i).2)
      (by
        intro c k
        apply hPhysAC.ae_le
        filter_upwards [hActualEq, hERead, hZRead, hqRead] with x hRow he hz hq
        simpa only [he, hz, hq, flatPrincipal, flatSymbol, ζ] using hRow c k)
      (by simpa only [hHalfInv] using hSmall)
  simpa only [hHalfInv] using hResult


end KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16
