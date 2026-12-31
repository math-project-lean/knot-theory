import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombW16KeepsItsUniformStageBounds

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalCoulombColorRowsHaveTheirActualLocalCoefficients (lowerColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

def ExpectedActualCoulombLowerRowKeepsItsUniformBound : Prop :=
  ∀ (m : ℕ) (d : E4 → ℝ) (G : MetricField) (D : ℝ), 0 ≤ D →
    (∀ x ∈ Ball, (1 / 2 : ℝ) ≤ d x) →
    (∀ x ∈ Ball, ∀ i j k : Fin 4,
      ‖fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)‖ ≤ D) →
    ∀ x ∈ Ball, ∀ c a e i, ‖lowerColor m d G x c a e i‖ ≤ 8 * D

def ExpectedActualUniformLowerColorsHaveTheirSupportedLpSlots : Prop :=
  ∀ (m : ℕ) (d : E4 → ℝ) (G : MetricField) (D : ℝ), 0 ≤ D →
    ContDiff ℝ ∞ d → (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
    (∀ x ∈ Ball, (1 / 2 : ℝ) ≤ d x) →
    (∀ x ∈ Ball, ∀ i j k : Fin 4,
      ‖fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)‖ ≤ D) →
    ∃ Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ (volume : Measure E4),
      (∀ c a e i, ‖Z c a e i‖ ≤ 8 * D) ∧
      (∀ c a e i, (fun x : E4 => Z c a e i x) =ᵐ[μ] fun x => lowerColor m d G x c a e i) ∧
      ∀ c a e i, (fun x : E4 => Z c a e i x) =ᵐ[(volume : Measure E4).restrict Ballᶜ] (0 : E4 → ℝ)

def ExpectedActualCoulombW16HasUniformPhysicalStageConstants : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (D : ℝ), 0 ≤ D →
    ∃ (η δ E Q C₃ C₆ C_sec : ℝ),
      0 < η ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
        (g G : MetricField) (d : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
        actualTraceGraph X tr →
        (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
        physicalCoefficientRows g d G n →
        (∀ x ∈ ClosedBall, ‖g x - 1‖ < η) →
        (∀ x ∈ Ball, ∀ i j k : Fin 4,
          ‖fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)‖ ≤ D) →
        ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
          (F : Fin 4 → Fin 4 → E4 → V) (U : E4 → SU2) (ξ : E4 → PairValues) (M : ℝ),
          Measurable U → 0 ≤ M → ‖a₄‖ ≤ δ →
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal M) →
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun i => (a i).val.1 x) (fun j i => (a i).val.2 j x) i j =
              actualAd (U x) (F i j x)) →
          SamePhysicalLocalW16 b a a₄ d E (8 * D) Q C₃ C₆ C_sec M

set_option Elab.async false
set_option maxRecDepth 4096
open scoped NNReal

open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (lowerCorrection flatPrincipal flatSymbol)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (fieldColor derivativeColor the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets)
open OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
  (principalColor quadraticColor forcingColor the_same_actual_coulomb_colors_read_the_original_equation
    the_same_actual_coulomb_colors_have_uniform_principal_and_bracket_bounds
    the_same_actual_coulomb_colors_have_their_supported_lp_extensions)
open OriginalGaugeCarriesItsActualSelfDualForcing
  (conjugateForcing the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing)
open OriginalCoulombGaugeSuppliesItsActualLocalW16
  (threeDual fourDual sixDual twelveDual
    the_actual_nearby_coulomb_metrics_give_their_uniform_density
    the_actual_original_coulomb_threshold_absorbs_the_same_coefficients)
open OriginalPhysicalCoulombHasItsSameLocalW16
  (the_same_local_coefficient_has_its_supported_linfty_extension
    the_same_physical_density_preserves_the_actual_weak_jet
    the_same_physical_weak_coulomb_solution_has_its_local_w16)

theorem the_actual_coulomb_lower_row_keeps_its_uniform_bound :
    ExpectedActualCoulombLowerRowKeepsItsUniformBound := by
  intro m d G D hD hd hDerivative x hx c a e i
  have hBound : 0 ≤ 8 * D := by positivity
  by_cases heq : c = e
  · simp only [lowerColor, ite_eq_left heq]
    refine Fin.cases ?_ (fun r => ?_) a
    · have hdInv : ‖(d x)⁻¹‖ ≤ 2 := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hd x hx)))]
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hd x hx)
      have hSum : ‖∑ j : Fin 4, fderiv ℝ (fun y => G y j i) x
          (S4StereographicMetric.basis j)‖ ≤ 4 * D := by
        calc
          _ ≤ ∑ j : Fin 4, ‖fderiv ℝ (fun y => G y j i) x (S4StereographicMetric.basis j)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _j : Fin 4, D := Finset.sum_le_sum fun j _ => hDerivative x hx j i j
          _ = 4 * D := by norm_num [Finset.sum_const, nsmul_eq_mul]
      simp only [lowerCorrection, Fin.cases_zero, norm_mul]
      exact (mul_le_mul hdInv hSum (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · simpa only [lowerCorrection, Fin.cases_succ, norm_zero] using hBound
  · simpa only [lowerColor, ite_eq_right heq, norm_zero] using hBound

private theorem lower_color_continuous_on_ball (m : ℕ) (d : E4 → ℝ) (G : MetricField)
    (hd : ContDiff ℝ ∞ d) (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hdPos : ∀ x ∈ Ball, 0 < d x) (c : Fin m) (a : Fin 4) (e : Fin m) (i : Fin 4) :
    ContinuousOn (fun x => lowerColor m d G x c a e i) Ball := by
  by_cases heq : c = e
  · simp only [lowerColor, ite_eq_left heq]
    refine Fin.cases ?_ (fun r => ?_) a
    · simp only [lowerCorrection, Fin.cases_zero]
      apply (hd.continuous.continuousOn.inv₀ (fun x hx => (hdPos x hx).ne')).mul
      apply continuousOn_finsetSum
      intro j _
      exact (((hG j i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    · simpa only [lowerCorrection, Fin.cases_succ] using
        (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : ℝ)) Ball)
  · simpa only [lowerColor, ite_eq_right heq] using
      (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : ℝ)) Ball)

theorem the_actual_uniform_lower_colors_have_their_supported_lp_slots :
    ExpectedActualUniformLowerColorsHaveTheirSupportedLpSlots := by
  intro m d G D hD hd hG hMin hDerivative
  have hdPos : ∀ x ∈ Ball, 0 < d x :=
    fun x hx => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hMin x hx)
  have hBound := the_actual_coulomb_lower_row_keeps_its_uniform_bound m d G D hD hMin hDerivative
  have hBall : MeasurableSet Ball := Metric.isOpen_ball.measurableSet
  have hSlot (c : Fin m) (a : Fin 4) (e : Fin m) (i : Fin 4) :=
    the_same_local_coefficient_has_its_supported_linfty_extension Ball
      (fun x => lowerColor m d G x c a e i) (8 * D) hBall
      ((lower_color_continuous_on_ball m d G hd hG hdPos c a e i).aemeasurable hBall)
      (by positivity)
      ((ae_restrict_mem (μ := (volume : Measure E4)) hBall).mono
        (fun x hx => hBound x hx c a e i))
  choose Z hZ using hSlot
  exact ⟨Z, fun c a e i => (hZ c a e i).1, fun c a e i => (hZ c a e i).2.1,
    fun c a e i => (hZ c a e i).2.2⟩

private theorem physical_volume_one (O : Set E4) :
    physicalVolume O (fun _ => 1) = (volume : Measure E4).restrict O := by
  simp only [physicalVolume, ENNReal.ofReal_one]
  exact withDensity_one

private theorem ofReal_atLeastOne {r : ℝ} (h : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h⟩

private theorem holder_of_real {p q : ℝ} (hp : 1 < p) (hInv : p⁻¹ + q⁻¹ = 1) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  (Real.holderConjugate_iff.mpr ⟨hp, hInv⟩).ennrealOfReal

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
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

theorem the_same_actual_coulomb_w16_has_its_uniform_physical_stage_constants :
    ExpectedActualCoulombW16HasUniformPhysicalStageConstants := by
  intro m b D hD
  obtain ⟨T, hT, hForDensity⟩ :=
    the_same_physical_weak_coulomb_solution_has_its_local_w16
      2 threeDual fourDual twelveDual sixDual m
  have hOne : ∀ x ∈ Ball, (1 : ℝ) ≤ (fun _ : E4 => (1 : ℝ)) x ∧
      (fun _ : E4 => (1 : ℝ)) x ≤ 1 := fun _ _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨C₃, C₆, C_sec, hC₃, hC₆, hC_sec, hBootstrap⟩ :=
    hForDensity (fun _ => 1) 1 1 contDiff_const.contDiffOn zero_lt_one hOne
  simp only [physical_volume_one, inv_one, Real.one_rpow, one_mul] at hBootstrap
  have hFlatWeak :=
    (the_same_physical_density_preserves_the_actual_weak_jet Ball (fun _ => 1) 1 1
      Metric.isOpen_ball contDiff_const.contDiffOn zero_lt_one hOne).2.2.2.2.2
  obtain ⟨Ebound, hE, hChooseδ⟩ :=
    the_actual_original_coulomb_threshold_absorbs_the_same_coefficients m T hT
  obtain ⟨ηCoeffs, Qbound, hηCoeffs, hQ, hCoeffs⟩ :=
    the_same_actual_coulomb_colors_have_uniform_principal_and_bracket_bounds m b Ebound hE
  obtain ⟨δ, hδ, hAbsorb⟩ := hChooseδ Qbound hQ
  obtain ⟨ηDensity, hηDensity, hDensity⟩ :=
    the_actual_nearby_coulomb_metrics_give_their_uniform_density
  refine ⟨min ηCoeffs ηDensity, δ, Ebound, Qbound, C₃, C₆, C_sec,
    lt_min hηCoeffs hηDensity, hδ, hE, hQ, hC₃, hC₆, hC_sec, ?_⟩
  intro X tr g G d n hGraph hSmooth hPosDef hRows hNear hDerivative
  have hρ := hDensity g G d n hRows (fun x hx => (hNear x hx).trans_le (min_le_right _ _))
  have hBallDensity : ∀ x ∈ Ball, (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2 :=
    fun x hx => hρ x (Metric.ball_subset_closedBall hx)
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, _, hPhysMem, hTopEq, _, _⟩ :=
    the_same_physical_density_preserves_the_actual_weak_jet Ball d (1 / 2) 2
      Metric.isOpen_ball hRows.1.contDiffOn hHalf hBallDensity
  have hBallCoeffs (x : E4) (hx : x ∈ Ball) := hCoeffs (g x)
    ((hNear x (Metric.ball_subset_closedBall hx)).trans_le (min_le_left _ _))
  obtain ⟨_, E, _, q, _, hESlots, _, hqSlots⟩ :=
    the_same_actual_coulomb_colors_have_their_supported_lp_extensions
      m b g G d n Ebound Qbound hSmooth hPosDef hRows hE.le hQ
      (fun x hx => (hBallCoeffs x hx).1) (fun x hx => (hBallCoeffs x hx).2)
  obtain ⟨Z, hZBound, hZSlots, _⟩ :=
    the_actual_uniform_lower_colors_have_their_supported_lp_slots
      m d G D hD hRows.1 hRows.2.1 (fun x hx => (hBallDensity x hx).1) hDerivative
  intro a a₄ F U ξ M hU hM ha₄ hRead hDelta hξ hProject hCurvature
  obtain ⟨hProjected, _, _, hForcing⟩ :=
    the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing
      g G d n F (fun i => (a i).val) U ξ M hRows hU hM hξ hProject hCurvature
  let ξU := fun x => conjugateForcing (U x) (ξ x)
  let ζ := fun c k x => forcingColor b (ξU x) c k
  obtain ⟨hValues, hJets⟩ :=
    the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets m b X tr a a₄ hGraph hRead
  let M_u := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * ‖a₄‖)
  have hMajor : ‖a₄‖ ≤ M_u := by
    calc
      ‖a₄‖ ≤ 2 * ‖a₄‖ := by linarith [norm_nonneg a₄]
      _ ≤ M_u := by
        simpa only [one_mul, M_u] using mul_le_mul_of_nonneg_right
          (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4))
          (by positivity : 0 ≤ 2 * ‖a₄‖)
  have hζNorm (c : Fin m) (k : Fin 4) : eLpNorm (ζ c k) ⊤ μ ≤ ENNReal.ofReal (2 * M) := by
    exact (hTopEq (ζ c k)).symm.trans_le (hForcing m b c k).2
  have hActualEq := the_same_actual_coulomb_colors_read_the_original_equation
    m b X a g G d n ξU hRows hDelta hProjected
  have hERead : ∀ᵐ x ∂μ, ∀ c k e j i, E c k e j i x = principalColor m (g x) c k e j i := by
    simpa only [EventuallyEq, ae_all_iff] using fun c k e j i => (hESlots c k e j i).2.1
  have hZRead : ∀ᵐ x ∂μ, ∀ c k e i, Z c k e i x = lowerColor m d G x c k e i := by
    simpa only [EventuallyEq, ae_all_iff] using hZSlots
  have hqRead : ∀ᵐ x ∂μ, ∀ c k e j f i, q c k e j f i x = quadraticColor b (g x) c k e j f i := by
    simpa only [EventuallyEq, ae_all_iff] using fun c k e j f i => (hqSlots c k e j f i).2
  have hSmall := hAbsorb ‖a₄‖ (norm_nonneg _) ha₄
  have hResult := hBootstrap E Z q ζ (fieldColor b a) (derivativeColor b a)
    Ebound (8 * D) Qbound (2 * M) M_u hE.le (by positivity) hQ (by positivity) (by dsimp [M_u]; positivity)
    (fun c k e j i => (hESlots c k e j i).1)
    (fun c k e j i => (hESlots c k e j i).2.2)
    hZBound (fun c k e j f i => (hqSlots c k e j f i).1)
    (fun c k => (hPhysMem _ ⊤).1 (hForcing m b c k).1) hζNorm
    (fun c i => (hValues c i).1)
    (fun c i => (hValues c i).2.trans (ENNReal.ofReal_le_ofReal hMajor))
    (fun c j i => (hJets c j i).1)
    (fun c j i => (hFlatWeak _ _ _).2 (hJets c j i).2)
    (by
      intro c k
      filter_upwards [hActualEq, hERead, hZRead, hqRead] with x hRow he hz hq
      simpa only [he, hz, hq, flatPrincipal, flatSymbol, ζ] using hRow c k)
    hSmall
  let O₁ := Metric.ball (0 : E4) (1 / 2)
  let O₂ := Metric.ball (0 : E4) (1 / 4)
  have hSub₁ : O₁ ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hSub₂ : O₂ ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hMem₁ := (the_same_physical_density_preserves_the_actual_weak_jet O₁ d (1 / 2) 2
    Metric.isOpen_ball hRows.1.contDiffOn hHalf (fun x hx => hBallDensity x (hSub₁ hx))).2.2.1
  have hMem₂ := (the_same_physical_density_preserves_the_actual_weak_jet O₂ d (1 / 2) 2
    Metric.isOpen_ball hRows.1.contDiffOn hHalf (fun x hx => hBallDensity x (hSub₂ hx))).2.2.1
  obtain ⟨hu₁, hJ₁, hu₂, hJ₂, hNu₁, hNJ₁, hNu₂, hNJ₂, _, _, _, _, hGraphs⟩ := hResult
  exact ⟨hu₁, hJ₁, hu₂, hJ₂, hNu₁, hNJ₁, hNu₂, hNJ₂,
    fun c i => (hMem₁ _ 12).2 (hu₁ c i), fun c j i => (hMem₁ _ 3).2 (hJ₁ c j i),
    fun c i => (hMem₂ _ 6).2 (hu₂ c i), fun c j i => (hMem₂ _ 6).2 (hJ₂ c j i), hGraphs⟩


end KnotHolonomy.ProofExecution20261113.OriginalCoulombW16KeepsItsUniformStageBounds

