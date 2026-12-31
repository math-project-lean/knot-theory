import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalDilationKeepsItsCommonDensityEnergyMargin

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (Value TraceJet SameTraceGraph)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots
  (Radius Curvature radiusZero readsCurvature originalMeasureAt physicalSizeAt)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalBallCurvatureEnergy)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows curvatureRow actualAd)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

def originalCommonEnergyCutoff (m C δ : ℝ) : ℝ :=
  δ / (C * (2 * m⁻¹ ^ (1 / 2 : ℝ)))

def ExpectedActualFixedDilationKeepsItsCommonEnergyMargin : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m C δ : ℝ), 0 < m → 0 < C → 0 < δ →
  let ε := originalCommonEnergyCutoff m C δ
  0 < ε ∧
  ∀ (U : Set E4) (g : MetricField) (ρ : E4 → ℝ),
    IsOpen U → ClosedBall ⊆ U → (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
    (∀ x ∈ ClosedBall, (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
    (∀ x ∈ ClosedBall, m ≤ ρ x) →
      ∀ A : Fin 4 → E4 → V, (∀ i, ContDiffOn ℝ ∞ (A i) U) →
        originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
        ∃ (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3) (N : ℝ),
          0 ≤ N ∧ Continuous F₂ ∧ Continuous F₃ ∧ F₂ radiusZero = 0 ∧ F₃ radiusZero = 0 ∧
          ∀ t : Radius, readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t) ∧
            (∀ i j, (fun x : E4 => F₂ t i j x) =ᵐ[μ] fun x => F₃ t i j x) ∧
            C * ‖F₂ t‖ < δ ∧ ‖F₃ t‖ ≤ N ∧
            ∃ (s₂ : Lp ℝ 2 (originalMeasureAt ρ t)) (s₃ : Lp ℝ 3 (originalMeasureAt ρ t)),
              (fun x : E4 => s₂ x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
              (fun x : E4 => s₃ x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
              ENNReal.ofReal (‖s₂‖ ^ 2) = originalBallCurvatureEnergy g ρ A t.val

def ExpectedActualCoulombBranchKeepsItsCommonDensityMargin : Prop :=
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ η : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X tr ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X ∧ sameTraceRead tr₂ tr I ∧
    0 < A₂ ∧ 0 < A₃ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₁₂ ∧ 0 < η ∧
    ∀ (m δ : ℝ), 0 < m → 0 < δ → δ ≤ η →
    let ε := originalCommonEnergyCutoff m (96 * (1 + C₄) ^ 2) δ
    0 < ε ∧
    ∀ (Tr : Submodule ℝ TraceJet) (defect : (Value × Tr) →L[ℝ] V)
      (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
      (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap)
      (η₀ η₁ : ℝ),
      SameTraceGraph Tr → physicalCoefficientRows g ρ G n → ResidualRows X tr Tr defect G R →
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      0 ≤ η₀ → 0 ≤ η₁ →
      49 * A₂ * (η₀ + η₁) ≤ 1 / 2 → (1 + 3 * C₃) * A₃ * (η₀ + η₁) ≤ 1 / 2 →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁) →
      (∀ x ∈ ClosedBall, m ≤ ρ x) → ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
          originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
          ∃ (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3) (N : ℝ),
            0 ≤ N ∧ Continuous F₂ ∧ Continuous F₃ ∧
            ∀ t : Radius,
              readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t) ∧
              ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (U : E4 → SU2)
                (P : E4 → Fin 4 → Matrix2) (K : E4 → Fin 4 → Fin 4 → Matrix2),
                R t a = 0 →
                (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => (a j).val.1 x) →
                ‖a₄‖ ≤ δ →
                (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => dilatedConnection t A i x)
                  (fun k i => direction (dilatedConnection t A i) k x)
                  (P x) (K x) (fun j => (a j).val.1 x) (fun k j => (a j).val.2 k x)) →
                let gₜ : MetricField := fun x => g ((t : ℝ) • x)
                let Gₜ : MetricField := fun x => G ((t : ℝ) • x)
                let ρₜ : E4 → ℝ := fun x => ρ ((t : ℝ) • x)
                let j₂ := fun j : Fin 4 => (I (a j)).val
                let j₃ := fun j : Fin 4 => (a j).val
                (traceNormal tr (normalFromGram gₜ) a =ᵐ[σ] (0 : Sphere → V)) ∧
                (metricDelta ρₜ Gₜ j₃ =ᵐ[μ] (0 : E4 → V)) ∧
                (traceNormal tr₂ (normalFromGram gₜ) (fun j => I (a j)) =ᵐ[σ] (0 : Sphere → V)) ∧
                ‖j₂‖ + ‖a₄‖ ≤ (96 * (1 + C₄) ^ 2) * ‖F₂ t‖ ∧ ‖a₄‖ < δ ∧
                ∃ (a₁₂ : Fin 4 → Lp V 12 μ) (R₂ : Curvature 2) (R₃ : Curvature 3),
                  (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => (a j).val.1 x) ∧
                  ‖a‖ + ‖a₁₂‖ ≤ N ∧
                  (∀ i j, ((fun x : E4 => R₂ i j x) =ᵐ[μ]
                    fun x => curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j) ∧
                    ((fun x : E4 => R₃ i j x) =ᵐ[μ]
                    fun x => curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j) ∧
                    ((fun x : E4 => R₂ i j x) =ᵐ[μ] fun x => actualAd (U x) (F₂ t i j x))) ∧
                  ‖R₂‖ = ‖F₂ t‖ ∧ ‖R₃‖ = ‖F₃ t‖

set_option Elab.async false
set_option maxRecDepth 8192

open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound)
open OriginalDilationCurvatureHasItsActualCriticalSlots
  (the_same_dilation_curvature_has_its_actual_continuous_lp_path)
open OriginalFixedConnectionDilationKeepsItsSmallEnergy
  (the_same_fixed_connection_dilation_keeps_its_small_energy)
open private inverse_entries_continuous_on_closed_ball curvature_size_with_original_weight
  two_norm_sq_on_same_measure from
  KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_fixed_dilation_keeps_its_common_energy_margin :
    ExpectedActualFixedDilationKeepsItsCommonEnergyMargin := by
  intro m C δ hm hC hδ
  let K : ℝ := 2 * m⁻¹ ^ (1 / 2 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hCK : 0 < C * K := mul_pos hC hK
  let ε := originalCommonEnergyCutoff m C δ
  have hε : 0 < ε := div_pos hδ hCK
  have hScale : C * (K * ε) = δ := by
    rw [← mul_assoc]
    change (C * K) * (δ / (C * K)) = δ
    field_simp
  refine ⟨hε, ?_⟩
  intro U g ρ hU hCU hg hρ hGeometry hClose hMin A hA hεEnergy
  have hInv := inverse_entries_continuous_on_closed_ball g hg fun x hx => (hGeometry x hx).1
  have hgU (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => g x i j) U := (hg i j).contDiffOn
  have hGeom (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ ρ x = Real.sqrt (g x).det := ⟨(hGeometry x hx).1, (hGeometry x hx).2.2⟩
  obtain ⟨F₂, F₃, hc₂, hc₃, hz₂, hz₃, hRead⟩ :=
    the_same_dilation_curvature_has_its_actual_continuous_lp_path U A hU hCU hA
  obtain ⟨hEnergy, M, hM, hL3⟩ :=
    the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound
      U A g ρ hU hCU hA hgU hρ.continuous.continuousOn hGeom
  have hFinite : originalBallCurvatureEnergy g ρ A 1 < ⊤ :=
    hεEnergy.trans ENNReal.ofReal_lt_top
  have hSmall :=
    (the_same_fixed_connection_dilation_keeps_its_small_energy
      U A g ρ hU hCU hA hgU hρ.continuous.continuousOn hGeom hFinite).2.2.2.2
  let N : ℝ := 2 * m⁻¹ ^ (1 / 3 : ℝ) * M
  refine ⟨F₂, F₃, N, ?_, hc₂, hc₃, hz₂, hz₃, ?_⟩
  · dsimp [N]
    positivity
  · intro t
    obtain ⟨hR₂, hR₃⟩ := hRead t
    obtain ⟨s₂, hs₂, hNorm₂⟩ :=
      curvature_size_with_original_weight (p := 2) (Or.inl rfl) A g ρ hρ m hm hMin hInv hClose t
        (F₂ t) hR₂
    obtain ⟨s₃, hs₃, hNorm₃⟩ :=
      curvature_size_with_original_weight (p := 3) (Or.inr rfl) A g ρ hρ m hm hMin hInv hClose t
        (F₃ t) hR₃
    have hEnergy₂ : ENNReal.ofReal (‖s₂‖ ^ 2) = originalBallCurvatureEnergy g ρ A t.val :=
      (two_norm_sq_on_same_measure s₂ hs₂).trans (hEnergy t.val t.property)
    have hEnergyStrict : ENNReal.ofReal (‖s₂‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
      have hs := hSmall ε hε hεEnergy t.val t.property
      exact hEnergy₂.trans (hEnergy t.val t.property).symm ▸ hs
    have hs₂lt : ‖s₂‖ < ε := by
      by_contra! hn
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hn 2))) hEnergyStrict
    have hNorm₂' : ‖F₂ t‖ ≤ K * ‖s₂‖ := by
      simpa only [K, ENNReal.toReal_ofNat, one_div] using hNorm₂
    have hMargin : C * ‖F₂ t‖ < δ := by
      rw [← hScale]
      exact mul_lt_mul_of_pos_left
        (hNorm₂'.trans_lt (mul_lt_mul_of_pos_left hs₂lt hK)) hC
    have hs₃le : ‖s₃‖ ≤ M := by
      rw [Lp.norm_def, eLpNorm_congr_ae hs₃]
      exact (hL3 t.val t.property).2
    have hNorm₃' : ‖F₃ t‖ ≤ 2 * m⁻¹ ^ (1 / 3 : ℝ) * ‖s₃‖ := by
      simpa only [ENNReal.toReal_ofNat, one_div] using hNorm₃
    have hBound₃ : ‖F₃ t‖ ≤ N :=
      hNorm₃'.trans (mul_le_mul_of_nonneg_left hs₃le (by positivity))
    exact ⟨hR₂, hR₃, fun i j => (hR₂ i j).trans (hR₃ i j).symm,
      hMargin, hBound₃, s₂, s₃, hs₂, hs₃, hEnergy₂⟩

open OriginalDilationCoulombRowsKeepTheirActualEnergyMargin
  (the_same_signed_dilation_zero_has_its_actual_physical_coulomb_rows)
open OriginalNormalZeroCoulombGainUsesTheActualGaugeCurvature
  (the_same_actual_gauge_curvature_supplies_the_small_branch_gain)
open OriginalBallMetricChoicesShareTheirActualFirstRows
  (the_same_actual_ball_metric_choices_share_their_first_rows_and_delta)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet values)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (metricConormal)
open private dilation_maps_unitClosed from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
open private volumeFactor norm_values_from_four norm_forget_submodule first_rows_near_on_dilation
  curvature_dilation_read from
  KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_coulomb_branch_keeps_its_common_density_margin :
    ExpectedActualCoulombBranchKeepsItsCommonDensityMargin := by
  obtain ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, _, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, _, hBranch⟩ :=
    the_same_actual_gauge_curvature_supplies_the_small_branch_gain
  refine ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, ?_⟩
  intro m δ hm hδ hδη
  let B : ℝ := 96 * (1 + C₄) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hMargin := the_same_fixed_dilation_keeps_its_common_energy_margin m B δ hm hB hδ
  refine ⟨hMargin.1, ?_⟩
  intro Tr defect g G ρ n R η₀ η₁ hTr hCoeff hRows hg hPos hInv hη₀ hη₁ hSmall₂ hSmall₃
    hNear hDeriv hMin A hA hSmallEnergy
  have hGeometry (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det :=
    ⟨hPos x hx, (hCoeff.2.2.1 x hx).1, (hCoeff.2.2.1 x hx).2.1⟩
  have hEnergy := hMargin.2 Set.univ g ρ isOpen_univ (subset_univ _)
    hg hCoeff.1 hGeometry hInv hMin
  obtain ⟨F₂, F₃, M, hM, hCont₂, hCont₃, _, _, hCurvature⟩ :=
    hEnergy A (fun i => (hA i).contDiffOn) hSmallEnergy
  let D : ℝ := 4 * C₃ * (1 + C₁₂) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let N : ℝ := D * (M + volumeFactor * δ)
  have hN : 0 ≤ N := mul_nonneg hD (add_nonneg hM (mul_nonneg ENNReal.toReal_nonneg hδ.le))
  refine ⟨F₂, F₃, N, hN, hCont₂, hCont₃, ?_⟩
  intro t
  obtain ⟨hF₂, hF₃, _, hMargin, hCurv₃, _⟩ := hCurvature t
  let gₜ : MetricField := fun x => g (t.val • x)
  let Gₜ : MetricField := fun x => G (t.val • x)
  let ρₜ : E4 → ℝ := fun x => ρ (t.val • x)
  have hDilation : ContDiff ℝ ∞ (fun x : E4 => t.val • x) :=
    ContDiff.const_smul t.val contDiff_id
  have hgₜ (i j : Fin 4) : ContDiff ℝ ∞ (fun x => gₜ x i j) := (hg i j).comp hDilation
  have hPosₜ (x : E4) (hx : x ∈ ClosedBall) : (gₜ x).PosDef :=
    hPos _ (dilation_maps_unitClosed t.property hx)
  obtain ⟨ρ', β, G', n', hCoeff', _, hBoundary', hGain⟩ := hBranch gₜ hgₜ hPosₜ
  have hβ (θ : Sphere) : 0 < β θ := (hBoundary' θ).1
  have hConormal (θ : Sphere) (j : Fin 4) : metricConormal G' j θ = β θ * n' θ j :=
    (hBoundary' θ).2.2 j
  obtain ⟨hCoeffₜ, _, hG, hn, hDifferential, hZeros⟩ :=
    the_same_signed_dilation_zero_has_its_actual_physical_coulomb_rows X tr Tr defect
      g G ρ n R hTr hCoeff hRows t ρ' G' n' β hCoeff' hβ hConormal
  obtain ⟨hNear', hDeriv'⟩ :=
    first_rows_near_on_dilation G G' t η₀ η₁ hCoeff.2.1 hNear hDeriv hG hDifferential
  obtain ⟨_, _, _, _, hCompareDelta⟩ :=
    the_same_actual_ball_metric_choices_share_their_first_rows_and_delta gₜ ρₜ ρ' Gₜ G'
      (normalFromGram gₜ) n' hCoeffₜ hCoeff'
  have hRaw₂ := curvature_dilation_read A t (F₂ t) hF₂
  have hRaw₃ := curvature_dilation_read A t (F₃ t) hF₃
  refine ⟨hF₂, hF₃, ?_⟩
  intro a a₄ U P K hZero hRep₄ hCap hGauge
  dsimp only
  let j₂ : FieldJet 2 := fun j => (I (a j)).val
  let j₃ : FieldJet 3 := fun j => (a j).val
  obtain ⟨hNormal', hDelta'⟩ := (hZeros a).mp hZero
  have hNormal : traceNormal tr (normalFromGram gₜ) a =ᵐ[σ] (0 : Sphere → V) := by
    rw [hn]
    exact hNormal'
  let a₀ (j : Fin 4) (x : E4) : V := (a j).val.1 x
  let a₁ (i j : Fin 4) (x : E4) : V := (a j).val.2 i x
  have hCompare : metricDelta ρₜ Gₜ j₃ =ᵐ[μ] metricDelta ρ' G' j₃ :=
    hCompareDelta a₀ a₀ a₁ a₁ (fun _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
  have hDelta : metricDelta ρₜ Gₜ j₃ =ᵐ[μ] (0 : E4 → V) := hCompare.trans hDelta'
  let raw (x : E4) (i : Fin 4) : V := dilatedConnection t A i x
  let J (x : E4) (k i : Fin 4) : V := direction (dilatedConnection t A i) k x
  obtain ⟨hNormal₂', _, R₂, R₃, a₁₂, _, _, hRead, hNorm₂, hNorm₃, hRep₁₂, _, _, _,
    hBound₂, hBound₃, _⟩ :=
    hGain η₀ η₁ hη₀ hη₁ hSmall₂ hSmall₃ hNear' hDeriv' a a₄ U raw J P K (F₂ t) (F₃ t)
      hNormal' hDelta' hRep₄ (hCap.trans hδη) hRaw₂ hRaw₃ hGauge
  have hNormal₂ : traceNormal tr₂ (normalFromGram gₜ) (fun j => I (a j)) =ᵐ[σ] (0 : Sphere → V) := by
    rw [hn]
    exact hNormal₂'
  have hStrict : ‖a₄‖ < δ :=
    ((le_add_of_nonneg_left (norm_nonneg j₂)).trans hBound₂).trans_lt hMargin
  have hValues : ‖values j₃‖ ≤ volumeFactor * δ :=
    norm_values_from_four j₃ a₄ hδ.le hCap hRep₄
  have hColumnNorm : ‖a‖ = ‖j₃‖ := norm_forget_submodule a
  have hUniform : ‖a‖ + ‖a₁₂‖ ≤ N := by
    rw [hColumnNorm]
    exact hBound₃.trans (mul_le_mul_of_nonneg_left (add_le_add hCurv₃ hValues) hD)
  exact ⟨hNormal, hDelta, hNormal₂, hBound₂, hStrict, a₁₂, R₂, R₃, hRep₁₂, hUniform,
    hRead, hNorm₂, hNorm₃⟩

#print axioms the_same_fixed_dilation_keeps_its_common_energy_margin
#print axioms the_same_actual_coulomb_branch_keeps_its_common_density_margin

end KnotHolonomy.ProofExecution20261113.OriginalDilationKeepsItsCommonDensityEnergyMargin
