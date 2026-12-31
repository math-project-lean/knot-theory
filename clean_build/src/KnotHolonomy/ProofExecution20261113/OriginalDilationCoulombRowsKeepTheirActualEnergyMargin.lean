import KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGainUsesTheActualGaugeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalDilationCoulombRowsKeepTheirActualEnergyMargin

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (traceNormal metricDelta)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (Value BoundaryValue TraceJet SameTraceGraph metricConormal)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots
  (Radius Curvature radiusZero readsCurvature originalMeasureAt physicalSizeAt)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (originalBallCurvatureEnergy)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualSignedDilationRecoversItsPhysicalZeros : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet 3)) (tr : X →L[ℝ] BoundaryValue)
    (Tr : Submodule ℝ TraceJet) (defect : (Value × Tr) →L[ℝ] V)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
    SameTraceGraph Tr → physicalCoefficientRows g ρ G n → ResidualRows X tr Tr defect G R →
    ∀ (t : Radius) (ρ' : E4 → ℝ) (G' : MetricField) (n' : Sphere → Fin 4 → ℝ) (β : Sphere → ℝ),
      let gₜ : MetricField := fun x => g ((t : ℝ) • x)
      let Gₜ : MetricField := fun x => G ((t : ℝ) • x)
      let ρₜ : E4 → ℝ := fun x => ρ ((t : ℝ) • x)
      physicalCoefficientRows gₜ ρ' G' n' →
      (∀ θ, 0 < β θ) → (∀ θ j, metricConormal G' j θ = β θ * n' θ j) →
      physicalCoefficientRows gₜ ρₜ Gₜ (normalFromGram gₜ) ∧
      EqOn ρₜ ρ' ClosedBall ∧ EqOn Gₜ G' ClosedBall ∧ normalFromGram gₜ = n' ∧
      (∀ i j : Fin 4, EqOn (fderiv ℝ (fun x => Gₜ x i j))
        (fderiv ℝ (fun x => G' x i j)) ClosedBall) ∧
      ∀ a : Fin 4 → X, (R t a = 0 ↔
        (traceNormal tr n' a =ᵐ[σ] (0 : Sphere → V)) ∧
        (metricDelta ρ' G' (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V)))

def ExpectedActualFixedDilationHasItsChosenUniformEnergyMargin : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Set E4) (g : MetricField) (ρ : E4 → ℝ),
    IsOpen U → ClosedBall ⊆ U → (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
    (∀ x ∈ ClosedBall, (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
    ∀ (C δ : ℝ), 0 < C → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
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


open OriginalBallMetricChoicesShareTheirActualFirstRows
  (the_same_actual_ball_metric_choices_share_their_first_rows_and_delta)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (bulkRead the_same_signed_residual_vanishes_iff_its_actual_coulomb_rows_vanish)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound)
open OriginalDilationCurvatureHasItsActualCriticalSlots
  (the_same_dilation_curvature_has_its_actual_continuous_lp_path)
open OriginalFixedConnectionDilationKeepsItsSmallEnergy
  (the_same_fixed_connection_dilation_keeps_its_small_energy)

open private dilation_maps_unitClosed from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

open private inverse_entries_continuous_on_closed_ball curvature_size_with_original_weight
  two_norm_sq_on_same_measure from
  KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots

set_option Elab.async false
set_option maxRecDepth 8192

private lemma ae_actual_closed_ball : ∀ᵐ x ∂μ, x ∈ ClosedBall := by
  exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
    fun _ hx => Metric.ball_subset_closedBall hx

private lemma dilate_physical_coefficients {g G : MetricField} {ρ : E4 → ℝ}
    {n : Sphere → Fin 4 → ℝ} (h : physicalCoefficientRows g ρ G n) (t : Radius) :
    physicalCoefficientRows
      (fun x => g (t.val • x)) (fun x => ρ (t.val • x)) (fun x => G (t.val • x))
      (normalFromGram (fun x => g (t.val • x))) := by
  obtain ⟨hρ, hG, hCoeff, _⟩ := h
  have hDilation : ContDiff ℝ ∞ (fun x : E4 => t.val • x) :=
    ContDiff.const_smul t.val contDiff_id
  exact ⟨hρ.comp hDilation, fun i j => (hG i j).comp hDilation,
    fun x hx => hCoeff _ (dilation_maps_unitClosed t.property hx), fun _ => rfl⟩

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_dilation_zero_has_its_actual_physical_coulomb_rows :
    ExpectedActualSignedDilationRecoversItsPhysicalZeros := by
  intro X tr Tr defect g G ρ n R hTr hPhysical hRows t ρ' G' n' β
  dsimp only
  intro hRep hβ hNormal
  let gₜ : MetricField := fun x => g (t.val • x)
  let Gₜ : MetricField := fun x => G (t.val • x)
  let ρₜ : E4 → ℝ := fun x => ρ (t.val • x)
  have hDilated : physicalCoefficientRows gₜ ρₜ Gₜ (normalFromGram gₜ) :=
    dilate_physical_coefficients hPhysical t
  obtain ⟨hρ, hG, hN, hDeriv, hDelta⟩ :=
    the_same_actual_ball_metric_choices_share_their_first_rows_and_delta
      gₜ ρₜ ρ' Gₜ G' (normalFromGram gₜ) n' hDilated hRep
  have hPos : ∀ᵐ x ∂μ, 0 < ρₜ x :=
    ae_actual_closed_ball.mono (fun x hx => (hDilated.2.2.1 x hx).1)
  have hConormal (θ : Sphere) (j : Fin 4) : metricConormal Gₜ j θ = β θ * n' θ j := by
    have hEq : Gₜ (θ : E4) = G' (θ : E4) := hG (Metric.sphere_subset_closedBall θ.property)
    calc
      _ = metricConormal G' j θ := by
        unfold metricConormal
        rw [hEq]
      _ = _ := hNormal θ j
  refine ⟨hDilated, hρ, hG, hN, hDeriv, ?_⟩
  intro a
  obtain ⟨hValue, hBoundary⟩ := hRows t.val t.property a
  have hZero :=
    the_same_signed_residual_vanishes_iff_its_actual_coulomb_rows_vanish
      X tr Tr a (R t.val a).val hTr Gₜ ρₜ β n' hPos hβ hConormal hValue hBoundary
  change (R t.val a).val = 0 ↔
    (metricDelta ρₜ Gₜ (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V)) ∧
      (traceNormal tr n' a =ᵐ[σ] (0 : Sphere → V)) at hZero
  let a₀ (j : Fin 4) (x : E4) : V := (a j).val.1 x
  let a₁ (i j : Fin 4) (x : E4) : V := (a j).val.2 i x
  have hCompare :
      metricDelta ρₜ Gₜ (fun j => (a j).val) =ᵐ[μ] metricDelta ρ' G' (fun j => (a j).val) :=
    hDelta a₀ a₀ a₁ a₁ (fun _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
  constructor
  · intro h
    have hz := hZero.mp (congrArg Subtype.val h)
    exact ⟨hz.2, hCompare.symm.trans hz.1⟩
  · rintro ⟨hn₀, hd₀⟩
    exact Subtype.ext (hZero.mpr ⟨hCompare.trans hd₀, hn₀⟩)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_fixed_dilation_has_its_chosen_uniform_energy_margin :
    ExpectedActualFixedDilationHasItsChosenUniformEnergyMargin := by
  intro U g ρ hU hCU hg hρ hGeometry hClose C δ hC hδ
  obtain ⟨m, _, hm, _, hBounds, _⟩ :=
    OriginalUnitBallDensityPreservesItsActualCriticalLpSlots.the_same_unit_ball_density_preserves_its_actual_critical_lp_slots.{0}
      ρ hρ (fun x hx => (hGeometry x hx).2.1)
  have hMin : ∀ x ∈ ClosedBall, m ≤ ρ x := fun x hx => (hBounds x hx).1
  let K : ℝ := 2 * m⁻¹ ^ (1 / 2 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hCK : 0 < C * K := mul_pos hC hK
  let ε : ℝ := δ / (C * K)
  have hε : 0 < ε := div_pos hδ hCK
  have hScale : C * (K * ε) = δ := by
    rw [← mul_assoc]
    dsimp [ε]
    field_simp
  have hInv := inverse_entries_continuous_on_closed_ball g hg fun x hx => (hGeometry x hx).1
  have hgU (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => g x i j) U := (hg i j).contDiffOn
  have hGeom (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ ρ x = Real.sqrt (g x).det := ⟨(hGeometry x hx).1, (hGeometry x hx).2.2⟩
  refine ⟨ε, hε, ?_⟩
  intro A hA hεEnergy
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

end KnotHolonomy.ProofExecution20261113.OriginalDilationCoulombRowsKeepTheirActualEnergyMargin
