import KnotHolonomy.ProofExecution20261113.OriginalDilationCoulombRowsKeepTheirActualEnergyMargin

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (Value TraceJet SameTraceGraph)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Radius readsCurvature)
open OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain (Curvature)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalBallCurvatureEnergy)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows curvatureRow actualAd)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualSmallEnergyCoulombBranchUniformBounds : Prop :=
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ η : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X tr ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X ∧ sameTraceRead tr₂ tr I ∧
    0 < A₂ ∧ 0 < A₃ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₁₂ ∧ 0 < η ∧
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
      ∀ δ : ℝ, 0 < δ → δ ≤ η →
        ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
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


open OriginalDilationCoulombRowsKeepTheirActualEnergyMargin
  (the_same_signed_dilation_zero_has_its_actual_physical_coulomb_rows
   the_same_fixed_dilation_has_its_chosen_uniform_energy_margin)
open OriginalNormalZeroCoulombGainUsesTheActualGaugeCurvature
  (the_same_actual_gauge_curvature_supplies_the_small_branch_gain)
open OriginalBallMetricChoicesShareTheirActualFirstRows
  (the_same_actual_ball_metric_choices_share_their_first_rows_and_delta)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet values)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (metricConormal)

open private dilation_maps_unitClosed from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

set_option Elab.async false
set_option maxRecDepth 8192

private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := (volume : Measure E4))).ne

private abbrev volumeFactor : ℝ := (μ univ ^ (1 / 12 : ℝ)).toReal

private lemma norm_three_from_four {W : Type*} [NormedAddCommGroup W]
    (p : Lp W 4 μ) (q : Lp W 3 μ)
    (h : (fun x : E4 => p x) =ᵐ[μ] fun x => q x) :
    ‖q‖ ≤ ‖p‖ * volumeFactor := by
  have hVol : μ univ ^ (1 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hExp : 1 / (3 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 / 12 : ℝ) := by norm_num
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (3 : ℝ≥0∞) ≤ 4)
    (Lp.aestronglyMeasurable p)
  rw [hExp, eLpNorm_congr_ae h] at hh
  simpa only [Lp.norm_def, ENNReal.toReal_mul] using
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top p) hVol) hh)

private lemma norm_values_from_four
    (j₃ : FieldJet 3) (a₄ : Fin 4 → Lp V 4 μ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hCap : ‖a₄‖ ≤ δ)
    (hRead : ∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => values j₃ j x) :
    ‖values j₃‖ ≤ volumeFactor * δ := by
  have hFactor : 0 ≤ volumeFactor := ENNReal.toReal_nonneg
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hFactor hδ)).2
  intro j
  calc
    _ ≤ ‖a₄ j‖ * volumeFactor := norm_three_from_four (a₄ j) (values j₃ j) (hRead j)
    _ ≤ δ * volumeFactor :=
      mul_le_mul_of_nonneg_right ((norm_le_pi_norm a₄ j).trans hCap) hFactor
    _ = _ := mul_comm _ _

private lemma norm_forget_submodule {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Submodule ℝ W} (a : Fin 4 → X) :
    ‖a‖ = ‖fun j => (a j).val‖ := by
  let u : Fin 4 → W := fun j => (a j).val
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
    intro j
    exact norm_le_pi_norm u j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro j
    exact norm_le_pi_norm a j

private lemma derivative_after_dilation {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : Radius) (x v : E4) :
    fderiv ℝ (fun y => f (t.val • y)) x v =
      t.val * fderiv ℝ f (t.val • x) v := by
  let D : E4 →L[ℝ] E4 := t.val • ContinuousLinearMap.id ℝ E4
  have hD : DifferentiableAt ℝ f (t.val • x) := (hf.differentiable (by norm_num)).differentiableAt
  have h : HasFDerivAt (fun y => f (t.val • y)) ((fderiv ℝ f (t.val • x)).comp D) x :=
    hD.hasFDerivAt.comp x D.hasFDerivAt
  rw [h.fderiv]
  simp only [D, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

private lemma first_rows_near_on_dilation
    (G G' : MetricField) (t : Radius) (η₀ η₁ : ℝ)
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hValue : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀)
    (hDerivative : ∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
      |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁)
    (hG : EqOn (fun x => G (t.val • x)) G' ClosedBall)
    (hDeriv : ∀ i j : Fin 4, EqOn (fderiv ℝ (fun x => G (t.val • x) i j))
      (fderiv ℝ (fun x => G' x i j)) ClosedBall) :
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G' x - 1) i j| ≤ η₀) ∧
    (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
      |fderiv ℝ (fun y => G' y i j) x (S4StereographicMetric.basis k)| ≤ η₁) := by
  constructor
  · intro x hx i j
    have hgx : G (t.val • x) = G' x := hG hx
    rw [← hgx]
    exact hValue _ (dilation_maps_unitClosed t.property hx) i j
  · intro x hx i j k
    have he := hDeriv i j hx
    rw [← he, derivative_after_dilation (hSmooth i j), abs_mul, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans
      (hDerivative _ (dilation_maps_unitClosed t.property hx) i j k)

private lemma curvature_dilation_read {p : ℝ≥0∞}
    (A : Fin 4 → E4 → V) (t : Radius) (F : Curvature p) (hF : readsCurvature A t F) :
    ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
      curvatureRow (fun k => dilatedConnection t A k x) (fun k l => direction (dilatedConnection t A l) k x) i j := by
  intro i j
  exact hF i j

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_small_energy_coulomb_branch_has_its_actual_uniform_bounds :
    ExpectedActualSmallEnergyCoulombBranchUniformBounds := by
  obtain ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, _, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, _, hBranch⟩ :=
    the_same_actual_gauge_curvature_supplies_the_small_branch_gain
  refine ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, C₁₂, η, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, ?_⟩
  intro Tr defect g G ρ n R η₀ η₁ hTr hCoeff hRows hg hPos hInv hη₀ hη₁ hSmall₂ hSmall₃
    hNear hDeriv δ hδ hδη
  let B : ℝ := 96 * (1 + C₄) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hGeometry (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det :=
    ⟨hPos x hx, (hCoeff.2.2.1 x hx).1, (hCoeff.2.2.1 x hx).2.1⟩
  obtain ⟨ε, hε, hEnergy⟩ :=
    the_same_fixed_dilation_has_its_chosen_uniform_energy_margin Set.univ g ρ isOpen_univ
      (subset_univ _) hg hCoeff.1 hGeometry hInv B δ hB hδ
  refine ⟨ε, hε, ?_⟩
  intro A hA hSmallEnergy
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

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombBranchHasItsActualUniformBounds
