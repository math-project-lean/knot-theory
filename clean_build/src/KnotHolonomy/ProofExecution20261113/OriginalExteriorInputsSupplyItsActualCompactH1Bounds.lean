import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalExteriorInputsSupplyItsActualCompactH1Bounds

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedWholeB2588 : Prop :=
  ∀ (R CG : ℝ) (scale : ℕ → ℝ) (sC : ℕ → ℕ)
    (U outside : ℕ → E4 → SU2) (Ainv : Fin 4 → E4 → V) (Finv : E4 → Fin 4 → Fin 4 → V)
    (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
    (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (energy : ℕ → ℝ) (energyLim : ℝ),
    0 < R → 0 ≤ CG → (∀ n, 0 < scale n) → StrictMono sC →
    (∀ n, ContinuousOn (fun x : E4 => (outside n x : Matrix2)) {x | x ≠ 0}) →
    (∀ i, ContinuousOn (Ainv i) {x | x ≠ 0}) →
    (∀ i j, ContinuousOn (fun x => Finv x i j) {x | x ≠ 0}) →
    Tendsto energy atTop (𝓝 energyLim) →
    (∀ᶠ n in atTop, Measurable (U n) ∧
      ‖(fun i => (P₃₂ (a n i)).val)‖ + ‖a₄ n‖ ≤ CG * Real.sqrt (energy n)) →
    let raw := dilatedConnection R Ainv
    let baseCurvature := fun i j x => R ^ 2 • Finv (R • x) i j
    let A₂ := fun n i => (P₃₂ (a n i)).val.1
    let compare := fun n x => U n x * outside n ((scale n)⁻¹ • (R • x))
    (∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ {x | x ≠ 0} →
      ∀ i, MemLp (fun x => χ x • raw i x) 2 μ) ∧
    (∀ C : Set E4, IsCompact C → C ⊆ {x | x ≠ 0} →
      ∀ i j, MemLp (baseCurvature i j) 2 ((volume : Measure E4).restrict C)) ∧
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧
      (∀ n, Measurable (compare (sC (n + N)))) ∧
      ∀ n i, ‖A₂ (sC (n + N)) i‖ ≤ M

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem punctured_dilation_continuousOn (R : ℝ) (hR : R ≠ 0) {f : E4 → V}
    (hf : ContinuousOn f {x | x ≠ 0}) (c : ℝ) :
    ContinuousOn (fun x : E4 => c • f (R • x)) {x | x ≠ 0} := by
  have hScale : Continuous (fun x : E4 => R • x) := continuous_id.const_smul R
  exact (hf.comp hScale.continuousOn (fun _ hx => smul_ne_zero hR hx)).const_smul c

private theorem cutoff_memLp {f : E4 → V} (hf : ContinuousOn f {x | x ≠ 0})
    {χ : E4 → ℝ} (hχ : Continuous χ) (hK : HasCompactSupport χ)
    (hSupport : tsupport χ ⊆ {x | x ≠ 0}) : MemLp (fun x => χ x • f x) 2 μ := by
  have hOpen : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
  have hCont : Continuous (fun x => χ x • f x) := continuous_of_tsupport fun x hx =>
    let hx' := hSupport (tsupport_smul_subset_left χ f hx)
    (hχ.continuousAt (x := x)).smul ((hf x hx').continuousAt (hOpen.mem_nhds hx'))
  let _ : IsFiniteMeasure μ := ⟨by
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  exact hCont.memLp_of_hasCompactSupport hK.smul_right

private theorem compact_restrict_memLp {f : E4 → V} {C : Set E4}
    (hC : IsCompact C) (hf : ContinuousOn f C) :
    MemLp f 2 ((volume : Measure E4).restrict C) := by
  have hMeas := hC.isClosed.measurableSet
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict C) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hC.measure_lt_top⟩
  obtain ⟨B, hBound⟩ := hC.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hC hMeas) B
    ((ae_restrict_mem hMeas).mono hBound)

private theorem exterior_gauge_measurable {G : E4 → SU2}
    (h : ContinuousOn (fun x => (G x : Matrix2)) {x | x ≠ 0}) : Measurable G := by
  have hCast : Topology.IsEmbedding (fun g : SU2 => (g : Matrix2)) :=
    Topology.IsEmbedding.subtypeVal
  have hSub : ContinuousOn G {x | x ≠ 0} :=
    hCast.continuousOn_iff.mpr h
  exact hSub.measurable_of_countable_compl (by
    simpa only [Set.compl_ofPred, not_not, Set.ofPred_eq_eq_singleton] using
      (Set.countable_singleton (0 : E4)))

theorem the_same_exterior_inputs_supply_its_actual_compact_h1_bounds : ExpectedWholeB2588 := by
  intro R CG scale sC U outside Ainv Finv X₂ X₃ P₃₂ a a₄ energy energyLim hR hCG _hScale hsC
    hOutside hAinv hFinv hEnergy hEventually raw baseCurvature A₂ compare
  have hRaw (i : Fin 4) : ContinuousOn (raw i) {x | x ≠ 0} := by
    change ContinuousOn (fun x => R • Ainv i (R • x)) {x | x ≠ 0}
    exact punctured_dilation_continuousOn R hR.ne' (hAinv i) R
  have hCurv (i j : Fin 4) : ContinuousOn (baseCurvature i j) {x | x ≠ 0} :=
    punctured_dilation_continuousOn R hR.ne' (hFinv i j) (R ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · intro χ hχ hK hSupport i
    exact cutoff_memLp (hRaw i) hχ.continuous hK hSupport
  · intro C hC hSubset i j
    exact compact_restrict_memLp hC ((hCurv i j).mono hSubset)
  have hCompare (m : ℕ) (hU : Measurable (U m)) : Measurable (compare m) := by
    have hMap : Continuous (fun x : E4 => (scale m)⁻¹ • (R • x)) :=
      (continuous_id.const_smul R).const_smul (scale m)⁻¹
    have hCast : Measurable (fun G : SU2 => (G : Matrix2)) := continuous_subtype_val.measurable
    have hLeft := hCast.comp hU
    have hRight := hCast.comp ((exterior_gauge_measurable (hOutside m)).comp hMap.measurable)
    have hProduct : Measurable (fun x : E4 => (U m x : Matrix2) *
        (outside m ((scale m)⁻¹ • (R • x)) : Matrix2)) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun k _ =>
        ((continuous_id.matrix_elem i k).measurable.comp hLeft).mul
          ((continuous_id.matrix_elem k j).measurable.comp hRight)
    exact hProduct.subtype_mk
  have hUpper : ∀ᶠ m in atTop, energy m < energyLim + 1 :=
    hEnergy.eventually_lt tendsto_const_nhds (lt_add_of_pos_right _ zero_lt_one)
  have hJoint : ∀ᶠ m in atTop, (Measurable (U m) ∧
      ‖(fun i => (P₃₂ (a m i)).val)‖ + ‖a₄ m‖ ≤ CG * Real.sqrt (energy m)) ∧
      energy m < energyLim + 1 := hEventually.and hUpper
  obtain ⟨N, hTail⟩ := eventually_atTop.1 (hsC.tendsto_atTop.eventually hJoint)
  let M := CG * Real.sqrt (energyLim + 1)
  have hM : 0 ≤ M := mul_nonneg hCG (Real.sqrt_nonneg _)
  refine ⟨N, M, hM, ?_, ?_⟩
  · intro n
    exact hCompare _ (hTail (n + N) (by omega)).1.1
  · intro n i
    let m := sC (n + N)
    have hm := hTail (n + N) (by omega)
    have hProj : ‖A₂ m i‖ ≤ ‖(fun j => (P₃₂ (a m j)).val)‖ :=
      (norm_fst_le ((P₃₂ (a m i)).val)).trans (norm_le_pi_norm (fun j => (P₃₂ (a m j)).val) i)
    calc
      ‖A₂ m i‖ ≤ ‖(fun j => (P₃₂ (a m j)).val)‖ := hProj
      _ ≤ ‖(fun j => (P₃₂ (a m j)).val)‖ + ‖a₄ m‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ CG * Real.sqrt (energy m) := hm.1.2
      _ ≤ M := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.2.le) hCG

end KnotHolonomy.ProofExecution20261113.OriginalExteriorInputsSupplyItsActualCompactH1Bounds
