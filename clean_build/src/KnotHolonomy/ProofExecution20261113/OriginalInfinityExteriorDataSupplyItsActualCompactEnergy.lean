import KnotHolonomy.ProofExecution20261113.OriginalInfinityComparisonGaugeHasItsActualWeakRow
import KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorHasItsActualDilatedGaugeRows
import KnotHolonomy.ProofExecution20261113.OriginalExteriorCoulombGaugeHasItsActualL2Rows
import KnotHolonomy.ProofExecution20261113.OriginalExteriorInputsSupplyItsActualCompactH1Bounds
import KnotHolonomy.ProofExecution20261113.OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorDataSupplyItsActualCompactEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalCurvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (MatrixThirdJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalFilledInfinityCurvatureHasItsActualWeakTests (pointwiseJetCurvature)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows matrixRead)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedWholeB2590 : Prop :=
  ∀ (R CG : ℝ) (scale cut : ℕ → ℝ) (sC : ℕ → ℕ)
    (Ainv : Fin 4 → E4 → V) (Finv : E4 → Fin 4 → Fin 4 → V)
    (U outside : ℕ → E4 → SU2) (outer soft : ℕ → Fin 4 → E4 → V)
    (softF : ℕ → E4 → Fin 4 → Fin 4 → V) (v : ℕ → MatrixThirdJet)
    (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
    (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (energy : ℕ → ℝ) (energyLim : ℝ)
    (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ) (Freg : E4 → Fin 4 → Fin 4 → V),
    let Pout := {x : E4 | x ≠ 0}
    let Wreg := Metric.ball (0 : E4) (1 / 8)
    let μreg := (volume : Measure E4).restrict Wreg
    let normA := fun n => dilatedConnection R (soft n)
    let baseCurv := fun x i j => R ^ 2 • Finv (R • x) i j
    0 < R → 0 ≤ CG → StrictMono sC → (∀ n, 0 < scale (sC n)) →
    Tendsto cut atTop (𝓝 0) →
    (∀ i, ContinuousOn (Ainv i) Pout) →
    (∀ i j, ContinuousOn (fun x => Finv x i j) Pout) →
    (∀ i j, ContinuousOn (fun x => Freg x i j) Wreg) →
    (∀ n, ContDiffOn ℝ ∞ (fun x : E4 => (outside (sC n) x : Matrix2)) Pout) →
    (∀ n i x, x ≠ 0 →
      direction (fun y => (outside (sC n) y : Matrix2)) i x =
        overlapRelativeRow (fun y => (outside (sC n) y : Matrix2)) (outer (sC n))
          (fun j y => scale (sC n) • Ainv j (scale (sC n) • y)) i x) →
    (∀ᶠ n in atTop, ∀ x : E4, 3 * cut (sC n) < ‖x‖ →
      (∀ i, soft (sC n) i x = (scale (sC n))⁻¹ • outer (sC n) i ((scale (sC n))⁻¹ • x)) ∧
      ∀ i j, softF (sC n) x i j =
        actualAd (outside (sC n) ((scale (sC n))⁻¹ • x)) (Finv x i j)) →
    (∀ n i j x, originalCurvature (normA (sC n)) i j x = R ^ 2 • softF (sC n) (R • x) i j) →
    (∀ n, weakJet (v (sC n)) ∧ Measurable (U (sC n)) ∧
      ((fun x : E4 => (v (sC n)).1 x) =ᵐ[μ] fun x => (U (sC n) x : Matrix2)) ∧
      (∀ᵐ x ∂μ, actualGaugeRows (U (sC n) x)
        (fun i => normA (sC n) i x) (fun k i => direction (normA (sC n) i) k x)
        (fun i => (v (sC n)).2.1 i x) (fun k i => (v (sC n)).2.2 i k x)
        (fun i => (a (sC n) i).val.1 x) (fun k i => (a (sC n) i).val.2 k x)) ∧
      (∀ᵐ x ∂μ, ∀ i j, pointwiseJetCurvature (fun k => (a (sC n) k).val) i j x =
        actualAd (U (sC n) x) (originalCurvature (normA (sC n)) i j x))) →
    Tendsto energy atTop (𝓝 energyLim) →
    (∀ᶠ n in atTop, ‖(fun i => (P₃₂ (a (sC n) i)).val)‖ + ‖a₄ (sC n)‖ ≤ CG * Real.sqrt (energy (sC n))) →
    (∀ (z : X₃), ((fun x : E4 => (P₃₂ z).val.1 x) =ᵐ[μ] fun x => z.val.1 x) ∧
      ∀ i, (fun x : E4 => (P₃₂ z).val.2 i x) =ᵐ[μ] fun x => z.val.2 i x) →
    (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] fun x => (w i).val.1 x) →
    (∀ i, Tendsto (fun n => eLpNorm
      (fun x => (a (sC n) i).val.1 x - (w i).val.1 x) 3 μ) atTop (𝓝 0)) →
    (∀ l k (L : Lp V 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => L ((P₃₂ (a (sC n) k)).val.2 l)) atTop (𝓝 (L ((w k).val.2 l)))) →
    (∀ᵐ x ∂μreg, ∀ i j, Freg x i j = pointwiseJetCurvature (fun k => (w k).val) i j x) →
    ∀ (δ : ℝ) (K : Set E4) (χ : E4 → ℝ), 0 < δ →
      IsCompact K → K ⊆ Wreg → K ⊆ {x : E4 | δ < ‖x‖} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ball ∩ {x : E4 | δ < ‖x‖} → (∀ x ∈ K, χ x = 1) →
      let ν := (volume : Measure E4).restrict K
      ((fun x => coordinateTwoSquare (Freg x)) =ᵐ[ν] fun x => coordinateTwoSquare (baseCurv x)) ∧
      Integrable (fun x => coordinateTwoSquare (Freg x)) ν ∧
      ∀ S : Set E4, (∫ x in S, coordinateTwoSquare (Freg x) ∂ν) =
        ∫ x in S, coordinateTwoSquare (baseCurv x) ∂ν

open private actualAd_mul from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

private theorem compact_regular_memLp_two {K : Set E4} {F : E4 → V}
    (hK : IsCompact K) (hF : ContinuousOn F K) :
    MemLp F 2 ((volume : Measure E4).restrict K) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  exact MemLp.of_bound (hF.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet) B
    ((ae_restrict_mem hK.isClosed.measurableSet).mono hB)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem the_same_infinity_exterior_data_supply_actual_compact_energy : ExpectedWholeB2590 := by
  intro R CG scale cut sC Ainv Finv U outside outer soft softF v X₂ X₃ P₃₂
    a a₄ energy energyLim w w₄ Freg Pout Wreg μreg normA baseCurv
    hR hCG hsC hScale hCut hAinv hFinv hFreg hOutsideSmooth hOutsideRows
    hSoft hCurvature hData hEnergy hBound hRead hW₄ hStrong hWeak hReg
    δ K χ hδ hK hKW hKδ hχ hχc hχSupp hχOne ν
  have hCutAlong : Tendsto (fun n => cut (sC n)) atTop (𝓝 0) :=
    hCut.comp hsC.tendsto_atTop
  have hEnergyAlong : Tendsto (fun n => energy (sC n)) atTop (𝓝 energyLim) :=
    hEnergy.comp hsC.tendsto_atTop
  let H (m : ℕ) (x : E4) : SU2 := outside (sC m) ((scale (sC m))⁻¹ • (R • x))
  let raw := dilatedConnection R Ainv
  let Wδ : Set E4 := {x | δ < ‖x‖}
  have hOutside :
      ∀ᶠ m : ℕ in atTop, ContDiffOn ℝ ∞ (fun x => (H m x : Matrix2)) Wδ ∧
        (∀ i x, x ∈ Wδ → direction (fun y => (H m y : Matrix2)) i x =
          (H m x : Matrix2) * matrixRead (raw i x) -
            matrixRead (normA (sC m) i x) * (H m x : Matrix2)) ∧
        ∀ i j x, x ∈ Wδ →
          originalCurvature (normA (sC m)) i j x = actualAd (H m x) (baseCurv x i j) :=
    OriginalInfinityExteriorHasItsActualDilatedGaugeRows.the_same_infinity_exterior_has_its_actual_dilated_gauge_rows
      R (fun n => scale (sC n)) (fun n => cut (sC n)) id Ainv Finv
      (fun n => outside (sC n)) (fun n => outer (sC n)) (fun n => soft (sC n))
      (fun n => softF (sC n)) hR strictMono_id hScale hCutAlong hOutsideSmooth hOutsideRows
      hSoft hCurvature δ hδ
  have hBoundAndMeas : ∀ᶠ n : ℕ in atTop, Measurable (U (sC n)) ∧
      ‖(fun i => (P₃₂ (a (sC n) i)).val)‖ + ‖a₄ (sC n)‖ ≤
        CG * Real.sqrt (energy (sC n)) := by
    filter_upwards [hBound] with n hn
    exact ⟨(hData n).2.1, hn⟩
  obtain ⟨hRawLp, hBaseLp, N₀, M, _, hMeasTail, hBoundTail⟩ :=
    OriginalExteriorInputsSupplyItsActualCompactH1Bounds.the_same_exterior_inputs_supply_its_actual_compact_h1_bounds
      R CG (fun n => scale (sC n)) id (fun n => U (sC n)) (fun n => outside (sC n))
      Ainv Finv X₂ X₃ P₃₂ (fun n => a (sC n)) (fun n => a₄ (sC n))
      (fun n => energy (sC n)) energyLim hR hCG hScale strictMono_id
      (fun n => (hOutsideSmooth n).continuousOn) hAinv hFinv hEnergyAlong hBoundAndMeas
  obtain ⟨N₁, hOutsideTail⟩ := eventually_atTop.1 hOutside
  let N := max N₀ N₁
  let g (n : ℕ) (x : E4) : SU2 := U (sC (n + N)) x * H (n + N) x
  let A₂ (n : ℕ) (i : Fin 4) : Lp V 2 μ := (P₃₂ (a (sC (n + N)) i)).val.1
  have hShift (n : ℕ) : n + (N - N₀) + N₀ = n + N := by
    rw [Nat.add_assoc, Nat.sub_add_cancel (le_max_left N₀ N₁)]
  have hLate (n : ℕ) : N₁ ≤ n + N :=
    (le_max_right N₀ N₁).trans (by omega)
  have hMeas (n : ℕ) : AEMeasurable (g n) μ := by
    have h := hMeasTail (n + (N - N₀))
    change Measurable (fun x : E4 => U (sC (n + (N - N₀) + N₀)) x *
      H (n + (N - N₀) + N₀) x) at h
    rw [hShift n] at h
    exact h.aemeasurable
  have hA₂ (n : ℕ) (i : Fin 4) : ‖A₂ n i‖ ≤ M := by
    have h := hBoundTail (n + (N - N₀)) i
    change ‖(P₃₂ (a (sC (n + (N - N₀) + N₀)) i)).val.1‖ ≤ M at h
    rw [hShift n] at h
    exact h
  have hδOut : Wδ ⊆ Pout := fun _ hx => norm_pos_iff.mp (hδ.trans hx)
  have hχOut : tsupport χ ⊆ Pout := hχSupp.trans (inter_subset_right.trans hδOut)
  let W := Ball ∩ Wδ
  have hW : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  let cutG (n : ℕ) (x : E4) : Matrix2 := χ x • (g n x : Matrix2)
  let D (n : ℕ) (i : Fin 4) (x : E4) : Matrix2 :=
    direction χ i x • (g n x : Matrix2) +
      χ x • ((g n x : Matrix2) * matrixRead (raw i x) - matrixRead (A₂ n i x) * (g n x : Matrix2))
  have hWeakG (n : ℕ) (i : Fin 4) (φ : E4 → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ Ball) :
      (∫ x, φ x • D n i x ∂μ) = -(∫ x, direction φ i x • cutG n x ∂μ) := by
    obtain ⟨hv, _, hVU, hActual, _⟩ := hData (n + N)
    obtain ⟨G, hGWeak, _, hGU, _, _, hReverse⟩ :=
      OriginalExteriorCoulombGaugeHasItsActualL2Rows.the_same_exterior_coulomb_gauge_has_its_actual_l2_rows
        (v (sC (n + N))) (U (sC (n + N))) (normA (sC (n + N)))
        (fun k x => (a (sC (n + N)) k).val.1 x)
        (fun k l x => direction (normA (sC (n + N)) l) k x)
        (fun k l x => (a (sC (n + N)) l).val.2 k x) hv hVU hActual
    have hValueRead : ∀ᵐ x ∂μ, ∀ k : Fin 4, A₂ n k x = (a (sC (n + N)) k).val.1 x :=
      ae_all_iff.mpr fun k => (hRead (a (sC (n + N)) k)).1
    have hUrow : ∀ᵐ x ∂μ, ∀ k, G.2.1 k x =
        (U (sC (n + N)) x : Matrix2) * matrixRead (normA (sC (n + N)) k x) -
          matrixRead (A₂ n k x) * (U (sC (n + N)) x : Matrix2) := by
      filter_upwards [hReverse, hValueRead] with x hx he
      intro k
      rw [he k]
      exact hx.1 k
    have hH := hOutsideTail (n + N) (hLate n)
    have hComp :=
      OriginalInfinityComparisonGaugeHasItsActualWeakRow.the_same_infinity_comparison_gauge_has_its_actual_weak_row
        W χ G (U (sC (n + N))) (H (n + N)) raw (normA (sC (n + N)))
        (fun k x => A₂ n k x) hW inter_subset_left hχ hχc hχSupp hGWeak hGU
        (hH.1.mono inter_subset_right) hUrow (fun k x hx => hH.2.1 k x hx.2)
        i φ hφ hφc hφB
    exact hComp.2.2
  have hKBall : K ⊆ Ball := hKW.trans (Metric.ball_subset_ball (by norm_num))
  have hνμ : ν ≤ μ := Measure.restrict_mono hKBall le_rfl
  have hCurvLp (i j : Fin 4) : MemLp (fun x => baseCurv x i j) 2 ν ∧
      MemLp (fun x => Freg x i j) 2 ν :=
    ⟨hBaseLp K hK (hKδ.trans hδOut) i j, compact_regular_memLp_two hK ((hFreg i j).mono hKW)⟩
  have hCov (n : ℕ) : ∀ᵐ x ∂ν, ∀ i j,
      pointwiseJetCurvature (fun k => (a (sC (n + N)) k).val) i j x =
        actualAd (g n x) (baseCurv x i j) := by
    filter_upwards [ae_mono hνμ (hData (n + N)).2.2.2.2,
      ae_restrict_mem (μ := (volume : Measure E4)) hK.isClosed.measurableSet] with x hx hxK
    intro i j
    rw [hx i j, (hOutsideTail (n + N) (hLate n)).2.2 i j x (hKδ hxK)]
    exact (actualAd_mul (U (sC (n + N)) x) (H (n + N) x) (baseCurv x i j)).symm
  obtain ⟨_, _, _, _, _, hEqual⟩ :=
    OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy.the_same_compact_infinity_patch_identifies_its_actual_filled_energy
      K χ X₂ X₃ P₃₂ a sC N w w₄ g raw baseCurv Freg M
      hK hKW hχOne hχ hχc (hχSupp.trans inter_subset_left) hMeas
      (hRawLp χ hχ hχc hχOut) hA₂ hWeakG (fun z i => (hRead z).2 i)
      hW₄ hStrong hWeak hReg hCurvLp hCov
  exact hEqual

end KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorDataSupplyItsActualCompactEnergy
