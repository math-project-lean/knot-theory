import KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombKeepsItsActualWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityCoulombCurvatureKeepsItsActualWeakTests

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Values := Fin 4 → Lp V 3 μ
abbrev Jets := Fin 4 → Fin 4 → Lp V 2 μ

def sameCurvature (a : Values) (D : Jets) (i j : Fin 4) (x : E4) : V :=
  curvatureRow (fun k => a k x) (fun l k => D l k x) i j

def ExpectedWholeB2579 : Prop :=
  ∀ (a : ℕ → Values) (A : Values) (D : ℕ → Jets) (J : Jets),
    (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i))) →
    (∀ i j (L : Lp V 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => L (D n i j)) atTop (𝓝 (L (J i j)))) →
    ∀ (i j : Fin 4) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ),
      MemLp ψ ⊤ μ →
      Tendsto (fun n => ∫ x, ψ x * L (sameCurvature (a n) (D n) i j x) ∂μ)
        atTop (𝓝 (∫ x, ψ x * L (sameCurvature A J i j x) ∂μ))

open private ae_bound_of_memLp_top bracket_integrable_and_bound from
  KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombKeepsItsActualWeakEquation

set_option maxHeartbeats 600000 in
theorem the_same_infinity_coulomb_curvature_keeps_its_actual_weak_tests :
    ExpectedWholeB2579 := by
  intro a A D J hA hJ i j ψ L hψ
  let : IsFiniteMeasure μ := ⟨by
    rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hψ₂ : MemLp ψ 2 μ := hψ.mono_exponent le_top
  obtain ⟨F, hF⟩ :=
    OriginalFilledForcingHasItsActualBoundedWeakLimit.the_actual_l2_test_is_its_exact_continuous_linear_functional.{0}
      V ψ L hψ₂
  have hDerivative (k l : Fin 4) :
      Tendsto (fun n => ∫ x, ψ x * L (D n k l x) ∂μ) atTop
        (𝓝 (∫ x, ψ x * L (J k l x) ∂μ)) := by
    simpa only [hF] using hJ k l F
  let B : V →L[ℝ] V →L[ℝ] V :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket
  let test (b : Lp V 3 μ × Lp V 3 μ) : ℝ :=
    ∫ x, ψ x * L (B (b.1 x) (b.2 x)) ∂μ
  have hCont : Continuous test :=
    OriginalFilledCoulombKeepsItsActualWeakEquation.the_actual_mixed_physical_bracket_tests_are_continuous
      B ψ L hψ
  have hPair : Tendsto (fun n => (a n i, a n j)) atTop (𝓝 (A i, A j)) :=
    (hA i).prodMk_nhds (hA j)
  have hBracket : Tendsto (fun n => test (a n i, a n j)) atTop (𝓝 (test (A i, A j))) :=
    (hCont.tendsto (A i, A j)).comp hPair
  have hTestIntegrable (d : Lp V 2 μ) : Integrable (fun x => ψ x * L (d x)) μ := by
    have hLd : MemLp (fun x => L (d x)) 2 μ :=
      L.comp_memLp d
    exact hψ₂.integrable_mul hLd
  obtain ⟨M, hM, hBound⟩ := ae_bound_of_memLp_top hψ
  have hSplit (b : Values) (K : Jets) :
      (∫ x, ψ x * L (sameCurvature b K i j x) ∂μ) =
        (∫ x, ψ x * L (K i j x) ∂μ) - (∫ x, ψ x * L (K j i x) ∂μ) +
          ∫ x, ψ x * L (B (b i x) (b j x)) ∂μ := by
    let left (x : E4) : ℝ := ψ x * L (K i j x)
    let right (x : E4) : ℝ := ψ x * L (K j i x)
    let quadratic (x : E4) : ℝ := ψ x * L (B (b i x) (b j x))
    have hIJ : Integrable left μ := hTestIntegrable (K i j)
    have hJI : Integrable right μ := hTestIntegrable (K j i)
    have hQuadratic : Integrable quadratic μ :=
      (bracket_integrable_and_bound B ψ L hψ hM hBound (b i) (b j)).1
    change (∫ x, ψ x * L (sameCurvature b K i j x) ∂μ) =
      (∫ x, left x ∂μ) - (∫ x, right x ∂μ) + ∫ x, quadratic x ∂μ
    calc
      _ = ∫ x, (left - right + quadratic) x ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp only [sameCurvature, curvatureRow, B, Pi.sub_apply, Pi.add_apply,
          left, right, quadratic, map_add, map_sub, mul_add, mul_sub]
      _ = (∫ x, (left - right) x ∂μ) + ∫ x, quadratic x ∂μ :=
        integral_add (hIJ.sub hJI) hQuadratic
      _ = _ := congrArg (fun z : ℝ => z + ∫ x, quadratic x ∂μ) (integral_sub hIJ hJI)
  have hLimit := ((hDerivative i j).sub (hDerivative j i)).add hBracket
  rw [← hSplit A J] at hLimit
  exact hLimit.congr' (Eventually.of_forall fun n => (hSplit (a n) (D n)).symm)

end KnotHolonomy.ProofExecution20261113.OriginalInfinityCoulombCurvatureKeepsItsActualWeakTests
