import KnotHolonomy.ProofExecution20261113.OriginalInfinityCoulombCurvatureKeepsItsActualWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def pointwiseJetCurvature {p : ℝ≥0∞} (a : Fin 4 → Jet p) (i j : Fin 4) (x : E4) : V :=
  curvatureRow (fun k => (a k).1 x) (fun l k => (a k).2 l x) i j

def ExpectedWholeB2580 : Prop :=
  ∀ (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
    (a : ℕ → Fin 4 → X₃) (sC : ℕ → ℕ) (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ)
    (Freg : Fin 4 → Fin 4 → E4 → V),
    (∀ (z : X₃) i, (fun x : E4 => (P₃₂ z).val.2 i x) =ᵐ[μ] fun x => z.val.2 i x) →
    (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] fun x => (w i).val.1 x) →
    (∀ i, Tendsto (fun n => eLpNorm
      (fun x => (a (sC n) i).val.1 x - (w i).val.1 x) 3 μ) atTop (𝓝 0)) →
    (∀ l k (L : Lp V 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => L ((P₃₂ (a (sC n) k)).val.2 l)) atTop (𝓝 (L ((w k).val.2 l)))) →
    let Wreg := Metric.ball (0 : E4) (1 / 8)
    let μreg := (volume : Measure E4).restrict Wreg
    (∀ᵐ x ∂μreg, ∀ i j, Freg i j x = pointwiseJetCurvature (fun k => (w k).val) i j x) →
    ∀ (S : Set E4), MeasurableSet S → S ⊆ Wreg →
    ∀ (i j : Fin 4) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ),
      MemLp ψ ⊤ μ →
      Tendsto (fun n => ∫ x in S, ψ x *
        L (pointwiseJetCurvature (fun k => (a (sC n) k).val) i j x) ∂(volume : Measure E4))
        atTop (𝓝 (∫ x in S, ψ x * L (Freg i j x) ∂(volume : Measure E4)))

end KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalInfinityCoulombCurvatureKeepsItsActualWeakTests (Values Jets sameCurvature)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem restrict_curvature_test (S : Set E4) (hS : MeasurableSet S)
    (hμS : μ.restrict S = (volume : Measure E4).restrict S)
    (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ) {F G : E4 → V}
    (hFG : F =ᵐ[μ.restrict S] G) :
    (∫ x, S.indicator ψ x * L (F x) ∂μ) =
      ∫ x in S, ψ x * L (G x) ∂(volume : Measure E4) := by
  rw [← hμS]
  calc
    (∫ x, S.indicator ψ x * L (F x) ∂μ) =
        ∫ x, S.indicator (fun x => ψ x * L (F x)) x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ S <;> simp [hx]
    _ = ∫ x in S, ψ x * L (F x) ∂μ := integral_indicator hS
    _ = ∫ x in S, ψ x * L (G x) ∂μ :=
      integral_congr_ae (hFG.mono fun x hx => congrArg (fun z : V => ψ x * L z) hx)

set_option maxHeartbeats 1200000 in
theorem the_same_filled_infinity_curvature_has_its_actual_weak_tests :
    ExpectedWholeB2580 := by
  intro X₂ X₃ P₃₂ a sC w w₄ Freg hDeriv hW₄ hStrong hWeak Wreg μreg hReg
    S hS hSW i j ψ L hψ
  let _ : IsFiniteMeasure μ := by
    constructor
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top
  let seq (n : ℕ) : Values := fun k => (a (sC n) k).val.1
  have hMem₃ (k : Fin 4) : MemLp (fun x : E4 => w₄ k x) 3 μ :=
    (Lp.memLp (w₄ k)).mono_exponent (by norm_num)
  let A : Values := fun k => (hMem₃ k).toLp (fun x => w₄ k x)
  let D (n : ℕ) : Jets := fun l k => (P₃₂ (a (sC n) k)).val.2 l
  let J : Jets := fun l k => (w k).val.2 l
  have hA (k : Fin 4) : (fun x : E4 => A k x) =ᵐ[μ] fun x => (w k).val.1 x :=
    (hMem₃ k).coeFn_toLp.trans (hW₄ k)
  have hVal (k : Fin 4) : Tendsto (fun n => seq n k) atTop (𝓝 (A k)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => seq n k) (A k)).2
    have hNorm (n : ℕ) :
        eLpNorm (fun x => (a (sC n) k).val.1 x - (w k).val.1 x) 3 μ =
          eLpNorm ((⇑(seq n k)) - (⇑(A k))) 3 μ :=
      eLpNorm_congr_ae ((hA k).mono fun x hx => by
        change (a (sC n) k).val.1 x - (w k).val.1 x =
          (a (sC n) k).val.1 x - A k x
        exact congrArg (fun z : V => (a (sC n) k).val.1 x - z) hx.symm)
    exact Tendsto.congr hNorm (hStrong k)
  have hTest :=
    OriginalInfinityCoulombCurvatureKeepsItsActualWeakTests.the_same_infinity_coulomb_curvature_keeps_its_actual_weak_tests
      seq A D J hVal hWeak i j (S.indicator ψ) L (hψ.indicator hS)
  have hSeq (n : ℕ) :
      sameCurvature (seq n) (D n) i j =ᵐ[μ]
        pointwiseJetCurvature (fun k => (a (sC n) k).val) i j := by
    filter_upwards [hDeriv (a (sC n) j) i, hDeriv (a (sC n) i) j] with x hᵢⱼ hⱼᵢ
    simp only [sameCurvature, pointwiseJetCurvature, curvatureRow, seq, D, hᵢⱼ, hⱼᵢ]
  have hLimit :
      sameCurvature A J i j =ᵐ[μ] pointwiseJetCurvature (fun k => (w k).val) i j := by
    filter_upwards [hA i, hA j] with x hi hj
    simp only [sameCurvature, pointwiseJetCurvature, curvatureRow, J, hi, hj]
  have hWBall : Wreg ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hμS : μ.restrict S = (volume : Measure E4).restrict S :=
    Measure.restrict_restrict_of_subset (hSW.trans hWBall)
  have hμRegS : μreg.restrict S = (volume : Measure E4).restrict S :=
    Measure.restrict_restrict_of_subset hSW
  have hRegS : pointwiseJetCurvature (fun k => (w k).val) i j =ᵐ[μ.restrict S] Freg i j := by
    rw [hμS, ← hμRegS]
    exact ae_restrict_of_ae (s := S) (hReg.mono fun _ hx => (hx i j).symm)
  have hLimitReg : sameCurvature A J i j =ᵐ[μ.restrict S] Freg i j :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (s := S) hLimit) hRegS
  have hLimitTest := restrict_curvature_test S hS hμS ψ L hLimitReg
  rw [hLimitTest] at hTest
  exact Tendsto.congr (fun n =>
    restrict_curvature_test S hS hμS ψ L (ae_restrict_of_ae (hSeq n))) hTest

end KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests

