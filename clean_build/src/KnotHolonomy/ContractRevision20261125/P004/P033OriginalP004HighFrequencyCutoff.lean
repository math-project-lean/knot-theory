import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03ScaledCutoff
import KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004CompactLowFrequency

namespace KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000



def originalP004HighFrequencyCutoff (d : ℕ) (R : ℝ) (ξ : NativeE d) : ℝ :=
  1 - scaledCoreCutoff d R ξ

private theorem complement_eq_native (d : ℕ) (R : ℝ) :
    (fun ξ : NativeE d => 1 - originalP004HighFrequencyCutoff d R ξ) =
      scaledCoreCutoff d R := by
  funext ξ
  unfold originalP004HighFrequencyCutoff
  ring

theorem originalP004HighFrequencyCutoff_profile (d : ℕ) (R : ℝ) (hR : 0 < R) :
    let χ := originalP004HighFrequencyCutoff d R
    ContDiff ℝ ∞ χ ∧
      (∀ ξ : NativeE d, χ (-ξ) = χ ξ) ∧
      (∀ ξ : NativeE d, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧
      (∀ ξ : NativeE d, ‖ξ‖ ≤ R → χ ξ = 0) ∧
      (∀ ξ : NativeE d, 2 * R ≤ ‖ξ‖ → χ ξ = 1) ∧
      tsupport (fun ξ : NativeE d => 1 - χ ξ) ⊆ Metric.closedBall 0 (2 * R) ∧
      HasCompactSupport (fun ξ : NativeE d => 1 - χ ξ) := by
  intro χ
  have hSmooth : ContDiff ℝ ∞ χ := by
    exact contDiff_const.sub (scaledCoreCutoff_contDiff d R)
  have hEven (ξ : NativeE d) : χ (-ξ) = χ ξ := by
    dsimp only [χ, originalP004HighFrequencyCutoff, scaledCoreCutoff]
    simp only [smul_neg, (fixedCoreCutoff d).neg]
  have hRange (ξ : NativeE d) : 0 ≤ χ ξ ∧ χ ξ ≤ 1 := by
    change 0 ≤ 1 - scaledCoreCutoff d R ξ ∧ 1 - scaledCoreCutoff d R ξ ≤ 1
    exact ⟨sub_nonneg.mpr (scaledCoreCutoff_bounds d R ξ).2,
      sub_le_self _ (scaledCoreCutoff_bounds d R ξ).1⟩
  have hInner (ξ : NativeE d) (hξ : ‖ξ‖ ≤ R) : χ ξ = 0 := by
    change 1 - scaledCoreCutoff d R ξ = 0
    rw [scaledCoreCutoff_one d R hR ξ hξ, sub_self]
  have hOuter (ξ : NativeE d) (hξ : 2 * R ≤ ‖ξ‖) : χ ξ = 1 := by
    change 1 - scaledCoreCutoff d R ξ = 1
    rw [scaledCoreCutoff_zero d R hR ξ hξ, sub_zero]
  have hC : (fun ξ : NativeE d => 1 - χ ξ) = scaledCoreCutoff d R :=
    complement_eq_native d R
  refine ⟨hSmooth, hEven, hRange, hInner, hOuter, ?_, ?_⟩
  · rw [hC]
    exact scaledCoreCutoff_support d R hR
  · rw [hC]
    exact scaledCoreCutoff_compact d R hR


theorem originalP004HighFrequencyCutoff_lowSpectrumOneOrder (d r : ℕ) (R : ℝ) (hR : 0 < R) :
    let μ : Measure (NativeE d) := volume
    let F := realSpectrumFourier d r
    let χ := originalP004HighFrequencyCutoff d R
    let w (s : ℤ) (ξ : NativeE d) : ℝ := (Real.sqrt (1 + ‖ξ‖^2)) ^ s
    ∃ C : realSpectrum d r →L[ℝ] realSpectrum d r,
      ∃ A : ChartL2 d r →L[ℝ] ChartL2 d r,
        ‖C‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧
        (∀ z : realSpectrum d r,
          (fun ξ : NativeE d => (C z).val ξ) =ᵐ[μ]
            (fun ξ : NativeE d => (1 - χ ξ) • z.val ξ)) ∧
        (∀ z : realSpectrum d r, ∀ᵐ ξ ∂μ, 2 * R < ‖ξ‖ → (C z).val ξ = 0) ∧
        (∀ u : ChartL2 d r, F (A u) = C (F u)) ∧
        (∀ (s : ℤ) (z : realSpectrum d r)
            (hz : MemLp (fun ξ : NativeE d => w s ξ • z.val ξ) 2 μ),
          ∃ hnext : MemLp (fun ξ : NativeE d => w (s+1) ξ • (C z).val ξ) 2 μ,
            ‖hnext.toLp (fun ξ : NativeE d => w (s+1) ξ • (C z).val ξ)‖ ≤
              Real.sqrt (1 + (2 * R)^2) * ‖hz.toLp (fun ξ : NativeE d => w s ξ • z.val ξ)‖) := by
  rcases originalP004HighFrequencyCutoff_profile d R hR with
    ⟨hSm, hEv, hRange, hInner, hOuter, hSp, hCompact⟩
  have hMag (ξ : NativeE d) : |1 - originalP004HighFrequencyCutoff d R ξ| ≤ (1 : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hRange ξ).2)]
    exact sub_le_self _ (hRange ξ).1
  have hRad : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR.le
  have hCall := originalP004RealSpectrum_compactLowFrequency_oneOrder d r
    (originalP004HighFrequencyCutoff d R) (2 * R) 1 hRad zero_le_one
    hSm.continuous.measurable hEv (fun ξ hξ => hOuter ξ hξ.le) hMag
  simpa only [one_mul] using hCall


set_option pp.universes true
set_option pp.fullNames true
#print originalP004HighFrequencyCutoff
#check originalP004HighFrequencyCutoff
#check originalP004HighFrequencyCutoff_profile
#check originalP004HighFrequencyCutoff_lowSpectrumOneOrder
#print axioms originalP004HighFrequencyCutoff
#print axioms originalP004HighFrequencyCutoff_profile
#print axioms originalP004HighFrequencyCutoff_lowSpectrumOneOrder

end KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff
