import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import KnotHolonomy.ContractRevision20261030.WeakTransposeGraphCoreClosure

/-!
SOURCE_ONLY. A single compact time test chi*theta transports the SAME
positive-tail transpose equation to real time. Its only source is chi' U.
The existing graph-core closure then extends the tests. No derivative or
boundary operator value of the rough unknown is assumed or constructed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.PositiveTimeTransposeCutoff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open PositiveTimeWeakIntegration NativeL2SpatialTimeTests L2WeakPairingLimit
open KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
open KnotHolonomy.ContractRevision20261030.WeakTransposeGraphCoreClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem positive_pairing_integrable
    (U : Completion.PositiveTime → H) (hU : MemLp U 2 nativeEndTailTimeMeasure)
    (v : H) (a : ℝ → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun t => a t.val * inner ℝ (U t) v) nativeEndTailTimeMeasure := by
  have htest : MemLp (fun t : Completion.PositiveTime => a t.val • v)
      2 nativeEndTailTimeMeasure :=
    (originalTime_tail_memLp ha hc).smul (memLp_top_const v)
  simpa only [real_inner_smul_right] using
    memLp_two_inner_integrable nativeEndTailTimeMeasure hU htest

/-- The full fixed graph test is retained, including its actual shift.
Localization introduces exactly the derivative of the chosen cutoff. -/
theorem originalTimeCutoff_transpose_core
    (U : Completion.PositiveTime → H) (hU : MemLp U 2 nativeEndTailTimeMeasure)
    (sigma shift : ℝ) (v w : H)
    (hweak : ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆ Ioi (1 : ℝ) →
      -(∫ t, deriv theta t.val * inner ℝ (U t) v ∂nativeEndTailTimeMeasure) +
        sigma * (∫ t, theta t.val * inner ℝ (U t) (w-shift • v) ∂nativeEndTailTimeMeasure) = 0)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta) (hct : HasCompactSupport theta) :
    -(∫ t, deriv theta t * inner ℝ (originalTimeCutoff chi U t) v) +
      sigma * (∫ t, theta t * inner ℝ (originalTimeCutoff chi U t) (w-shift • v)) =
        ∫ t, theta t * inner ℝ (originalTimeCutoff (deriv chi) U t) v := by
  have hdTail : tsupport (deriv chi) ⊆ Ioi (1 : ℝ) := tsupport_deriv_subset.trans hTail
  let A := fun t : Completion.PositiveTime =>
    (chi t.val * deriv theta t.val) * inner ℝ (U t) v
  let B := fun t : Completion.PositiveTime =>
    (deriv chi t.val * theta t.val) * inner ℝ (U t) v
  let C := fun t : Completion.PositiveTime =>
    (chi t.val * theta t.val) * inner ℝ (U t) (w-shift • v)
  have hA : Integrable A nativeEndTailTimeMeasure :=
    positive_pairing_integrable U hU v _
      (hchi.continuous.mul (htheta.continuous_deriv (by simp))) hc.mul_right
  have hB : Integrable B nativeEndTailTimeMeasure :=
    positive_pairing_integrable U hU v _
      ((hchi.continuous_deriv (by simp)).mul htheta.continuous) hc.deriv.mul_right
  have hprod (t : ℝ) : deriv (fun s => chi s * theta s) t =
      deriv chi t * theta t + chi t * deriv theta t :=
    deriv_mul (hchi.differentiable (by simp) t) (htheta.differentiable (by simp) t)
  have hw := hweak (fun t => chi t * theta t) (hchi.mul htheta) hc.mul_right
    (tsupport_mul_subset_left.trans hTail)
  have he : (fun t : Completion.PositiveTime =>
      deriv (fun s => chi s * theta s) t.val * inner ℝ (U t) v) = fun t => B t+A t := by
    funext t
    rw [hprod]
    dsimp [A,B]
    ring
  rw [he,integral_add hB hA] at hw
  change -((∫ t, B t ∂nativeEndTailTimeMeasure)+(∫ t, A t ∂nativeEndTailTimeMeasure)) +
    sigma*(∫ t, C t ∂nativeEndTailTimeMeasure) = 0 at hw
  have hleft : (∫ t, deriv theta t * inner ℝ (originalTimeCutoff chi U t) v) =
      ∫ t, A t ∂nativeEndTailTimeMeasure := by
    rw [← positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi U hTail t ht,inner_zero_left,mul_zero])]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,real_inner_smul_left]
    dsimp [A]
    ring
  have hgraph : (∫ t, theta t * inner ℝ (originalTimeCutoff chi U t) (w-shift • v)) =
      ∫ t, C t ∂nativeEndTailTimeMeasure := by
    rw [← positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi U hTail t ht,inner_zero_left,mul_zero])]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,real_inner_smul_left]
    dsimp [C]
    ring
  have hright : (∫ t, theta t * inner ℝ (originalTimeCutoff (deriv chi) U t) v) =
      ∫ t, B t ∂nativeEndTailTimeMeasure := by
    rw [← positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero (deriv chi) U hdTail t ht,inner_zero_left,mul_zero])]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,real_inner_smul_left]
    dsimp [B]
    ring
  rw [hleft,hgraph,hright]
  linarith

/-- The already closed boundary graph receives these same localized
tests through its original core closure; no maximal-domain identity for
the four-dimensional rough target is needed. -/
theorem originalTimeCutoff_transpose_graph_closure
    (C : Set (H × H)) (U : Completion.PositiveTime → H)
    (hU : MemLp U 2 nativeEndTailTimeMeasure) (sigma shift : ℝ)
    (hweak : ∀ v w : H, (v,w) ∈ C →
      ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
        tsupport theta ⊆ Ioi (1 : ℝ) →
        -(∫ t, deriv theta t.val * inner ℝ (U t) v ∂nativeEndTailTimeMeasure) +
          sigma * (∫ t, theta t.val * inner ℝ (U t) (w-shift • v)
            ∂nativeEndTailTimeMeasure) = 0)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (v w : H) (hvw : (v,w) ∈ closure C)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta) (hct : HasCompactSupport theta) :
    -(∫ t, deriv theta t * inner ℝ (originalTimeCutoff chi U t) v) +
      sigma * (∫ t, theta t * inner ℝ (originalTimeCutoff chi U t) (w-shift • v)) =
        ∫ t, theta t * inner ℝ (originalTimeCutoff (deriv chi) U t) v := by
  have hUC := (originalTimeCutoff_memLp_norm chi hchi.continuous hc hTail U hU).1
  have hFC := (originalTimeCutoff_memLp_norm (deriv chi) (hchi.continuous_deriv (by simp))
    hc.deriv (tsupport_deriv_subset.trans hTail) U hU).1
  apply shifted_transpose_test_of_graph_core_closure C sigma shift
    (originalTimeCutoff chi U) (originalTimeCutoff (deriv chi) U)
    (hUC.locallyIntegrable (by simp)) (hFC.locallyIntegrable (by simp))
    theta htheta hct ?_ v w hvw
  intro a b hab
  exact originalTimeCutoff_transpose_core U hU sigma shift a b (hweak a b hab)
    chi hchi hc hTail theta htheta hct

#print axioms originalTimeCutoff_transpose_core
#print axioms originalTimeCutoff_transpose_graph_closure
end KnotHolonomy.ContractRevision20261030.PositiveTimeTransposeCutoff
end
