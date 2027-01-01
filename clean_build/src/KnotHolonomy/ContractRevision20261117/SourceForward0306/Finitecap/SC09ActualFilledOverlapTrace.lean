import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFilledTraceTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledOverlapCalibration
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeOverlapTopDet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WeightedChartTransfer
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "AF" => OmegaF x d n hn 4

theorem filledWeightedOverlap_trace (p q : Fc) (w : Fc → ℝ) (a : AF) :
    letI := capFilledChartedSpace x d n hn
    (∀ y ∉ (extChartAt IF p).source, w y = 0) →
    (∀ y ∉ (extChartAt IF q).source, a.val y = 0) →
    (∫ z in (extChartAt IF p).target, filledWeightedCoefficient x d n hn p w a z) =
      ∫ z in (extChartAt IF q).target, filledWeightedCoefficient x d n hn q w a z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hw ha
  let e := extChartAt IF p
  let f := extChartAt IF q
  let W := mapDomain IF IF (id : Fc → Fc) p q
  let T := coordMap IF IF (id : Fc → Fc) p q
  let g := fun z => fderivWithin ℝ T W z
  let A := fun z => nativeCoordinate IF 4 a.val p z filledFrame
  let B := fun z => nativeCoordinate IF 4 a.val q z filledFrame
  let s := filledSign x d n p
  let t := filledSign x d n q
  have H₁ := filled_extendedTarget_measurable x d n hn p
  have H₂ := filled_extendedTarget_measurable x d n hn q
  have hW : MeasurableSet (overlapTarget e f) :=
    overlapTarget_measurable e f H₁ (continuousOn_extChartAt_symm p) (isOpen_extChartAt_source q)
  have hV : MeasurableSet (overlapTarget f e) :=
    overlapTarget_measurable f e H₂ (continuousOn_extChartAt_symm q) (isOpen_extChartAt_source p)
  have hid : ContMDiff IF IF ∞ (id : Fc → Fc) := contMDiff_id
  have hD : ∀ z ∈ overlapTarget e f, HasFDerivWithinAt (overlapChange e f) (g z)
      (overlapTarget e f) z :=
    fun z hz => ((coordMap_contDiffOn IF IF hid p q).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hs (z : E4) : s z ^ 2 = 1 := actualFilledCoordinateCalibration_sq x d n p _
  have ht (z : E4) : t z ^ 2 = 1 := actualFilledCoordinateCalibration_sq x d n q _
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb : (b : Fin 4 → E4) = filledFrame := by
    funext j
    simp [b,filledFrame, EuclideanSpace.basisFun_apply]
  have hcoef (z : E4) (hz : z ∈ overlapTarget e f) :
      A z = (g z).det • B (overlapChange e f z) := by
    have h := nativeOverlapTopDet IF b p q a.val z hz
    rw [hb] at h
    exact h
  exact weightedChartTransfer volume e f w H₁ H₂ hW hV g hD s t A B
    (fun z _ hz => by
      change w (e.symm z) • (s z • nativeCoordinate IF 4 a.val p z filledFrame) = _
      unfold nativeCoordinate
      change w (e.symm z) • (s z • (a.val (e.symm z)).compContinuousLinearMap _ filledFrame) = 0
      rw [ha (e.symm z) hz]
      simp)
    (fun z _ hz => by rw [hw (f.symm z) hz,zero_smul])
    (fun z _ => hs z) (fun z _ => ht (T z))
    (fun z hz => filledOverlap_calibrated x d n hn p q z hz) hcoef

#print axioms filledWeightedOverlap_trace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
