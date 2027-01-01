import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFilledLocalStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualBoundaryTraceTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledBoundaryTarget
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OutwardCalibrationReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem actualBoundary_localStokes (p : Bc) (β : OmegaF x d n hn 3) (K : Set Fc)
    (hK : IsCompact K) (hsource : letI := capFilledChartedSpace x d n hn
      K ⊆ (extChartAt IF p.val).source) (hzero : ∀ a ∉ K, β.val a = 0) :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    (∫ z in (extChartAt IF p.val).target, filledSignedCoefficient x d n hn p.val
      (dFilled x d n hn 3 β) z) =
      ∫ u in (extChartAt IB p).target,
        boundarySignedCoefficient x d n hn p (tangentialTrace x d n hn 3 β) u := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let T := (extChartAt IB p).target
  let S := (extChartAt IF p.val).target
  let a := filledLocalSignedThree x d n hn p.val β
  let b := boundarySignedCoefficient x d n hn p (tangentialTrace x d n hn 3 β)
  have hT : MeasurableSet T := (isOpen_extChartAt_target p).measurableSet
  rw [actualFilled_localStokes x d n hn p.val β K hK hsource hzero, ← integral_neg,
    ← integral_indicator hT]
  apply integral_congr_ae
  filter_upwards [] with u
  change -(S.indicator a (tangentialInsertCLM4 u)) boundaryFrame = T.indicator b u
  have huE : u ∈ T ↔ tangentialInsertCLM4 u ∈ S := by
    change u ∈ (extChartAt IB p).target ↔ _
    rw [boundaryTarget_eq_insert_preimage x d n hn p]
    rfl
  by_cases hu : u ∈ T
  · rw [indicator_of_mem (huE.mp hu), indicator_of_mem hu]
    change -(filledSign x d n p.val (tangentialInsertCLM4 u) •
      (nativeCoordinate IF 3 β.val p.val (tangentialInsertCLM4 u) boundaryFrame)) =
      outwardBoundarySign x d n hn p u •
        nativeCoordinate IB 3 (tangentialTrace x d n hn 3 β).val p u
          (fun j => Pi.single j (1 : ℝ))
    rw [outwardCalibration_eq_negative_filled,
      tangentialTrace_native_coordinate x d n hn p β u hu, neg_smul]
  · rw [indicator_of_notMem (fun hv => hu (huE.mpr hv)),indicator_of_notMem hu]
    have h0 : (0 : E4 [⋀^Fin 3]→L[ℝ] ℂ) boundaryFrame = 0 :=
      map_zero (ContinuousAlternatingMap.apply ℝ E4 ℂ boundaryFrame)
    rw [h0,neg_zero]

#print axioms actualBoundary_localStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
