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


theorem actualInterior_supportedLocalStokes (p : Fc) (β : OmegaF x d n hn 3) (K : Set Fc)
    (hK : IsCompact K) (hsource : letI := capFilledChartedSpace x d n hn
      K ⊆ (extChartAt IF p).source) (hInterior : K ⊆ (capInteriorOpen x d n hn : Set Fc))
    (hzero : ∀ a ∉ K, β.val a = 0) :
    letI := capFilledChartedSpace x d n hn
    (∫ z in (extChartAt IF p).target, filledSignedCoefficient x d n hn p
      (dFilled x d n hn 3 β) z) = 0 := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt IF p
  let A := filledLocalSignedThree x d n hn p β
  rw [actualFilled_localStokes x d n hn p β K hK hsource hzero]
  apply neg_eq_zero.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  change (e.target.indicator A (tangentialInsertCLM4 u)) boundaryFrame = 0
  let z := tangentialInsertCLM4 u
  by_cases h : z ∈ e.target
  · rw [indicator_of_mem h]
    let q := e.symm z
    have hQ := e.map_target h
    have hz : (e q).ofLp 0 = 0 := by
      rw [e.right_inv h]
      exact tangentialInsert4_zero u
    have hB := (filledNormal_zero_iff_actualBoundary x d n hn p q hQ).mp hz
    have hnot : q ∉ K := fun hq => hB (hInterior hq)
    change (filledSign x d n p z • nativeCoordinate IF 3 β.val p z) boundaryFrame = 0
    unfold nativeCoordinate
    change (filledSign x d n p z • (β.val q).compContinuousLinearMap _) boundaryFrame = 0
    rw [hzero q hnot]
    simp
  · rw [indicator_of_notMem h]
    exact map_zero (ContinuousAlternatingMap.apply ℝ E4 ℂ boundaryFrame)

#print axioms actualInterior_supportedLocalStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
