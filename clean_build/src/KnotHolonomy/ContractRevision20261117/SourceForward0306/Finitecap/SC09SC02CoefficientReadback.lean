import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SC02FilledChartRestriction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 SC02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "CF" => OmegaF x d n hn 4

theorem SC02_inverse_matches_filled (p : Mc) (z : E4)
    (hz : z ∈ (sc02Chart x d n hn p).target) :
    letI := capFilledChartedSpace x d n hn
    ((sc02Chart x d n hn p).symm z).val = (extChartAt IF p.val).symm z := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt IF p.val
  let m := sc02Chart x d n hn p
  let q := m.symm z
  have hq : q ∈ m.source := m.map_target hz
  have hs : q.val ∈ e.source := (SC02_source_eq_filled x d n hn p q).mp hq
  have h : e q.val = z := (sc02Chart_val x d n hn p q).symm.trans (m.right_inv hz)
  calc
    q.val = e.symm (e q.val) := (e.left_inv hs).symm
    _ = e.symm z := congrArg e.symm h

theorem SC02_signedCoefficient_matches_filled (p : Mc) (A : CF) (z : E4)
    (hz : z ∈ (sc02Chart x d n hn p).target) :
    signedTopCoefficient x d n hn (filledInteriorRestriction x d n hn 4 A) p z =
      filledSignedCoefficient x d n hn p.val A z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let m := extChartAt IM p
  let e := extChartAt IF p.val
  let T := coordMap IF IM (Subtype.val : Mc → Fc) p p.val
  let U := mapDomain IF IM (Subtype.val : Mc → Fc) p p.val
  have hU : U = m.target := by
    ext u
    constructor
    · exact fun h => h.1
    · intro h
      have hsrc : m.symm u ∈ (sc02Chart x d n hn p).source := by
        have h0 := m.map_target h
        change m.symm u ∈ (extChartAt IM p).source at h0
        rw [extChartAt_source] at h0
        exact h0
      exact ⟨h,(SC02_source_eq_filled x d n hn p (m.symm u)).mp hsrc⟩
  have hT (u : E4) (hu : u ∈ U) : T u = u := by
    have hu' : u ∈ m.target := hu.1
    have hmt : u ∈ (sc02Chart x d n hn p).target :=
      (ordinaryNativeTarget x d n hn p) ▸ hu'
    change e (m.symm u).val = u
    rw [show (m.symm u).val = e.symm u from SC02_inverse_matches_filled x d n hn p u hmt]
    exact e.right_inv ((SC02_target_eq_filled_positive x d n hn p ▸ hmt).1)
  have hzU : z ∈ U := hU.symm ▸ (ordinaryNativeTarget x d n hn p).symm ▸ hz
  have hE : T =ᶠ[𝓝[U] z] (id : E4 → E4) := by
    filter_upwards [self_mem_nhdsWithin] with u hu using hT u hu
  have hDeriv : fderivWithin ℝ T U z = ContinuousLinearMap.id ℝ E4 := by
    have hd : HasFDerivWithinAt (id : E4 → E4) (ContinuousLinearMap.id ℝ E4) U z :=
      hasFDerivAt_id z |>.hasFDerivWithinAt
    exact (hd.congr_of_eventuallyEq hE (hT z hzU)).fderivWithin
      (hU.symm ▸ uniqueDiffOn_extChartAt_target p z hzU.1)
  have hTrace := nativeCoordinate_rawPullback IF IM
    (capInterior_inclusion_smooth x d n hn) p p.val 4 A.val hzU
  change nativeCoordinate IM 4 ((filledInteriorRestriction x d n hn 4 A).val) p z =
    (nativeCoordinate IF 4 A.val p.val (T z)).compContinuousLinearMap (fderivWithin ℝ T U z) at hTrace
  rw [hDeriv,hT z hzU] at hTrace
  have hFrame : (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i) = filledFrame := by
    funext i
    simp [filledFrame,EuclideanSpace.basisFun_apply]
  unfold signedTopCoefficient originalTopCoefficient
  rw [hFrame]
  have hO : nativeCoordinate IM 4 (filledInteriorRestriction x d n hn 4 A).val p z =
      originalComplexCoordinateTopForm x d n hn (filledInteriorRestriction x d n hn 4 A) p z :=
    congrFun (ordinaryNativeCoordinate x d n hn 4 _ p) z
  rw [← hO,hTrace]
  rfl

#print axioms SC02_inverse_matches_filled
#print axioms SC02_signedCoefficient_matches_filled
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
