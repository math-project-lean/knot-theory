import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledChartGeometry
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
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4

theorem filledOverlap_calibrated (p q : Fc) (z : E4) :
    letI := capFilledChartedSpace x d n hn
    let W := mapDomain IF IF (id : Fc → Fc) p q
    let T := coordMap IF IF (id : Fc → Fc) p q
    z ∈ W →
    0 < filledSign x d n q (T z) * (fderivWithin ℝ T W z).det * filledSign x d n p z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let W := mapDomain IF IF (id : Fc → Fc) p q
  let T := coordMap IF IF (id : Fc → Fc) p q
  let C := capFilledChartAt x d n hn p
  let D := capFilledChartAt x d n hn q
  let Q := C.symm.trans D
  change (z ∈ W) → (0 < filledSign x d n q (T z) * (fderivWithin ℝ T W z).det * filledSign x d n p z)
  intro hz
  let u := (IF).symm z
  have hsub : W ⊆ range (IF) := fun _ hw => extChartAt_target_subset_range p hw.1
  have huse : u ∈ Q.source := by
    refine ⟨hz.1.2,?_⟩
    have h := hz.2
    change C.symm u ∈ (extChartAt IF q).source at h
    rw [extChartAt_source] at h
    change C.symm u ∈ D.source
    exact h
  have hu : (IF) u = z := (IF).right_inv (hsub hz)
  have hsm := actualFilledChartAt_transition_smooth x d n hn p q u huse
  have hm := (hsm.contMDiffAt (Q.open_source.mem_nhds huse)).mdifferentiableAt (by simp)
  have hf := hm.hasMFDerivAt.2
  change HasFDerivWithinAt T (mfderiv IF IF Q u) (range (IF)) ((IF) u) at hf
  rw [hu] at hf
  have ht : UniqueDiffWithinAt ℝ W z := overlapDomain_unique IF p
    (mapDomain_open_preimage IF IF (show ContMDiff IF IF ∞ (id : Fc → Fc) from contMDiff_id) q) z hz
  letI : T2Space E4 := inferInstance
  have hFD : fderivWithin ℝ T W z = (mfderiv IF IF Q u : E4 →L[ℝ] E4) :=
    (hf.mono hsub).fderivWithin ht
  change 0 < filledSign x d n q (T z) * (fderivWithin ℝ T W z).det * filledSign x d n p z
  have hT : T z = (IF) (Q u) := rfl
  rw [hFD,hT,filledSign,filledSign,(IF).left_inv]
  exact actualFilledChartAt_calibrated_positive x d n hn p q u huse

#print axioms filledOverlap_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
