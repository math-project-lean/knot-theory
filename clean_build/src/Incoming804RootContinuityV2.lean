import Incoming800SignedUpstairs
import Original778ExtensionV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox


open GG02
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
set_option maxHeartbeats 500000

def incoming804Root {a : axisPlane} {r ρ : ℝ} (h : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (F : axisBox a ρ → IncomingNativeFilledSeam x d n) (q : axisBox a ρ) : E2 :=
  if hz : q.2.val=0 then (F q).val.2 else (E (punct778_fromFull h q hz)).val.val.2

theorem incoming804Root_continuous {a : axisPlane} {r ρ : ℝ} (h : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (F : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (axis : ∀ q : axisBox a ρ,q.2.val=0 → (F q).val.2=0)
    (param : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),
      (E (punct778_fromFull h q hq)).val.val.1=(F q).val.1) :
    Continuous (incoming804Root x d n h E F) := by
  let A : Set (axisBox a ρ) := {q | q.2.val≠0}
  have hA : IsOpen A := isOpen_ne.preimage (continuous_subtype_val.comp continuous_snd)
  have cr : Continuous (fun q : A=>punct778_fromFull h q.val q.property) := by
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have cp : Continuous (fun q : A=>(E (punct778_fromFull h q.val q.property)).val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp (E.continuous.comp cr)))
  have co : ContinuousOn (incoming804Root x d n h E F) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert cp using 1
    funext q
    exact dite_eq_right q.property
  have normeq (q : axisBox a ρ) : ‖incoming804Root x d n h E F q‖=‖(F q).val.2‖ := by
    by_cases hz : q.2.val=0
    · rw [incoming804Root,dite_eq_left hz]
    · rw [incoming804Root,dite_eq_right hz,←coverMap_norm n ((E (punct778_fromFull h q hz)).val.val.2),←coverMap_norm n ((F q).val.2)]
      rw [(E (punct778_fromFull h q hz)).val.property,(F q).property,param q hz]
  have cF : Continuous (fun q : axisBox a ρ=>(F q).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp F.continuous)
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hz : q.2.val=0
  · have z : incoming804Root x d n h E F q=0 := by
      rw [incoming804Root,dite_eq_left hz,axis q hz]
    rw [ContinuousAt,z]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := cF.norm.continuousAt (x:=q)
    change Tendsto (fun w=>‖(F w).val.2‖) (𝓝 q) (𝓝 ‖(F q).val.2‖) at H
    rw [axis q hz,norm_zero] at H
    exact H.congr' (Filter.Eventually.of_forall fun w=>(normeq w).symm)
  · exact (co q hz).continuousAt (hA.mem_nhds hz)
#print axioms incoming804Root_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
