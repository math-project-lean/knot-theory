import HistoricalActualSignedPostingV2
import ActualFullSignedWindow
import HistoricalNativeVelocity
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
theorem outgoing775_inverse_piece_readback
    (a : axisPlane) (r : ℝ) (U : Set (ActualOutgoingFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (β : ℝ) (N : ℕ)
    (ζ : Fin (N+1) → ℝ → {v : U | v.val.val.1.2.val < β})
    (ct : ∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (ζ i) t)
    (adj : ∀ i : Fin N,ζ i.castSucc 1=ζ i.succ 0) :
    let B : Set U := {v | v.val.val.1.2.val < β}
    let F := restricted755_homeomorph E B
    let η := fun i t=>F.symm (ζ i t)
    (∀ i t,E (η i t).val=(ζ i t).val) ∧
    (∀ i t,(E (η i t).val).val.val.2=(ζ i t).val.val.val.2) ∧
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (η i) t) ∧
    (∀ i : Fin N,η i.castSucc 1=η i.succ 0) := by
  intro B F η
  have round (i) (t) : E (η i t).val=(ζ i t).val := E.apply_symm_apply _
  refine ⟨round,fun i t=>congrArg (fun v : U=>v.val.val.2) (round i t),?_,?_⟩
  · exact fun i t ht=>F.symm.continuous.continuousAt.comp (ct i t ht)
  · exact fun i=>congrArg F.symm (adj i)
#print axioms outgoing775_inverse_piece_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
