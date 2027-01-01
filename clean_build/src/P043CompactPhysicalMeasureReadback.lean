import P037SameOriginalWitness

/-! Literal cap restrictions of the SAME Q.mu, using the already proved
original three-piece physical measure and the same existential witness. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactPhysicalMeasureReadback
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapMeasurePartition SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

theorem incoming :
    w.Q.mu.restrict (actualMeasureIncoming x d S.completion)=
      actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) := by
  calc
    _ = w.B.mu.restrict (actualMeasureIncoming x d S.completion) :=
      congrArg (fun mu=>mu.restrict (actualMeasureIncoming x d S.completion)) w.mu_eq
    _ = (actualDirectPhysicalMeasure x d S w.B.gamma w.B.nu
        (incomingActualPhysicalMeasure x d S hn)).restrict (actualMeasureIncoming x d S.completion) :=
      congrArg (fun mu=>mu.restrict (actualMeasureIncoming x d S.completion)) w.B.measure_eq
    _ = _ := actualDirectPhysicalMeasure_restrict_incoming x d S w.B.gamma w.B.nu _

theorem outgoing :
    w.Q.mu.restrict (actualMeasureOutgoing x d S.completion)=
      actualOutgoingMeasureOnX x d S.completion w.B.nu := by
  calc
    _ = w.B.mu.restrict (actualMeasureOutgoing x d S.completion) :=
      congrArg (fun mu=>mu.restrict (actualMeasureOutgoing x d S.completion)) w.mu_eq
    _ = (actualDirectPhysicalMeasure x d S w.B.gamma w.B.nu
        (incomingActualPhysicalMeasure x d S hn)).restrict (actualMeasureOutgoing x d S.completion) :=
      congrArg (fun mu=>mu.restrict (actualMeasureOutgoing x d S.completion)) w.B.measure_eq
    _ = _ := actualDirectPhysicalMeasure_restrict_outgoing x d S w.B.gamma w.B.nu _

#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactPhysicalMeasureReadback
