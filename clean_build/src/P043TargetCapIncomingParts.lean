import P043RotationIncomingTensor
import P043IncomingPhysicalChannel
import P043AlternatingTwoProjection
import P043RotationHodgePostcompose
import P043RotationIncomingSourceMetric
import P043RotationOutgoingCapSource
import P043RotationNativeAlternation
import P043RotationRestrictedSigned
import P053E29OriginalLocalCore
import P043OutgoingPhysicalChannel
import P043RotationOutgoingPhysicalSourceBase
import P037OutgoingPairedMetric

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! N04 physical cap-target assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

/-! Preserved helper module: P043RotationIncomingTargetSource. -/
section P043N04CapTargetAssemblyPart1


/-! The scalar and genuine alternating two-form of the actual incoming
physical channel, in the original same-Q coefficient family. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTargetSource
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P037OriginalFlat P037OriginalSourceSections P037PairedNative NativeTargetJets
open P043RotationIncomingTensor
universe u
variable (n : ℕ) [NeZero n] (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Fibre" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Fibre := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Fibre := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => initialFrame S hS hAb anchor
local notation "idx" => P043RotationIncomingCapSource.index n x d S

theorem ordered_covariant {r : ℕ} (t : Core n x d S hS hAb anchor D26 r)
    (a b : incomingCapBall)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (idx a) (idx b))
    (z : E4) (hz : z∈A.base.source) (v : Fin r→E4) :
    value n x d S hS hAb anchor D26 t b (A.base z) (fun j=>fderiv ℝ A.base z (v j))=
      (QF).E A z (value n x d S hS hAb anchor D26 t a z v) := by
  have h := covariant n x d S hS hAb anchor hn D26 t A.incoming z hz v
  have hc : (QF).E A z=P026FullModelPieces.capAction (S:=S) anchor (A.incoming.index z) :=
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29.ordinary.caps_prescribed.1 A z
  exact h.trans (congrArg (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
    E (value n x d S hS hAb anchor D26 t a z v)) hc.symm)

variable (delta mu : ℝ)
local notation "Chan" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu

def orderedTwo (s : (Chan).TargetCore) : Core n x d S hS hAb anchor D26 2 :=
  alternatingCoreToOrdered (Chan).alternating2 ((Chan).ordered 2) s.2.val

def scalar (s : (Chan).TargetCore) (a : incomingCapBall) (z : E4) : AdjointModel :=
  value n x d S hS hAb anchor D26 s.1 a z Fin.elim0

def two (s : (Chan).TargetCore) (a : incomingCapBall) (z : E4) : E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
  P043AlternatingTwoProjection.continuousLinear
    (value n x d S hS hAb anchor D26 (orderedTwo n x d S hS hAb anchor hn w D26 delta mu s) a z)

theorem two_all_slots (s : (Chan).TargetCore) (a : incomingCapBall) (z : E4) (v : Fin 2→E4) :
    two n x d S hS hAb anchor hn w D26 delta mu s a z v=
      (F).symm (s.2.val.val () z v) := by
  let T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
    (F).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      (s.2.val.val () z)
  exact congrArg (fun U : E4 [⋀^Fin 2]→L[ℝ]AdjointModel=>U v)
    (P043AlternatingTwoProjection.project_alternating T)

theorem scalar_smooth (s : (Chan).TargetCore) (a : incomingCapBall) :
    ContDiff ℝ ∞ (scalar n x d S hS hAb anchor hn w D26 delta mu s a) := by
  let ev : NativeOrdered 4 0 AdjointModel→L[ℝ]AdjointModel :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0=>E4) AdjointModel Fin.elim0
  change ContDiff ℝ ∞ (ev ∘ value n x d S hS hAb anchor D26 s.1 a)
  exact ev.contDiff.comp (value_smooth n x d S hS hAb anchor D26 s.1 a)

theorem two_smooth (s : (Chan).TargetCore) (a : incomingCapBall) :
    ContDiff ℝ ∞ (two n x d S hS hAb anchor hn w D26 delta mu s a) :=
  (P043AlternatingTwoProjection.continuousLinear (E:=E4) (V:=AdjointModel)).contDiff.comp
    (value_smooth n x d S hS hAb anchor D26
      (orderedTwo n x d S hS hAb anchor hn w D26 delta mu s) a)

theorem scalar_covariant (s : (Chan).TargetCore) (a b : incomingCapBall)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (idx a) (idx b))
    (z : E4) (hz : z∈A.base.source) :
    scalar n x d S hS hAb anchor hn w D26 delta mu s b (A.base z)=
      (QF).E A z (scalar n x d S hS hAb anchor hn w D26 delta mu s a z) := by
  have h := ordered_covariant n x d S hS hAb anchor hn w pos hR D26 s.1 a b A z hz Fin.elim0
  have hv : (fun j : Fin 0=>fderiv ℝ A.base z (Fin.elim0 j))=Fin.elim0 := Subsingleton.elim _ _
  simpa only [hv,scalar] using h

theorem two_covariant (s : (Chan).TargetCore) (a b : incomingCapBall)
    (A : Arrow x d n S hn w.Q.D7.charts.beta (idx a) (idx b))
    (z : E4) (hz : z∈A.base.source) (v : Fin 2→E4) :
    two n x d S hS hAb anchor hn w D26 delta mu s b (A.base z) (fun j=>fderiv ℝ A.base z (v j))=
      (QF).E A z (two n x d S hS hAb anchor hn w D26 delta mu s a z v) :=
  P043AlternatingTwoProjection.natural _ _ (fderiv ℝ A.base z)
    ((QF).E A z).toContinuousLinearEquiv.toContinuousLinearMap
    (ordered_covariant n x d S hS hAb anchor hn w pos hR D26
      (orderedTwo n x d S hS hAb anchor hn w D26 delta mu s) a b A z hz) v

def sourceSection (s : (Chan).TargetCore) :
    SourceSection x d n S hn w.Q.D7.charts.beta QF incomingCapBall idx where
  scalar := scalar n x d S hS hAb anchor hn w D26 delta mu s
  one := fun _ _=>0
  two := two n x d S hS hAb anchor hn w D26 delta mu s
  scalar_compatible := scalar_covariant n x d S hS hAb anchor hn w pos hR D26 delta mu s
  one_compatible := by intro a b A z hz v; exact (map_zero _).symm
  two_compatible := two_covariant n x d S hS hAb anchor hn w pos hR D26 delta mu s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTargetSource

end
end P043N04CapTargetAssemblyPart1

