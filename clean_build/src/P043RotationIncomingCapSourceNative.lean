import P043RotationIncomingCapSourceBase
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The actual incoming quotient core produces its full incoming SOURCE
section in the identical original D29 coefficient family.  Every genuine
arrow is read through the preserved finite deck germ, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P037OriginalFlat P037OriginalSourceSections P037PairedNative

universe u
variable (n : ℕ) [NeZero n]


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (D26 : GG26Data x d S hS hAb anchor)

local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "B" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D 1
local notation "F" => initialFrame S hS hAb anchor

variable (s : CapCore n x d S hS hAb anchor D26)

theorem core_signed_actual (k : ZMod n) (z : E4) (v : Fin 1→E4) :
    s.val () (actual958AmbientCLE n k z) (fun j=>actual958AmbientCLE n k (v j))=
      signedTransport x d S hS hAb anchor D26 k (s.val () z v) := by
  have he := P043RotationQuotientAtlas.core_signed D V B R s k z v
  change s.val () (P037IncomingDeckOrientation.originalLinearAction n k z)
    (fun j=>P037IncomingDeckOrientation.originalLinearAction n k (v j))=
      signedTransport x d S hS hAb anchor D26 k (s.val () z v) at he
  simpa only [P043IncomingActionOrbitTypes.linearAction_actual] using he

theorem one_covariant_native {a b : incomingCapBall}
    (A : P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b)
    (z : E4) (hz : z∈A.base.source) (v : E4) :
    one n x d S hS hAb anchor D26 s b (A.base z) (fderiv ℝ A.base z v)=
      P026FullModelPieces.capAction (S:=S) anchor (A.index z)
        (one n x d S hS hAb anchor D26 s a z v) := by
  have hv := A.index_base_readback z hz
  have hd := ((A.index_spec z hz).fderiv_eq (𝕜:=ℝ)).trans
    (actual958AmbientCLE n (A.index z)).hasFDerivAt.fderiv
  rw [one_apply,one_apply]
  change (F).symm (s.val () (A.base z) (fun _=>fderiv ℝ A.base z v))=_
  rw [hv,hd]
  exact (congrArg (F).symm
    (core_signed_actual n x d S hS hAb anchor D26 s (A.index z) z (fun _=>v))).trans
      (D26.read (A.index z) (s.val () z (fun _=>v)))

#print axioms one_covariant_native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource
