import P043RotationIncomingCapSourceNative
import P043RotationNativeSmooth

/-! All-rank actual incoming tensor readings in the unchanged original
radial uniformizer and true finite coefficient action. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTensor
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P037OriginalFlat P037OriginalSourceSections
universe u
variable (n : ℕ) [NeZero n] (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D26 : GG26Data x d S hS hAb anchor)
local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "B" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "F" => initialFrame S hS hAb anchor

abbrev Core (r : ℕ) := P043RotationQuotientAtlas.OrderedCore D V B
  (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D r)

variable {r : ℕ} (s : Core n x d S hS hAb anchor D26 r)

def value (_a : incomingCapBall) (z : E4) : NativeOrdered 4 r AdjointModel :=
  (F).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap (s.val () z)

theorem value_apply (a : incomingCapBall) (z : E4) (v : Fin r→E4) :
    value n x d S hS hAb anchor D26 s a z v=(F).symm (s.val () z v) := rfl

theorem value_smooth (a : incomingCapBall) : ContDiff ℝ ∞ (value n x d S hS hAb anchor D26 s a) := by
  let post : NativeOrdered 4 r V→L[ℝ]NativeOrdered 4 r AdjointModel :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) V AdjointModel
      (F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact post.contDiff.comp (contDiffOn_univ.mp (NativeCompactCore.core_smooth s ()))

theorem core_signed (k : ZMod n) (z : E4) (v : Fin r→E4) :
    s.val () (actual958AmbientCLE n k z) (fun j=>actual958AmbientCLE n k (v j))=
      signedTransport x d S hS hAb anchor D26 k (s.val () z v) := by
  have he := P043RotationQuotientAtlas.core_signed D V B
    (P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D r) s k z v
  change s.val () (P037IncomingDeckOrientation.originalLinearAction n k z)
    (fun j=>P037IncomingDeckOrientation.originalLinearAction n k (v j))=
      signedTransport x d S hS hAb anchor D26 k (s.val () z v) at he
  simpa only [P043IncomingActionOrbitTypes.linearAction_actual] using he

theorem covariant {a b : incomingCapBall}
    (A : P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b)
    (z : E4) (hz : z∈A.base.source) (v : Fin r→E4) :
    value n x d S hS hAb anchor D26 s b (A.base z) (fun j=>fderiv ℝ A.base z (v j))=
      P026FullModelPieces.capAction (S:=S) anchor (A.index z)
        (value n x d S hS hAb anchor D26 s a z v) := by
  have hv := A.index_base_readback z hz
  have hd := ((A.index_spec z hz).fderiv_eq (𝕜:=ℝ)).trans
    (actual958AmbientCLE n (A.index z)).hasFDerivAt.fderiv
  rw [value_apply,value_apply,hv,hd]
  exact (congrArg (F).symm
    (core_signed n x d S hS hAb anchor D26 s (A.index z) z v)).trans
      (D26.read (A.index z) (s.val () z v))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingTensor
