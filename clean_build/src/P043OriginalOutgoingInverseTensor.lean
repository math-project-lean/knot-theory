import P043OriginalOutgoingInverseGeometry
import P043OriginalOutgoingTensorSigned
import P043RotationNativeSourceLinearity

/-! The genuine g-weighted outgoing cylinder tensor, descended through
its original finite physical cover. This is the SOURCE inverse column;
it does not assert or require a full TARGET inverse. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseTensor
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "rho" => signedTransport x d S hS hAb anchor D26
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)
  (hs : OrderedSigned x d S hS hAb anchor D26 (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) s)

def weightedSection (p : deep x d n) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 :=
  gOutgoing x d n S hn anchor B p.val • tangent x d S hS hAb anchor J C cv s p.val

include hs in
theorem section_signed (k : ZMod n) (p : deep x d n) (v : Fin r→VT) :
    weightedSection x d n S hS hAb anchor hn B s (move x d n hn k p)
      (fun a=>mfderiv J J (base k) p.val (v a))=
      rho k (weightedSection x d n S hS hAb anchor hn B s p v) := by
  letI : T2Space (OutgoingBoundary x d n) := by
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
  change gOutgoing x d n S hn anchor B (move x d n hn k p).val •
    (tangent x d S hS hAb anchor J C cv s (move x d n hn k p).val
      (fun a=>mfderiv J J (base k) p.val (v a))) =
    (rho k) (gOutgoing x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v))
  rw [move_value,P043OriginalOutgoingTensorSigned.g_signed]
  exact (congrArg (fun z : V0 => gOutgoing x d n S hn anchor B p.val • z)
    (tangent_signed x d S hS hAb anchor D26 J C cv base s hs k p.val v)).trans
      (map_smul (rho k) (gOutgoing x d n S hn anchor B p.val)
        (tangent x d S hS hAb anchor J C cv s p.val v)).symm

def modelTensor (q : Complement S.completion) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r=>Model 4) AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043SignedCoverPushforward.descend (posting x d n S)
    (derivative x d n hn S hS anchor B) (colour x d n S hS anchor hAb)
    (weightedSection x d n S hS hAb anchor hn B s) q

include pos hs in
theorem modelTensor_read (p : deep x d n) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    modelTensor x d n S hS hAb anchor hn B s (posting x d n S p) v=
      gOutgoing x d n S hn anchor B p.val •
        colour x d n S hS anchor hAb p
          (tangent x d S hS hAb anchor J C cv s p.val
            (fun a=>(derivative x d n hn S hS anchor B p).symm (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_read
    (posting x d n S) (move x d n hn) (derivative x d n hn S hS anchor B)
    (colour x d n S hS anchor hAb)
    (fun k p=>mfderiv J J (base k) p.val) (fun k => (rho k).toContinuousLinearMap)
    (derivative_move x d n hn S hS anchor B)
    (colour_move x d n hn S hS anchor hAb pos D26)
    (posting_fibres x d n hn S)
    (weightedSection x d n S hS hAb anchor hn B s)
    (section_signed x d n S hS hAb anchor hn B D26 s hs) p
  change modelTensor x d n S hS hAb anchor hn B s (posting x d n S p)=_ at h
  rw [h,P043SignedCoverPushforward.pushed_apply]
  exact map_smul _ _ _

def tensor : CovariantTensor S.bundle r := fun q=>
  (actualOriginalFrame S.bundle q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (modelTensor x d n S hS hAb anchor hn B s q)

include pos hs in
theorem tensor_read (p : deep x d n) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    tensor x d n S hS hAb anchor hn B s (posting x d n S p) v=
      gOutgoing x d n S hn anchor B p.val •
        actualOriginalFrame S.bundle (posting x d n S p)
          (colour x d n S hS anchor hAb p
            (tangent x d S hS hAb anchor J C cv s p.val
              (fun a=>(derivative x d n hn S hS anchor B p).symm (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change actualOriginalFrame S.bundle (posting x d n S p)
    (modelTensor x d n S hS hAb anchor hn B s (posting x d n S p) v)=_
  rw [modelTensor_read x d n S hS hAb anchor hn B pos D26 s hs]
  exact map_smul _ _ _

include pos hs in
theorem tensor_frame_read (p : deep x d n) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    tensor x d n S hS hAb anchor hn B s (posting x d n S p) v=
      gOutgoing x d n S hn anchor B p.val •
        P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor
          (activePoint x d n p)
          (tangent x d S hS hAb anchor J C cv s p.val
            (fun a=>(derivative x d n hn S hS anchor B p).symm (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [tensor_read x d n S hS hAb anchor hn B pos D26 s hs,colour_read,
    LinearIsometryEquiv.apply_symm_apply]

theorem tensor_outside (q : Complement S.completion) (hq : q∉range (posting x d n S)) :
    tensor x d n S hS hAb anchor hn B s q=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_outside (posting x d n S)
    (derivative x d n hn S hS anchor B) (colour x d n S hS anchor hAb)
    (weightedSection x d n S hS hAb anchor hn B s) q hq
  apply ContinuousMultilinearMap.ext
  intro v
  change actualOriginalFrame S.bundle q
    (modelTensor x d n S hS hAb anchor hn B s q v)=0
  change modelTensor x d n S hS hAb anchor hn B s q=0 at h
  rw [h]
  exact map_zero _

#print axioms tensor_read
#print axioms tensor_frame_read
#print axioms tensor_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseTensor
