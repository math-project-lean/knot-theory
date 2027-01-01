import P043OriginalIncomingInverseGeometry
import P043RotationNativeSourceLinearity

/-! The literal g-weighted incoming-cylinder tensor descended to the
original physical complement. The deck action, every tangent slot, and
the coefficient map are the already constructed original ones. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseTensor
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
  (pos : PositiveNormalConvention S) (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "base" => incomingCylinderFiniteDiffeomorph n
local notation "rho" => signedTransport x d S hS hAb anchor D26
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor J C cv r)
  (hs : OrderedSigned x d S hS hAb anchor D26 J C cv (incomingCylinderFiniteDiffeomorph n) s)

def weightedSection (p : deep) : ContinuousMultilinearMap ℝ (fun _ : Fin r=>VT) V0 :=
  gIncoming x d n S hn anchor B p.val • tangent x d S hS hAb anchor J C cv s p.val

include hs in
theorem section_signed (k : ZMod n) (p : deep) (v : Fin r→VT) :
    weightedSection x d n S hS hAb anchor hn B s (move n k p)
      (fun a=>mfderiv J J (base k) p.val (v a))=
      rho k (weightedSection x d n S hS hAb anchor hn B s p v) := by
  change gIncoming x d n S hn anchor B (move n k p).val •
    (tangent x d S hS hAb anchor J C cv s (move n k p).val
      (fun a=>mfderiv J J (base k) p.val (v a))) =
    (rho k) (gIncoming x d n S hn anchor B p.val •
      (tangent x d S hS hAb anchor J C cv s p.val v))
  rw [move_value,P043OriginalIncomingTensorSigned.g_signed]
  exact (congrArg (fun z : V0 => gIncoming x d n S hn anchor B p.val • z)
    (tangent_signed x d S hS hAb anchor D26 J C cv base s hs k p.val v)).trans
      (map_smul (rho k) (gIncoming x d n S hn anchor B p.val)
        (tangent x d S hS hAb anchor J C cv s p.val v)).symm

def modelTensor (q : Complement S.completion) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r=>Model 4) AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043SignedCoverPushforward.descend (posting n x d S)
    (derivative n x d S hS hn) (colour n x d S hS hAb anchor hR tau)
    (weightedSection x d n S hS hAb anchor hn B s) q

include pos hs in
theorem modelTensor_read (p : deep) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    modelTensor x d n S hS hAb anchor hR tau hn B s (posting n x d S p) v=
      gIncoming x d n S hn anchor B p.val •
        colour n x d S hS hAb anchor hR tau p
          (tangent x d S hS hAb anchor J C cv s p.val
            (fun a=>(derivative n x d S hS hn p).symm (v a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_read
    (posting n x d S) (move n) (derivative n x d S hS hn)
    (colour n x d S hS hAb anchor hR tau)
    (fun k p=>mfderiv J J (base k) p.val) (fun k => (rho k).toContinuousLinearMap)
    (derivative_move n x d S hS hn)
    (colour_move n x d S hS hAb anchor hR tau pos D26)
    (posting_fibres n x d S)
    (weightedSection x d n S hS hAb anchor hn B s)
    (section_signed x d n S hS hAb anchor hn B D26 s hs) p
  change modelTensor x d n S hS hAb anchor hR tau hn B s (posting n x d S p)=_ at h
  rw [h,P043SignedCoverPushforward.pushed_apply]
  exact map_smul _ _ _

def tensor : CovariantTensor S.bundle r := fun q=>
  (actualOriginalFrame S.bundle q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (modelTensor x d n S hS hAb anchor hR tau hn B s q)

include pos hs in
theorem tensor_read (p : deep) (v : Fin r→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    tensor x d n S hS hAb anchor hR tau hn B s (posting n x d S p) v=
      gIncoming x d n S hn anchor B p.val •
        actualOriginalFrame S.bundle (posting n x d S p)
          (colour n x d S hS hAb anchor hR tau p
            (tangent x d S hS hAb anchor J C cv s p.val
              (fun a=>(derivative n x d S hS hn p).symm (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change actualOriginalFrame S.bundle (posting n x d S p)
    (modelTensor x d n S hS hAb anchor hR tau hn B s (posting n x d S p) v)=_
  rw [modelTensor_read x d n S hS hAb anchor hR tau hn B pos D26 s hs]
  exact map_smul _ _ _

theorem tensor_outside (q : Complement S.completion) (hq : q∉range (posting n x d S)) :
    tensor x d n S hS hAb anchor hR tau hn B s q=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h := P043SignedCoverPushforward.descend_outside (posting n x d S)
    (derivative n x d S hS hn) (colour n x d S hS hAb anchor hR tau)
    (weightedSection x d n S hS hAb anchor hn B s) q hq
  apply ContinuousMultilinearMap.ext
  intro v
  change actualOriginalFrame S.bundle q
    (modelTensor x d n S hS hAb anchor hR tau hn B s q v)=0
  change modelTensor x d n S hS hAb anchor hR tau hn B s q=0 at h
  rw [h]
  exact map_zero _

#print axioms tensor_read
#print axioms tensor_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseTensor
