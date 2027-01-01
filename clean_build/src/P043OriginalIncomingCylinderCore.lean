import P043OriginalIncomingCylinderLocal
import P043OriginalIncomingCylinderSupport
import P043NativeLocalTensorCore
import P053E29OriginalIncomingCylinderAtlas

/-! The original A-to-incoming-cylinder term as a full smooth compact
native core on precisely the preserved positive cylinder atlas. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P043RotationNativeCoordinates
open P043OriginalIncomingCylinderTensor P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "T" => tensor x d n S hS hAb anchor hR tau R s hn w.B

include hS hn anchor w in
theorem chart_dense (i) (U : Set (NativeE 4)) (hU : IsOpen U) (hUC : U⊆(C i).target) :
    U⊆closure (U∩regularSet J C O i) :=
  KnotHolonomy.P043OriginalEndRegularDensity.chart_dense (C i).toOpenPartialHomeomorph O
    (P043OriginalIncomingCylinderLocal.known_dense x d n S hS anchor hn w) U hU hUC

def localData : LocalData J C T O :=
  fun i z hz=>P043OriginalIncomingCylinderLocal.localData
    x d n S hS hAb anchor hR tau hn w R s (C i) z hz

def supportSet : Set IncomingCylinder := Classical.choose
  (P043OriginalIncomingCylinderSupport.compact_support x d n S hS hAb anchor hR tau R s hn w.B)

theorem support_spec : IsCompact (supportSet x d n S hS hAb anchor hR tau hn w R s) ∧
    ∀p∉supportSet x d n S hS hAb anchor hR tau hn w R s,T p=0 :=
  Classical.choose_spec
    (P043OriginalIncomingCylinderSupport.compact_support x d n S hS hAb anchor hR tau R s hn w.B)

def core : OrderedCore x d S hS hAb anchor J C cv r :=
  P043NativeLocalTensorCore.core x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb anchor hR tau hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hR tau hn w R s)
    (support_spec x d n S hS hAb anchor hR tau hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hR tau hn w R s).2 p hp)

theorem core_tangent_read (p : IncomingCylinder) (hp : p∈O) (v : Fin r→Model 3×ℝ) :
    tangent x d S hS hAb anchor J C cv (core x d n S hS hAb anchor hR tau hn w R s) p v=T p v :=
  P043NativeLocalTensorCore.core_tangent_read x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb anchor hR tau hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hR tau hn w R s)
    (support_spec x d n S hS hAb anchor hR tau hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hR tau hn w R s).2 p hp) p hp v


theorem core_read (i) (z : NativeE 4) (hz : z∈(C i).target) (hp : (C i).symm z∈O) :
    (core x d n S hS hAb anchor hR tau hn w R s).val i z=
      (T ((C i).symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J (C i).symm z) :=
  P043NativeLocalTensorCore.core_read x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb anchor hR tau hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hR tau hn w R s)
    (support_spec x d n S hS hAb anchor hR tau hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hR tau hn w R s).2 p hp) i z ⟨hz,hp⟩

#print axioms core
#print axioms core_tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderCore
