import P043OriginalOutgoingCylinderLocal
import P043OriginalOutgoingCylinderSupport
import P043NativeLocalTensorCore
import P053E29OriginalOutgoingCylinderAtlas

/-! The original A-to-outgoing-cylinder term as a full smooth compact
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P043RotationNativeCoordinates
open P043OriginalOutgoingCylinderTensor P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "T" => tensor x d n S hS hAb anchor R s hn w.B

include hS hn anchor w in
theorem chart_dense (i) (U : Set (NativeE 4)) (hU : IsOpen U) (hUC : U⊆(C i).target) :
    U⊆closure (U∩regularSet J C O i) :=
  KnotHolonomy.P043OriginalEndRegularDensity.chart_dense (C i).toOpenPartialHomeomorph O
    (P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w) U hU hUC

def localData : LocalData J C T O :=
  fun i z hz=>P043OriginalOutgoingCylinderLocal.localData
    x d n S hS hAb hPositive anchor hn w R s (C i) z hz

def supportSet : Set (OutgoingCylinder x d n) := Classical.choose
  (P043OriginalOutgoingCylinderSupport.compact_support x d n S hS hAb anchor R s hn w.B)

theorem support_spec : IsCompact (supportSet x d n S hS hAb anchor hn w R s) ∧
    ∀p∉supportSet x d n S hS hAb anchor hn w R s,T p=0 :=
  Classical.choose_spec
    (P043OriginalOutgoingCylinderSupport.compact_support x d n S hS hAb anchor R s hn w.B)

def core : OrderedCore x d S hS hAb anchor J C cv r :=
  P043NativeLocalTensorCore.core x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb hPositive anchor hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hn w R s)
    (support_spec x d n S hS hAb anchor hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hn w R s).2 p hp)

theorem core_tangent_read (p : OutgoingCylinder x d n) (hp : p∈O) (v : Fin r→BoundaryCoord×ℝ) :
    tangent x d S hS hAb anchor J C cv (core x d n S hS hAb hPositive anchor hn w R s) p v=T p v :=
  P043NativeLocalTensorCore.core_tangent_read x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb hPositive anchor hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hn w R s)
    (support_spec x d n S hS hAb anchor hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hn w R s).2 p hp) p hp v

theorem core_read (i) (z : NativeE 4) (hz : z∈(C i).target) (hp : (C i).symm z∈O) :
    (core x d n S hS hAb hPositive anchor hn w R s).val i z=
      (T ((C i).symm z)).compContinuousLinearMap
        (fun _=>mfderiv (𝓡 4) J (C i).symm z) :=
  P043NativeLocalTensorCore.core_read x d S hS hAb anchor J C cv T O
    (localData x d n S hS hAb hPositive anchor hn w R s)
    (chart_dense x d n S hS anchor hn w)
    (supportSet x d n S hS hAb anchor hn w R s)
    (support_spec x d n S hS hAb anchor hn w R s).1
    (fun p _ hp=>(support_spec x d n S hS hAb anchor hn w R s).2 p hp) i z ⟨hz,hp⟩

#print axioms core
#print axioms core_tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderCore
