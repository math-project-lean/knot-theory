import P053RellichNativeFinite
import P037ActualTensorConnections
import BoundaryOriginalRellich
import P037IncomingAuxiliaryMeasure
import GG40ActualOutgoingSignedPhysicalMeasure
import P037IncomingCalibration
import P037OutgoingCalibration
import P037OutgoingGlobalCalibration
import P037CalibratedHodge
import P046CompositionBoundaryPhysical
import I13OriginalWeightedTransport
import I13OriginalPhysicalApplications
import P053OriginalGlobalForms
import P037SameOriginalWitness
import P037AuxiliaryBandPoints

/-! Consolidated original E29 physical receiving proofs.
The fixed compact source/genuine target, proper full graded root, and actual
six-piece N12 receiving statements keep their original namespace and data.
Bounded I12/I13/N11 material outputs are received; all compactness and
subsequence conclusions below are constructed from native compact Rellich. -/

/- Original module P053E29CapReceivers: namespace/API preserved; outer scope closed as at EOF. -/
/-! Original auxiliary E29 receiving ports. Both actual caps and both
actual cylinders retain separate native atlases and global signed compatibility.
The I12/I13 material input is an exact physical norm/readback and bounded
localization/reconstruction. No compactness or elliptic estimate is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 30
open Set Function MeasureTheory Filter Manifold
open scoped ContDiff Topology BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open P038.LocalizedCompletion P053.RellichNativeFinite


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor)

/- Four actual original objects; the index is the existing P037 constructor. -/
abbrev Carrier (part : AuxiliaryComponent) := AuxiliaryCarrier x d n hn part

scoped instance capT2 (part : AuxiliaryComponent) : T2Space (Carrier x d hn part) := by
  cases part with
  | outgoingCap => exact outgoingNativeAuxiliary_hausdorff x d n hn
  | incomingCap => exact P037IncomingGeometry.actualIncoming_t2Space x d
  | outgoingCylinder =>
      change T2Space (OutgoingCylinder x d n)
      letI : T2Space (SourceCapBranchedCarrier.CapFilledCarrier x d n) :=
        SourceCapFilledHausdorff.capFilled_t2Space x d n
      infer_instance
  | incomingCylinder =>
      change T2Space IncomingCylinder
      infer_instance

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

/- The physical quotients and measures are the exact original maps. The
upstairs signed core is never confused with its physical quotient carrier. -/
def PhysicalCarrier (part : AuxiliaryComponent) : Type :=
  match part with
  | .outgoingCap => ActualOutgoingAuxiliaryPhysicalCap x d
  | .incomingCap => ActualIncomingNativeCap x d
  | .outgoingCylinder => UnitS3 × ℝ
  | .incomingCylinder => UnitS3 × ℝ

scoped instance physicalTopology (part : AuxiliaryComponent) :
    TopologicalSpace (PhysicalCarrier x d part) := by
  cases part <;> dsimp [PhysicalCarrier] <;> infer_instance
scoped instance physicalMeasurable (part : AuxiliaryComponent) :
    MeasurableSpace (PhysicalCarrier x d part) := by
  cases part with
  | outgoingCap => exact borel _
  | incomingCap => exact borel _
  | outgoingCylinder => exact inferInstanceAs (MeasurableSpace (UnitS3 × ℝ))
  | incomingCylinder => exact inferInstanceAs (MeasurableSpace (UnitS3 × ℝ))
scoped instance physicalBorel (part : AuxiliaryComponent) :
    BorelSpace (PhysicalCarrier x d part) := by
  cases part with
  | outgoingCap => exact ⟨rfl⟩
  | incomingCap => exact ⟨rfl⟩
  | outgoingCylinder =>
      change BorelSpace (UnitS3 × ℝ)
      infer_instance
  | incomingCylinder =>
      change BorelSpace (UnitS3 × ℝ)
      infer_instance

def physicalProjection (part : AuxiliaryComponent) :
    Carrier x d hn part → PhysicalCarrier x d part := by
  cases part with
  | outgoingCap => exact outgoingNativeToPhysical x d n hn
  | incomingCap => exact P037IncomingGeometry.physicalProjection x d n
  | outgoingCylinder => exact Prod.map (outgoingBoundaryPhysicalProjection x d n) (id : ℝ → ℝ)
  | incomingCylinder => exact Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ)

def physicalMeasure (part : AuxiliaryComponent) : Measure (PhysicalCarrier x d part) := by
  cases part with
  | outgoingCap => exact actualGG40PhysicalSeamMeasure x d n hn S anchor G
  | incomingCap => exact P037IncomingMeasure.physicalMeasure x d n hn S hS
  | outgoingCylinder =>
      exact (outgoingPhysicalBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)
  | incomingCylinder =>
      exact (incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)

/- Both cap measures and both physical boundary factors retain the literal
normalizedCoverMeasure n. Thus the global 1/n is separate from every local
native chart-order factor. -/
abbrev atlas (part : AuxiliaryComponent) := auxiliaryRawAtlas x d n hn S hS anchor G part
abbrev metric (part : AuxiliaryComponent) := auxiliaryRawMetric x d n hn S hS anchor G part
abbrev fibres (part : AuxiliaryComponent) := nativeFibres x d S hS hAb anchor (atlas x d S hS anchor hn G part)
abbrev adjoint (part : AuxiliaryComponent) := nativeCoefficients x d S hS hAb anchor (atlas x d S hS anchor hn G part)
abbrev ordered (part : AuxiliaryComponent) (q : ℕ) :=
  nativeOrdered x d S hS hAb anchor (atlas x d S hS anchor hn G part) q
abbrev alternating (part : AuxiliaryComponent) (q : ℕ) :=
  nativeAlternating x d S hS hAb anchor (atlas x d S hS anchor hn G part) q

variable (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part

scoped instance alternatingCoreAdd (q : ℕ) : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeAlternating (A).dimension q (V i))
      (alternating x d S hS hAb anchor hn G part q).toNativeLinearTransport) := by
  letI (i : (A).Chart) : AddCommGroup (NativeAlternating (A).dimension q (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeAlternating (A).dimension q (V i))).toAddCommGroup
  exact Submodule.addCommGroup _
scoped instance orderedCoreAdd (q : ℕ) : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered (A).dimension q (V i))
      (ordered x d S hS hAb anchor hn G part q).toNativeLinearTransport) := by
  letI (i : (A).Chart) : AddCommGroup (NativeOrdered (A).dimension q (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered (A).dimension q (V i))).toAddCommGroup
  exact Submodule.addCommGroup _

/- This is the original globalSignedCompatible submodule, not merely
local order-one equivariance on the raw atlas. -/
def physicalSubmodule (q : ℕ) : Submodule ℝ
    (NativeCompactCore.Core A (fun i => NativeAlternating (A).dimension q (V i))
      (alternating x d S hS hAb anchor hn G part q).toNativeLinearTransport) := by
  cases part with
  | outgoingCap => exact outgoingCapPhysicalCore x d S hS hAb anchor D26 hn G q
  | incomingCap => exact incomingCapPhysicalCore x d S hS hAb anchor D26 hn G q
  | outgoingCylinder => exact outgoingCylinderPhysicalCore x d S hS hAb anchor D26 hn q
  | incomingCylinder => exact incomingCylinderPhysicalCore x d S hS hAb anchor D26 q

abbrev Core (q : ℕ) := physicalSubmodule x d S hS hAb anchor D26 hn G part q
scoped instance coreAdd (q : ℕ) : AddCommGroup (Core x d S hS hAb anchor D26 hn G part q) :=
  Submodule.addCommGroup _
scoped instance coreModule (q : ℕ) : Module ℝ (Core x d S hS hAb anchor D26 hn G part q) := inferInstance

def orderedReadout (q : ℕ) : Core x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeOrdered (A).dimension q (V i))
      (ordered x d S hS hAb anchor hn G part q).toNativeLinearTransport :=
  (alternatingCoreToOrdered
    (alternating x d S hS hAb anchor hn G part q)
    (ordered x d S hS hAb anchor hn G part q)).comp
    (physicalSubmodule x d S hS hAb anchor D26 hn G part q).subtype

def connection : LocalConnectionCoefficients A V where
  coefficient := flatCoefficients x d S hS hAb anchor A
  christoffel := P026LC.nativeLC A g

theorem connection_coefficient_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((connection x d S hS hAb anchor hn G part).coefficient i) ((A).domain i) :=
  contDiffOn_const

theorem connection_christoffel_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((connection x d S hS hAb anchor hn G part).christoffel i) ((A).domain i) :=
  P026LC.nativeLC_smooth A g i

/- I02 already inserts the chart-order divisor. This density is therefore
the unnormalized upstairs metric density. The global finite-cover 1/n
is retained separately in PhysicalNorm, not canceled against chart order. -/
def rawDensity (i : (A).Chart) (z : (A).Model) : ℝ :=
  Real.sqrt (Matrix.det (fun a b : Fin (A).dimension =>
    (g).tensor i z (EuclideanSpace.basisFun (Fin (A).dimension) ℝ a)
      (EuclideanSpace.basisFun (Fin (A).dimension) ℝ b)))

/- Named, fully typed versions of the literal physical jet pairings keep
the original data fixed while avoiding repeated dependent inference inside
the receiving record. The weight is supplied by its actual core multiplier. -/
def nativePhysicalPairing (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q)
    (i : (A).Chart) (z : (A).Model) : ℝ :=
  (Nat.factorial q : ℝ)⁻¹ * nativeJetPairing («A» := A) («V» := V) («B» := B)
    (q := q) (Rq := ordered x d S hS hAb anchor hn G part q)
    (connection x d S hS hAb anchor hn G part) g
    (orderedReadout x d S hS hAb anchor D26 hn G part q a)
    (orderedReadout x d S hS hAb anchor D26 hn G part q b) m i z



#print axioms orderedReadout
#print axioms nativePhysicalPairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
