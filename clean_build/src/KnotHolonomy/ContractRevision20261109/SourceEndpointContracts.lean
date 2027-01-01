import KnotHolonomy.ContractRevision20261028.EndpointIndexContracts
import KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants

noncomputable section
set_option autoImplicit false

set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ContractRevision20261024.SourcePairingTranspose
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

export KnotHolonomy.ContractRevision20261028.EndpointIndexContracts
  (TopologyData AbelianBoundary withWeight)

/-- The actual positive-chart SOURCE knot, with no reflection or new knot input. -/
def sourceKnot (x : TargetSpectralPoint) : Knot :=
  KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualKnot x.m

/-- All representatives and original immersed disks of this SOURCE class.
There is no conversion from an old mirrored working disk in this definition. -/
structure SourceWorkingDisk (x : TargetSpectralPoint) where
  representative : Representative
  knot_eq : KnotHolonomy.Unknotting.KnotType.mk representative = sourceKnot x
  disk : ImmersedDisk representative

/-- Inertia of the independently generated actual positive SOURCE Gauss maps.
Neither the expected value nor the raw transpose is installed as a definition. -/
def SourceLTSignature (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : ℤ :=
  actualSourceLTSignature m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hm)
    (spectralUnit omega)
end KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
end
