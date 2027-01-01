import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22PuncturedHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22PositiveDeck
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledLoops
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeLoopFilling
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapCyclicCover SourceCapCyclicMonodromy SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapCyclicFibers
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open Geometry.GG20 Geometry.GG22

structure GG22LoopData (x : TargetSpectralPoint) (d : SourceWorkingDisk x) where
  verified_actualBoundaryCover_readback (n : ℕ) (e : ActualBoundaryCover x d n) :
    capCyclicCoverProjection x d n (actualBoundaryCoverCap x d n e)=
      sourceCapBoundaryInclusion x d (actualBoundaryCoverProjection x d n e)
  verified_actualBoundaryCoverBasepoint_projection (n : ℕ) :
    actualBoundaryCoverProjection x d n (actualBoundaryCoverBasepoint x d n)=actualBoundaryBase x d
  verified_projectedBoundaryLinking_mod_zero (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    (projectedBoundaryLinking x d n a gamma : ZMod n)=0
  verified_projectedBoundaryLinking_multiple (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    ∃ k : ℤ, projectedBoundaryLinking x d n a gamma=(n:ℤ)*k
  verified_actualBoundaryLoop_lift (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma : Path (actualBoundaryCoverProjection x d n a) (actualBoundaryCoverProjection x d n a))
    (hzero : ((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) (FundamentalGroup.fromPath ⟦gamma⟧)) : ℤ) : ZMod n)=0) :
    ∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma
  verified_actualBoundaryLoop_lift_iff (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma : Path (actualBoundaryCoverProjection x d n a) (actualBoundaryCoverProjection x d n a)) :
    (∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma) ↔
    (((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) (FundamentalGroup.fromPath ⟦gamma⟧)) : ℤ) : ZMod n)=0)
  verified_actualBoundary_subgroup_eq_kernel (n : ℕ) (a : ActualBoundaryCover x d n) :
    (FundamentalGroup.map (actualBoundaryCoverProjection x d n) a).range =
      (actualBoundaryModuloCharacter x d n a).ker
  verified_actualBoundaryPositiveClass_linking :
    originalBoundaryCapInteger x d (actualBoundaryBase x d) (actualBoundaryPositiveClass x d)=
      Multiplicative.ofAdd (1:ℤ)
  verified_actualBoundaryPositive_power_lifts (n : ℕ) :
    (actualBoundaryPositiveClass x d)^n ∈
      (FundamentalGroup.map (actualBoundaryCoverProjection x d n) (actualBoundaryCoverBasepoint x d n)).range
  verified_actualBoundaryPositiveDeck_projection (n : ℕ) (a : ActualBoundaryCover x d n) :
    actualBoundaryCoverProjection x d n (actualBoundaryPositiveDeck x d n a)=
      actualBoundaryCoverProjection x d n a
  verified_actualBoundaryPositiveDeck_cap (n : ℕ) (a : ActualBoundaryCover x d n) :
    actualBoundaryCoverCap x d n (actualBoundaryPositiveDeck x d n a)=
      capPositiveDeck x d n (actualBoundaryCoverCap x d n a)
  verified_actualBoundaryPositiveDeck_coordinate_add_one (n : ℕ)
    (a : (actualBoundaryCoverProjection x d n) ⁻¹' {actualBoundaryBase x d}) :
    capCyclicBaseCoordinate x d n (actualBoundaryBaseFiberToCap x d n (actualBoundaryPositiveDeckFiber x d n a))=
      capCyclicBaseCoordinate x d n (actualBoundaryBaseFiberToCap x d n a)+1
  verified_projectedBoundaryLinking_homotopy (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma delta : Path a a) (h : gamma.Homotopic delta) :
    projectedBoundaryLinking x d n a gamma=projectedBoundaryLinking x d n a delta
  verified_actualBoundaryLoop_lift_homotopy (n : ℕ) (a : ActualBoundaryCover x d n)
    (gamma delta : Path (actualBoundaryCoverProjection x d n a)
      (actualBoundaryCoverProjection x d n a)) (h : gamma.Homotopic delta) :
    (∃ Gamma : Path a a, Gamma.map (actualBoundaryCoverProjection x d n).continuous=gamma) ↔
    (∃ Delta : Path a a, Delta.map (actualBoundaryCoverProjection x d n).continuous=delta)

def GG22LoopData.ofOriginal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : GG22LoopData x d where
  verified_actualBoundaryCover_readback := Geometry.GG22.actualBoundaryCover_readback x d
  verified_actualBoundaryCoverBasepoint_projection := Geometry.GG22.actualBoundaryCoverBasepoint_projection x d
  verified_projectedBoundaryLinking_mod_zero := Geometry.GG22.projectedBoundaryLinking_mod_zero x d
  verified_projectedBoundaryLinking_multiple := Geometry.GG22.projectedBoundaryLinking_multiple x d
  verified_actualBoundaryLoop_lift := Geometry.GG22.actualBoundaryLoop_lift x d
  verified_actualBoundaryLoop_lift_iff := Geometry.GG22.actualBoundaryLoop_lift_iff x d
  verified_actualBoundary_subgroup_eq_kernel := Geometry.GG22.actualBoundary_subgroup_eq_kernel x d
  verified_actualBoundaryPositiveClass_linking := Geometry.GG22.actualBoundaryPositiveClass_linking x d
  verified_actualBoundaryPositive_power_lifts := Geometry.GG22.actualBoundaryPositive_power_lifts x d
  verified_actualBoundaryPositiveDeck_projection := Geometry.GG22.actualBoundaryPositiveDeck_projection x d
  verified_actualBoundaryPositiveDeck_cap := Geometry.GG22.actualBoundaryPositiveDeck_cap x d
  verified_actualBoundaryPositiveDeck_coordinate_add_one := Geometry.GG22.actualBoundaryPositiveDeck_coordinate_add_one x d
  verified_projectedBoundaryLinking_homotopy := Geometry.GG22.projectedBoundaryLinking_homotopy x d
  verified_actualBoundaryLoop_lift_homotopy := Geometry.GG22.actualBoundaryLoop_lift_homotopy x d

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22LoopData.ofOriginal
