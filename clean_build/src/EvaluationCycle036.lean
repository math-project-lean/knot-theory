import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import FinitePositive036
import CoherentSign036
import VolumeWitness036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (I : OX04Input N) (D : OX04DRInput N I) (d4 : N.dimension = 4)
    (z : ↥(((nativeSSet N).chainComplex rationalCoeff).cycles 4))
local notation "z₀" => nativeCycleImage N 4 z
local notation "z₁" => ((((Singular (Y:=M)).chainComplex rationalCoeff).iCycles 4).hom (z₀))
local notation "z₂" => ((((nativeSSet N).chainComplex rationalCoeff).iCycles 4).hom z)

theorem cycle_native : z₁ ∈ lifted N 4 := by
  refine ⟨z₂,?_⟩
  exact (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (inclusion (nativeSingular N)) 4) z).symm

theorem topEval_actual (a : InvariantForm N 4) :
    topEval I D d4 (z₁) a = ((integration N I 4 a).hom (z₂)).re := by
  have h : ((inclusion (nativeSingular N)).f 4).hom (z₂) = z₁ :=
    (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (inclusion (nativeSingular N)) 4) z).symm
  unfold topEval
  rw [← h, ← asCochain_read I D d4 a]
  rfl

theorem cycle_is_closed :
    (((nativeSSet N).chainComplex rationalCoeff).d 4 3).hom (z₂) = 0 := by
  have h := ConcreteCategory.congr_hom
    (((nativeSSet N).chainComplex rationalCoeff).iCycles_d 4 3) z
  exact h

#print axioms cycle_native
#print axioms topEval_actual
#print axioms cycle_is_closed
end Knot036.Box
end
