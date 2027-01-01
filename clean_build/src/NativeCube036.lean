import ProjectedHomotopy036
import SC25CenteredCubeGeometry
import PrismAffine036
import ExtendScalar036
import LiftCycle036
import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
noncomputable section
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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

variable (N : NativeAtlasData M) (i : N.Chart) (b : N.Model)
    (L : IF01.Coordinates 4 →L[ℝ] N.Model)
    (hm : MapsTo (fun y => b + L y) (Icc 0 1) (N.domain i))

def boxMap : C(E4, M) := by
  refine ⟨(fun z => N.projection i (b + L (SC25.centeredUnitClamp z))), ?_⟩
  exact (N.projection_continuous i).comp_continuous
    (continuous_const.add (L.continuous.comp SC25.centeredUnitClamp_continuous))
    (fun z => hm (unitClamp_mem 4 _))

def chamber (π : Equiv.Perm (Fin 4)) : Simp M 4 :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋4⦌)).symm
    ((boxMap N i b L hm).comp (PD04.fourOriginal π))

theorem chamber_read (π : Equiv.Perm (Fin 4)) (w : Convexity.StdSimplex ℝ (Fin (4+1))) :
    spl (chamber N i b L hm π) w =
      N.projection i (b + L (originalChamberDerivative π (barycentricTail 4 w))) := by
  rw [spl,chamber,Equiv.apply_symm_apply]
  have he := (congrArg SC25.centeredUnitClamp (PD04.signed_cube_realization π w)).trans
    (SC25.centeredUnitClamp_cube π w)
  k036_done congrArg (fun y => N.projection i (b + L y)) he

def boxChain : Ch M 4 :=
  ∑ π : Equiv.Perm (Fin 4), (π.sign : ℤ) • cell (chamber N i b L hm π) (ULift.up 1)

def formOnBox (a : InvariantForm N 4) (y : IF01.Coordinates 4) :=
  (a.coefficient i (b + L y)).compContinuousLinearMap L

theorem smooth_chamber (π : Equiv.Perm (Fin 4)) :
    chamber N i b L hm π ∈ (nativeSingular N).obj (Opposite.op ⦋4⦌) := by
  let F := fun y : Fin (4+1) → ℝ =>
    b + L (originalChamberDerivative π (fun j => y j.succ))
  have ht : ContDiff ℝ ∞ (fun y : Fin (4+1) → ℝ => (fun j : Fin 4 => y j.succ)) := by
    exact contDiff_pi.mpr (fun j => contDiff_apply ℝ ℝ j.succ)
  have hF : ContDiff ℝ ∞ F := contDiff_const.add
    (L.contDiff.comp ((originalChamberDerivative π).contDiff.comp ht))
  intro z
  refine ⟨i,F ⁻¹' N.domain i,(N.domain_open i).preimage hF.continuous,?_, F,
    hF.contDiffOn, fun _ h => h, fun w _ => (chamber_read N i b L hm π w).symm⟩
  exact hm (originalChamber_mem_cube π _ (barycentricTail_mem 4 z))

theorem native_box : boxChain N i b L hm ∈ lifted N 4 := by
  exact Submodule.sum_mem _ fun π _ => (lifted N 4).toAddSubgroup.zsmul_mem
    (cell_fits _ _ (smooth_chamber N i b L hm π) _) _

#print axioms boxMap
#print axioms chamber
#print axioms chamber_read
#print axioms boxChain
#print axioms formOnBox
#print axioms smooth_chamber
#print axioms native_box
end Knot036.Box
end
