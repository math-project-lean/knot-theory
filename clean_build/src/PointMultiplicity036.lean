import SC25RationalImageCycle
import SC25BoundaryClockGerm
import OutgoingRetainedCross
import MapEvaluation036
import NativeComparison036
import BoxInteger036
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

open DG01.RationalCap

def jump (p : M) (e : OpenPartialHomeomorph M E4) (hp : p ∈ e.source) [T2Space M]
    (f : C(E4,M)) (hw : MapsTo f PD06.wall {p}ᶜ) : ℤ := by
  let T := PD05.actualPhysicalChartNormalizingIso 4 e p hp
  exact (Classical.choose PD04.four_true_local_calibration)
    (T.hom.hom (integralRelativeHomologyMap 4 f hw PD06.wallCubeClass))

theorem jump_value (p : M) (e : OpenPartialHomeomorph M E4) (hp : p ∈ e.source)
    [T2Space M] (f : C(E4,M)) (hw : MapsTo f PD06.wall {p}ᶜ) :
    integralRelativeHomologyMap 4 f hw PD06.wallCubeClass =
      jump p e hp f hw • (PD05.actualPhysicalChartNormalizingIso 4 e p hp).inv.hom PD04.literalFourClass := by
  let T := PD05.actualPhysicalChartNormalizingIso 4 e p hp
  let z := integralRelativeHomologyMap 4 f hw PD06.wallCubeClass
  have h := (Classical.choose_spec PD04.four_true_local_calibration).2 (T.hom.hom z)
  have h1 := congrArg T.inv.hom h
  rw [map_zsmul] at h1
  have he : T.inv.hom (T.hom.hom z) = z := ConcreteCategory.congr_hom T.hom_inv_id z
  unfold jump
  exact he.symm.trans h1

theorem jump_one (p : M) (e : OpenPartialHomeomorph M E4) (hp : p ∈ e.source)
    [T2Space M] (f : C(E4,M)) (hw : MapsTo f PD06.wall {p}ᶜ)
    (he : (PD05.actualPhysicalChartNormalizingIso 4 e p hp).hom.hom
      (integralRelativeHomologyMap 4 f hw PD06.wallCubeClass) = PD04.literalFourClass) :
    jump p e hp f hw = 1 := by
  unfold jump
  dsimp only
  rw [he]
  exact (Classical.choose_spec PD04.four_true_local_calibration).1

theorem marked_cube (p : M) (hw : MapsTo (boxMap N i b L hm) PD06.wall {p}ᶜ) :
    let Z := rationalImageCycle 4 (boxMap N i b L hm) hw PD06.wallCubeCycle
    (((qSubsetPair {p}ᶜ).chainComplex DG01.coeff).iCycles 4).hom Z =
      ((qSubsetπ {p}ᶜ).f 4).hom (boxChain N i b L hm) := by
  have ht := rationalImageCycle_value 4 (boxMap N i b L hm) hw PD06.wallCubeCycle
    PD06.fourActual originalWallCubeCycle_value
  rw [basis_box N i b L hm]
  k036_done ht

#print axioms jump
#print axioms jump_value
#print axioms jump_one
#print axioms marked_cube
end Knot036.Box
end
