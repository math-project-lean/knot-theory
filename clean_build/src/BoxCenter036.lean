import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036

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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

def boxStart (E : E4 ≃L[ℝ] N.Model) (c : E4) (r : ℝ) : N.Model :=
  E (SC25.centeredCubeOrigin c r)

def boxSlope (E : E4 ≃L[ℝ] N.Model) (r : ℝ) : IF01.Coordinates 4 →L[ℝ] N.Model :=
  E.toContinuousLinearMap.comp ((2 * r) • SC25.coordinatesToE4)

private def box_mid : IF01.Coordinates 4 := fun _ => (1 : ℝ) / 2

private theorem box_mid_interior :
    box_mid ∈ interior (Icc (0 : IF01.Coordinates 4) 1) := by
  let W : Set (IF01.Coordinates 4) :=
    ⋂ j : Fin 4, (fun y : IF01.Coordinates 4 => y j) ⁻¹' Ioo (0 : ℝ) 1
  have hW : IsOpen W := isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hSub : W ⊆ Icc (0 : IF01.Coordinates 4) 1 := by
    intro y hy
    have h (j : Fin 4) : y j ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hy j
    exact ⟨fun j => (h j).1.le, fun j => (h j).2.le⟩
  apply interior_maximal hSub hW
  apply mem_iInter.mpr
  intro j
  change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
  constructor <;> norm_num

private theorem box_at_mid (E : E4 ≃L[ℝ] N.Model) (c : E4) (r : ℝ) :
    boxStart (N:=N) E c r + boxSlope (N:=N) E r box_mid = E c := by
  have hMid : box_mid = (1 / 2 : ℝ) • (fun _ : Fin 4 => (1 : ℝ)) := by
    funext j
    simp [box_mid, Pi.smul_apply]
  have hScale : (2 * r) • SC25.coordinatesToE4 box_mid =
      ((2 * r) / 2) • SC25.coordinatesToE4 (fun _ => 1) := by
    rw [hMid, map_smul, smul_smul]
    congr 1 <;> ring
  change E (SC25.centeredCubeOrigin c r) + E ((2 * r) • SC25.coordinatesToE4 box_mid) = E c
  rw [hScale, ← map_add]
  exact congrArg (fun z : E4 => E z) (SC25.centeredCube_affineCenter c r)

theorem center_inside (E : E4 ≃L[ℝ] N.Model) (c : E4) (r : ℝ) :
    ∃ y ∈ interior (Icc (0 : IF01.Coordinates 4) 1),
      boxStart (N:=N) E c r + boxSlope (N:=N) E r y = E c :=
  ⟨box_mid, box_mid_interior, box_at_mid E c r⟩

theorem small_center (N : NativeAtlasData M) (i : N.Chart)
    (E : E4 ≃L[ℝ] N.Model) (c : E4) (hc : E c ∈ N.domain i) :
    ∃ r : ℝ, 0 < r ∧
      ∃ hm : MapsTo (fun y => boxStart (N:=N) E c r + boxSlope (N:=N) E r y)
          (Icc 0 1) (N.domain i),
        MapsTo (boxMap N i (boxStart (N:=N) E c r) (boxSlope (N:=N) E r) hm)
          PD06.wall {N.projection i (E c)}ᶜ := by
  classical
  letI : NeZero (N.order i) := ⟨(N.order_pos i).ne'⟩
  let orbit : Set N.Model := Set.range (fun k : ZMod (N.order i) => N.deck i k (E c))
  let removed : Set N.Model := orbit \ {E c}
  have hFinite : removed.Finite :=
    (Set.finite_range (fun k : ZMod (N.order i) => N.deck i k (E c))).subset sdiff_subset
  let W := N.domain i \ removed
  have hW : IsOpen W := (N.domain_open i).sdiff hFinite.isClosed
  have hcW : E c ∈ W := ⟨hc, by simp [removed]⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcW)

  let F := E.toContinuousLinearMap.comp SC25.coordinatesToE4
  let I : Set (IF01.Coordinates 4) := Icc 0 1
  have hI : IsCompact I := isCompact_Icc
  have hF : Continuous (fun y : IF01.Coordinates 4 => F (y - box_mid)) :=
    F.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨K, hK⟩ := hI.exists_bound_of_continuousOn hF.continuousOn
  let D := max 1 K
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  have hBound (y) (hy : y ∈ I) : ‖F (y - box_mid)‖ ≤ D :=
    (hK y hy).trans (le_max_right 1 K)
  let r := ε / (4 * D)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hD)
  let P (y : IF01.Coordinates 4) := boxStart (N:=N) E c r + boxSlope (N:=N) E r y
  have hSlope (y : IF01.Coordinates 4) : boxSlope (N:=N) E r y = (2 * r) • F y := by
    change E ((2 * r) • SC25.coordinatesToE4 y) = (2 * r) • E (SC25.coordinatesToE4 y)
    exact map_smul E _ _
  have hMove (y : IF01.Coordinates 4) : P y - E c = (2 * r) • F (y - box_mid) := by
    change boxStart (N:=N) E c r + boxSlope (N:=N) E r y - E c = _
    rw [← box_at_mid E c r, hSlope y, hSlope box_mid, map_sub, smul_sub] <;> abel
  have hInside (y : IF01.Coordinates 4) (hy : y ∈ I) : P y ∈ W := by
    apply hBall
    rw [Metric.mem_ball, dist_eq_norm, hMove, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) hr)]
    calc
      (2 * r) * ‖F (y - box_mid)‖ ≤ (2 * r) * D :=
        mul_le_mul_of_nonneg_left (hBound y hy) (by positivity)
      _ = ε / 2 := by dsimp only [r]; field_simp [hD.ne'] <;> ring
      _ < ε := half_lt_self hε
  let hm : MapsTo P I (N.domain i) := fun y hy => (hInside y hy).1
  refine ⟨r, hr, hm, ?_⟩

  intro z hz
  let x := SC25.centeredUnitClamp z
  have hx : x ∈ I := SC25.unitClamp_mem 4 _
  have hxW : P x ∈ W := hInside x hx
  change N.projection i (P x) ≠ N.projection i (E c)
  intro he
  obtain ⟨k, hk⟩ := (N.projection_fibres i (E c) (P x) hc hxW.1).mp he.symm
  have hCenter : P x = E c := by
    by_contra hne
    exact hxW.2 ⟨⟨k, hk⟩, hne⟩
  have hZero : (2 * r) • F (x - box_mid) = 0 :=
    (hMove x).symm.trans (sub_eq_zero.mpr hCenter)
  have hFZero : F (x - box_mid) = 0 :=
    (smul_eq_zero.mp hZero).resolve_left (mul_ne_zero (by norm_num) hr.ne')
  have hCoordZero : SC25.coordinatesToE4 (x - box_mid) = 0 := by
    apply E.injective
    rw [map_zero]
    exact hFZero
  have hXZero : x - box_mid = 0 := by
    funext j
    exact congrArg (fun y : E4 => y.ofLp j) hCoordZero
  have hxMid : x = box_mid := sub_eq_zero.mp hXZero
  obtain ⟨j, hj⟩ := hz
  have hjMid : x j = (1 : ℝ) / 2 := congrFun hxMid j
  change min 1 (max 0 ((z.ofLp j + 1) / 2)) = (1 : ℝ) / 2 at hjMid
  rcases hj with hneg | hpos
  · rw [hneg] at hjMid
    norm_num at hjMid
  · rw [hpos] at hjMid
    norm_num at hjMid

#print axioms boxStart
#print axioms boxSlope
#print axioms center_inside
#print axioms small_center

end Knot036.Box

end
