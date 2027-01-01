import SC25RationalImageCycle
import SC25PositiveScalarLocal
import SC25BoundaryClockGerm
import OutgoingRetainedCross
import TopPatch036
import TopAdditive036
import OffEvaluation036
import RelativeSpan036
import MapEvaluation036
import NativeComparison036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036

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

private def zoomAffine (c : E4) (r : ℝ) (hr : 0 < r) : E4 ≃ₜ E4 where
  toFun v := r⁻¹ • (v - c)
  invFun v := c + r • v
  left_inv := by
    intro v
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  right_inv := by
    intro v
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def zoom (k : OpenPartialHomeomorph M E4) (c : E4) (r : ℝ) (hr : 0 < r) :
    OpenPartialHomeomorph M E4 :=
  k.trans (zoomAffine c r hr).toOpenPartialHomeomorph

theorem zoom_source (k : OpenPartialHomeomorph M E4) (c : E4) (r : ℝ) (hr : 0 < r) :
    (zoom k c r hr).source = k.source := by
  rw [zoom, OpenPartialHomeomorph.trans_source]
  change k.source ∩ (k : M → E4) ⁻¹' (Set.univ : Set E4) = k.source
  simp

theorem zoom_apply (k : OpenPartialHomeomorph M E4) (c : E4) (r : ℝ) (hr : 0 < r)
    (p : M) : zoom k c r hr p = r⁻¹ • (k p - c) :=
  rfl

theorem zoom_symm_apply (k : OpenPartialHomeomorph M E4) (c : E4) (r : ℝ) (hr : 0 < r)
    (v : E4) : (zoom k c r hr).symm v = k.symm (c + r • v) :=
  rfl

private theorem zoom_target_mem (k : OpenPartialHomeomorph M E4) (c : E4) (r : ℝ)
    (hr : 0 < r) (v : E4) : v ∈ (zoom k c r hr).target ↔ c + r • v ∈ k.target := by
  rw [zoom, OpenPartialHomeomorph.trans_target]
  change v ∈ (Set.univ : Set E4) ∩ (fun w : E4 => c + r • w) ⁻¹' k.target ↔
    c + r • v ∈ k.target
  simp

private def zoomCubeDisplacement (y : IF01.Coordinates 4) : E4 :=
  (2 : ℝ) • SC25.coordinatesToE4 y - SC25.coordinatesToE4 (fun _ => 1)

private theorem zoom_cube_point (c : E4) (r : ℝ) (y : IF01.Coordinates 4) :
    SC25.centeredCubeOrigin c r + (2 * r) • SC25.coordinatesToE4 y =
      c + r • zoomCubeDisplacement y := by
  have hCenter := SC25.centeredCube_affineCenter c r
  change SC25.centeredCubeOrigin c r + ((2 * r) / 2) • SC25.coordinatesToE4 (fun _ => 1) = c
    at hCenter
  rw [show (2 * r) / 2 = r by ring] at hCenter
  rw [zoomCubeDisplacement, smul_sub, smul_smul, mul_comm r 2, eq_sub_iff_add_eq.mpr hCenter] <;> abel

private theorem zoom_cube_clamped (c : E4) (r : ℝ) (z : E4) :
    SC25.centeredCubeOrigin c r + (2 * r) • SC25.coordinatesToE4 (SC25.centeredUnitClamp z) =
      c + r • (show C(E4,E4) from PD06.clamped4) z := by
  rw [SC25.centeredUnitClamp_affine, SC25.centeredCube_affineCenter, show (2 * r) / 2 = r by ring] <;> rfl

theorem clamped_seed (E : E4 ≃L[ℝ] N.Model) (i : N.Chart) (c : E4)
    (hc : E c ∈ N.domain i) (k : OpenPartialHomeomorph M E4) (hk : c ∈ k.target)
    (hread : ∀ᶠ y in 𝓝 c, k.symm y = N.projection i (E y)) :
    ∃ (r : ℝ) (hr : 0 < r)
      (hm : MapsTo (fun y => boxStart (N:=N) E c r + boxSlope (N:=N) E r y)
        (Icc 0 1) (N.domain i))
      (hbox : ∀ v : PD04.V 4, (show C(E4,E4) from PD06.clamped4) v ∈ (zoom k c r hr).target),
      boxMap N i (boxStart (N:=N) E c r) (boxSlope (N:=N) E r) hm =
        SC25.originalClampedChartCube (zoom k c r hr) hbox := by
  let U : Set E4 :=
    {y | y ∈ k.target ∧ E y ∈ N.domain i ∧ k.symm y = N.projection i (E y)}
  have hTarget : ∀ᶠ y in 𝓝 c, y ∈ k.target := k.open_target.mem_nhds hk
  have hDomain : ∀ᶠ y in 𝓝 c, E y ∈ N.domain i :=
    ((N.domain_open i).preimage E.continuous).mem_nhds hc
  have hU : U ∈ 𝓝 c := hTarget.and (hDomain.and hread)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hU
  let I : Set (IF01.Coordinates 4) := Icc 0 1
  have hI : IsCompact I := isCompact_Icc
  have hCont : Continuous zoomCubeDisplacement := by
    unfold zoomCubeDisplacement
    fun_prop
  obtain ⟨D₀, hD₀⟩ := hI.exists_bound_of_continuousOn hCont.continuousOn
  let D := max 1 D₀
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 D₀)
  let r := ε / (2 * D)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hD)
  let P₀ (y : IF01.Coordinates 4) :=
    SC25.centeredCubeOrigin c r + (2 * r) • SC25.coordinatesToE4 y
  have hNear (y : IF01.Coordinates 4) (hy : y ∈ I) : P₀ y ∈ U := by
    apply hBall
    change P₀ y ∈ Metric.ball c ε
    rw [show P₀ y = c + r • zoomCubeDisplacement y from zoom_cube_point c r y,
      Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    calc
      r * ‖zoomCubeDisplacement y‖ ≤ r * D :=
        mul_le_mul_of_nonneg_left ((hD₀ y hy).trans (le_max_right 1 D₀)) hr.le
      _ = ε / 2 := by dsimp only [r]; field_simp [hD.ne'] <;> ring
      _ < ε := half_lt_self hε
  have hBoxRead (y : IF01.Coordinates 4) :
      boxStart (N:=N) E c r + boxSlope (N:=N) E r y = E (P₀ y) := by
    change E (SC25.centeredCubeOrigin c r) + E ((2 * r) • SC25.coordinatesToE4 y) =
      E (SC25.centeredCubeOrigin c r + (2 * r) • SC25.coordinatesToE4 y)
    exact (map_add E _ _).symm
  let hm : MapsTo (fun y => boxStart (N:=N) E c r + boxSlope (N:=N) E r y) I (N.domain i) :=
    fun y hy => by dsimp only; rw [hBoxRead]; exact (hNear y hy).2.1
  have hClamp (v : E4) : c + r • (show C(E4,E4) from PD06.clamped4) v ∈ U := by
    rw [← zoom_cube_clamped c r v]
    exact hNear (SC25.centeredUnitClamp v) (SC25.unitClamp_mem 4 _)
  have hbox (v : PD04.V 4) : (show C(E4,E4) from PD06.clamped4) v ∈ (zoom k c r hr).target :=
    (zoom_target_mem k c r hr _).mpr (hClamp v).1
  refine ⟨r, hr, hm, hbox, ?_⟩
  apply ContinuousMap.ext
  intro v
  change N.projection i (boxStart (N:=N) E c r +
    boxSlope (N:=N) E r (SC25.centeredUnitClamp v)) = (zoom k c r hr).symm ((show C(E4,E4) from PD06.clamped4) v)
  rw [zoom_symm_apply, hBoxRead]
  change N.projection i (E (SC25.centeredCubeOrigin c r +
    (2 * r) • SC25.coordinatesToE4 (SC25.centeredUnitClamp v))) =
      k.symm (c + r • (show C(E4,E4) from PD06.clamped4) v)
  rw [zoom_cube_clamped]
  exact (hClamp v).2.2.symm

#print axioms zoom
#print axioms zoom_source
#print axioms zoom_apply
#print axioms zoom_symm_apply
#print axioms clamped_seed

end Knot036.Box

end
