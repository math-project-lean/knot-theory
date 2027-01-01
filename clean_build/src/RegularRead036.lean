import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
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

variable {M : Type} [TopologicalSpace M] [T2Space M]

theorem frame_post (k : OpenPartialHomeomorph M E4) (p : M) (hp : p ∈ k.source)
    (c : E4) (r : ℝ) (hr : 0 < r) (hz : p ∈ (zoom k c r hr).source) :
    PD05.physicalChartToZero 4 k p hp =
      PD05.physicalChartToZero 4 (zoom k c r hr) p hz := by
  let L : E4 →L[ℝ] E4 := r⁻¹ • ContinuousLinearMap.id ℝ E4
  have hh : HasFDerivAt (fun y : E4 => r⁻¹ • (y-c)) L (k p) :=
    ((hasFDerivAt_id (𝕜:=ℝ) (k p)).sub_const c).const_smul r⁻¹
  have he : HasFDerivAt (PD05.actualRelativeChartOverlap k (zoom k c r hr)) L (k p) := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [k.open_target.mem_nhds (k.map_source hp)] with y hy
    change zoom k c r hr (k.symm y) = _
    rw [zoom_apply,k.right_inv hy]
  refine PD06.pointRead_eq_of_positive4 k (zoom k c r hr) p hp hz he.differentiableAt ?_
  rw [he.fderiv]
  change 0 < LinearMap.det (r⁻¹ • LinearMap.id (R:=ℝ) (M:=E4))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos (inv_pos.mpr hr) _

theorem regular_jump (k : OpenPartialHomeomorph M E4) (p : M) (hp : p ∈ k.source)
    (e : OpenPartialHomeomorph M E4) (he : p ∈ e.source)
    (hk : PD05.physicalChartToZero 4 e p he = PD05.physicalChartToZero 4 k p hp)
    (c : E4) (hkc : k p = c) (r : ℝ) (hr : 0 < r)
    (hbox : ∀ v : PD04.V 4, (show C(E4,E4) from PD06.clamped4) v ∈ (zoom k c r hr).target)
    (f : C(E4,M)) (hf : f = SC25.originalClampedChartCube (zoom k c r hr) hbox) :
    ∃ hw : MapsTo f PD06.wall {p}ᶜ, jump p e he f hw = 1 := by
  subst f
  have hz : p ∈ (zoom k c r hr).source := by rw [zoom_source]; exact hp
  have hc : zoom k c r hr p = 0 := by rw [zoom_apply, hkc, sub_self, smul_zero]
  have hi (j : Fin 4) : |(zoom k c r hr p) j| < 1 := by simp [hc]
  have hw := SC25.originalClampedChartCube_avoids _ hbox p hz hi
  refine ⟨hw,jump_one p e he _ hw ?_⟩
  have hh := SC25.originalClampedChartCube_positive _ hbox p hz hi
  rw [← frame_post k p hp c r hr hz,← hk] at hh
  rw [PD05.actualPhysicalChartNormalizingIso_hom]
  exact hh

#print axioms frame_post
#print axioms regular_jump
end Knot036.Box
end
