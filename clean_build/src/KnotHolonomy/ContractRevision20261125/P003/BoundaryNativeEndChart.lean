import KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore

/-!
The actual native boundary tube, including its axis, expressed in one of
the original S normal charts. These are positive coordinate constructions.
A smooth lift through the radius-preserving n-cover is NOT inferred merely
from smoothness of the uncovered chart transition: that further geometric
step must use the original cone/product metric identities.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndChart
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open BoundaryConnectionRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- The original native full tube is inserted into the actual product end. -/
def endTubePoint (side : Bool) (t : Completion.PositiveTime) (x : Source) :
    Completion.Ambient d :=
  ASDGeometry.openEndMap (d := d) side
    (tubeMap (ASDGeometry.endKnot (K := K) side) x, t)

theorem endTubePoint_smooth (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime) :
    letI := G.ambientCharts
    ContMDiff sourceModel (𝓡 4) ∞ (endTubePoint (d := d) side t) := by
  let ambientCharts := G.ambientCharts
  cases side with
  | false =>
    exact G.innerOpenEnd_immersion.contMDiff.comp
      ((tubeMap_contMDiff _).prodMk contMDiff_const)
  | true =>
    exact G.outerOpenEnd_immersion.contMDiff.comp
      ((tubeMap_contMDiff _).prodMk contMDiff_const)

theorem endTubePoint_axis (side : Bool) (t : Completion.PositiveTime) (c : Circle) :
    endTubePoint (d := d) side t (c, (0 : E2)) =
      Completion.surfaceMap d (endSurfacePoint (d := d) side t c) := by
  rw [surfaceMap_endSurfacePoint]
  simp only [endTubePoint, tubeMap_zero]

theorem endTubePoint_surface_iff (G : Completion.Geometry d) (side : Bool)
    (t : Completion.PositiveTime) (x : Source)
    (hx : x ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side)) :
    endTubePoint (d := d) side t x ∈ range (Completion.surfaceMap d) ↔ x.2 = 0 := by
  have he : endTubePoint (d := d) side t x ∈ range (Completion.surfaceMap d) ↔
      tubeMap (ASDGeometry.endKnot (K := K) side) x ∈
        range (ASDGeometry.endKnot (K := K) side) := by
    cases side with
    | false =>
      change (tubeMap _ x, t) ∈ Completion.innerOpenEnd d ⁻¹'
        range (Completion.surfaceMap d) ↔ _
      rw [G.innerOpenEnd_surface_preimage]
      rfl
    | true =>
      change (tubeMap _ x, t) ∈ Completion.outerOpenEnd d ⁻¹'
        range (Completion.surfaceMap d) ↔ _
      rw [G.outerOpenEnd_surface_preimage]
      rfl
  rw [he]
  constructor
  · rintro ⟨c, hc⟩
    have hzero : (c, (0 : E2)) ∈
        (tubularHomeomorph (ASDGeometry.endKnot (K := K) side)).source := by
      change ‖(0 : E2)‖ < tubeRadius (ASDGeometry.endKnot (K := K) side)
      simpa only [norm_zero] using tubeRadius_pos (ASDGeometry.endKnot (K := K) side)
    have heq : x = (c, (0 : E2)) :=
      (tubularHomeomorph (ASDGeometry.endKnot (K := K) side)).injOn hx hzero
        (by simpa only [tubularHomeomorph_apply, tubeMap_zero] using hc.symm)
    exact congrArg Prod.snd heq
  · intro hz
    refine ⟨x.1, ?_⟩
    have hxp : x = (x.1, (0 : E2)) := Prod.ext rfl hz
    rw [hxp, tubeMap_zero]

def endChartDomain (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (t : Completion.PositiveTime) : Set Source :=
  BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side) ∩
    (endTubePoint (d := d) side t) ⁻¹' C.chart.target

def endChartCoordinates (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (t : Completion.PositiveTime) : Source → Model 4 :=
  C.chart.symm ∘ endTubePoint (d := d) side t

theorem endChartDomain_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime) :
    IsOpen (endChartDomain G C side t) := by
  let ambientCharts := G.ambientCharts
  exact (BoundaryFullCore.fullDomain_isOpen _).inter
    (C.chart.open_target.preimage (endTubePoint_smooth G side t).continuous)

theorem endChartCoordinates_smooth (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime) :
    ContMDiffOn sourceModel 𝓘(ℝ, Model 4) ∞ (endChartCoordinates G C side t)
      (endChartDomain G C side t) := by
  let ambientCharts := G.ambientCharts
  exact C.smooth_inverse.comp (endTubePoint_smooth G side t).contMDiffOn
    (fun _ hx => hx.2)

theorem endChartCoordinates_mem_source (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime)
    {x : Source} (hx : x ∈ endChartDomain G C side t) :
    endChartCoordinates G C side t x ∈ C.chart.source := C.chart.map_target hx.2

theorem endChartCoordinates_right_inverse (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime)
    {x : Source} (hx : x ∈ endChartDomain G C side t) :
    C.chart (endChartCoordinates G C side t x) = endTubePoint (d := d) side t x :=
  C.chart.right_inv hx.2

theorem endChartCoordinates_axis_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime)
    {x : Source} (hx : x ∈ endChartDomain G C side t) :
    (endChartCoordinates G C side t x 2 = 0 ∧
      endChartCoordinates G C side t x 3 = 0) ↔ x.2 = 0 := by
  rw [← C.surface_iff _ (endChartCoordinates_mem_source G C side t hx),
    endChartCoordinates_right_inverse G C side t hx,
    endTubePoint_surface_iff G side t x hx.1]

/-- The chart selected from THIS S contains the actual original axis point. -/
theorem actual_axis_mem_domain {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (t : Completion.PositiveTime)
    (c : Circle) :
    (c, (0 : E2)) ∈ endChartDomain S.completion
      (S.atlas.charts (endSurfacePoint (d := d) side t c)).chart side t := by
  refine ⟨BoundaryFullCore.axis_mem_fullDomain _ c, ?_⟩
  change endTubePoint (d := d) side t (c, 0) ∈
    (S.atlas.charts (endSurfacePoint (d := d) side t c)).chart.chart.target
  rw [endTubePoint_axis]
  exact S.atlas.covers_surface _

/-- Exact equation a smooth n-cover lift must solve. No lift existence or
regularity is assumed by the final B01 construction in this diagnostic. -/
theorem cover_lift_equation_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (t : Completion.PositiveTime)
    (n : ℕ) (x : Source) (z : Model 4)
    (hx : KnotHolonomy.Dots.Development.SphereIntegration.tubeSourceCover n x ∈
      endChartDomain G C side t)
    (hz : z ∈ ASDGeometry.uniformizingSource G n C) :
    ASDGeometry.uniformizingMap G n C z =
      endTubePoint (d := d) side t (tubeSourceCover n x) ↔
    ASDGeometry.normalUniformizingCoordinates n z =
      endChartCoordinates G C side t (tubeSourceCover n x) := by
  constructor
  · intro h
    apply C.chart.injOn hz (endChartCoordinates_mem_source G C side t hx)
    exact h.trans (endChartCoordinates_right_inverse G C side t hx).symm
  · intro h
    change C.chart (ASDGeometry.normalUniformizingCoordinates n z) = _
    rw [h, endChartCoordinates_right_inverse G C side t hx]

#print axioms endChartCoordinates_smooth
#print axioms endChartCoordinates_axis_iff
#print axioms actual_axis_mem_domain
#print axioms cover_lift_equation_iff

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndChart
