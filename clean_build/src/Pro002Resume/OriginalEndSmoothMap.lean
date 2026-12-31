import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002Resume.OriginalEndSmoothMap

variable {K : Representative} {disk : ImmersedDisk K}

/-- The same boundary-complement cylinder is off the original surface. -/
theorem actual_boundary_cylinder_is_off_surface
    (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    ASDGeometry.openEndMap (K := K) (d := disk) side (p.1.val,p.2) ∉
      Set.range (Completion.surfaceMap disk) := by
  cases side with
  | false =>
    change Completion.innerOpenEnd disk (p.1.val,p.2) ∉
      Set.range (Completion.surfaceMap disk)
    intro h
    have hm : (p.1.val,p.2) ∈
        (Completion.innerOpenEnd disk) ⁻¹' Set.range (Completion.surfaceMap disk) := h
    rw [G.innerOpenEnd_surface_preimage] at hm
    exact p.1.property hm
  | true =>
    change Completion.outerOpenEnd disk (p.1.val,p.2) ∉
      Set.range (Completion.surfaceMap disk)
    intro h
    have hm : (p.1.val,p.2) ∈
        (Completion.outerOpenEnd disk) ⁻¹' Set.range (Completion.surfaceMap disk) := h
    rw [G.outerOpenEnd_surface_preimage] at hm
    exact p.1.property hm

/-- Literal original endPoint on the entire positive boundary cylinder. -/
def actualEndMap (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side (p.1.val,p.2)
    (actual_boundary_cylinder_is_off_surface G side p)

theorem actualEndMap_value (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    (actualEndMap G side p).val =
      ASDGeometry.openEndMap (K := K) (d := disk) side (p.1.val,p.2) := rfl

/-- The actual end inclusion is smooth for both ends, directly from the
original completion immersions and their exact surface preimages. -/
theorem actualEndMap_smooth (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (actualEndMap G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hEnd : ContMDiff Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (K := K) (d := disk) side) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.contMDiff
    | true => exact G.outerOpenEnd_immersion.contMDiff
  have hParam : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime => (p.1.val,p.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen (actualEndMap G side)).mp
  exact hEnd.comp hParam

/-- Each fixed-time slice uses exactly the same actual end map. -/
def actualEndSlice (G : Completion.Geometry disk) (side : Bool)
    (t : ↥Completion.PositiveTime)
    (b : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) : ASDGeometry.Complement G :=
  actualEndMap G side (b,t)

theorem actualEndSlice_smooth (G : Completion.Geometry disk) (side : Bool)
    (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 3) (𝓡 4) ∞ (actualEndSlice G side t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualEndMap_smooth G side).comp (contMDiff_id.prodMk contMDiff_const)

/-- The actual tangent map of every original boundary slice is smooth.
Its identification with the literal endVector is kept separate. -/
theorem actualEndSlice_tangentMap_smooth (G : Completion.Geometry disk) (side : Bool)
    (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 3).tangent (𝓡 4).tangent ∞
      (tangentMap (𝓡 3) (𝓡 4) (actualEndSlice G side t)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualEndSlice_smooth G side t).contMDiff_tangentMap (by simp)

end Pro002Resume.OriginalEndSmoothMap
