import P026NativeRoute2ExceptionalOriginalEnds
import P026TrivialityAmbientProjection

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
variable {K : Representative} (d : ImmersedDisk K)

/-- Every literal core boundary point belongs to one of the two original
parametrized boundary spheres; no new boundary cover is chosen. -/
theorem originalBoundary_cases (b : AmbientBoundary d) :
    ∃ (side : Bool) (s : UnitS3), originalEndBoundary d side s = b := by
  let q := globalBlowdownToShell d b.val
  have hqb : q ∈ ModelWithCorners.boundary (PuncturedSpace d) :=
    (globalBlowdown_boundary_iff d b.val).mp b.property
  have hfront := (oldShell_boundary_iff d q).mp hqb
  have hn : globalBlowdown d b.val ∉ doubleImages d.map := by
    intro hd
    exact hfront.2 (double_image_mem_punctured_interior d hd)
  rw [← space_boundary_parametrizations d] at hqb
  rcases hqb with ⟨s,hs⟩ | ⟨s,hs⟩
  · refine ⟨true,s,?_⟩
    apply Subtype.ext
    symm
    apply globalBlowdown_injective_off_double d b.val _ _ hn
    have h : globalBlowdownToShell d (outerBoundary d s).val = q :=
      (globalOuterCollar_zero_blowdown d s).trans hs
    exact congrArg Subtype.val h.symm
  · refine ⟨false,s,?_⟩
    apply Subtype.ext
    symm
    apply globalBlowdown_injective_off_double d b.val _ _ hn
    have h : globalBlowdownToShell d (innerBoundary d s).val = q :=
      (globalInnerCollar_zero_blowdown d s).trans hs
    exact congrArg Subtype.val h.symm

/-- The quotient end map is exactly covered by the unchanged two closed
original ends, including time zero. -/
theorem originalEndMap_mem_closedEnds (b : AmbientBoundary d) (t : EndTime) :
    endMap (AmbientBoundary d) (b,t) ∈ originalClosedEnd d true ∪ originalClosedEnd d false := by
  obtain ⟨side,s,hs⟩ := originalBoundary_cases d b
  have hm : endMap (AmbientBoundary d) (b,t) ∈ originalClosedEnd d side := by
    rw [originalClosedEnd_eq_range]
    refine ⟨(s,t),?_⟩
    change endMap (AmbientBoundary d) (originalEndBoundary d side s,t) = _
    rw [hs]
  cases side with
  | false => exact Or.inr hm
  | true => exact Or.inl hm

/-- Literal compact core plus the same two closed ends covers all of the
original ambient quotient. -/
theorem originalAmbient_core_or_closedEnds (q : Ambient d) :
    q ∈ range (ambientCore d) ∨
      q ∈ originalClosedEnd d true ∪ originalClosedEnd d false := by
  refine Quotient.inductionOn q ?_
  intro q
  cases q with
  | inl a => exact Or.inl ⟨a,rfl⟩
  | inr b => exact Or.inr (originalEndMap_mem_closedEnds d b.1 b.2)

#print axioms originalBoundary_cases
#print axioms originalEndMap_mem_closedEnds
#print axioms originalAmbient_core_or_closedEnds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
