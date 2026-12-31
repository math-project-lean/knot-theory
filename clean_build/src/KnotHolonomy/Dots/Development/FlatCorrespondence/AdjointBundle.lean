import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle
import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Smooth adjoint bundle associated to the full SU2 representation

The principal SU2 transitions remain in RepresentationBundle. Here their actual
matrix adjoint action gives a native real su2 vector bundle. Smoothness follows
from the proved locally constant overlap functions, not from a global frame.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)

/-- The existing literal matrix adjoint action, with its finite-dimensional continuity. -/
def adjointTransition (i j : ι) (x : X) : su2 →L[ℝ] su2 :=
  (adjointLinear (representationTransition C p ρ i j x)).toContinuousLinearMap

@[simp] theorem adjointTransition_apply (i j : ι) (x : X) (v : su2) :
    adjointTransition C p ρ i j x v =
      adjointLinear (representationTransition C p ρ i j x) v := rfl

@[simp] theorem adjointTransition_self (i : ι) (x : X) (v : su2) :
    adjointTransition C p ρ i i x v = v := by
  rw [adjointTransition_apply, representationTransition_self, adjointLinear_one]
  rfl

theorem adjointTransition_comp (i j k : ι) (x : X) (v : su2) :
    adjointTransition C p ρ j k x (adjointTransition C p ρ i j x v) =
      adjointTransition C p ρ i k x v := by
  simp only [adjointTransition_apply]
  change (adjointLinear (representationTransition C p ρ j k x) *
    adjointLinear (representationTransition C p ρ i j x)) v = _
  rw [← adjointLinear_mul, representationTransition_comp]

theorem adjointTransition_eventually_eq (i j : ι) {x : X}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ∀ᶠ y in 𝓝 x, adjointTransition C p ρ i j y = adjointTransition C p ρ i j x :=
  (representationTransition_eventually_eq C p ρ i j hx).mono
    (fun _ h => congrArg (fun U : SU2 => (adjointLinear U).toContinuousLinearMap) h)

/-- Native vector-bundle core on the existing su2 carrier. -/
def adjointBundleCore : VectorBundleCore ℝ X su2 ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange := adjointTransition C p ρ
  coordChange_self i x _ v := adjointTransition_self C p ρ i x v
  continuousOn_coordChange i j := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((representationTransition_locallyConstant C p ρ i j).comp
      (fun U : SU2 => (adjointLinear U).toContinuousLinearMap)).continuous
  coordChange_comp i j k x _ v := adjointTransition_comp C p ρ i j k x v

section SmoothBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H)

/-- The actual overlap coefficient is smooth because it is equal to a constant near each point. -/
theorem adjointTransition_contMDiffOn (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, su2 →L[ℝ] su2) ∞ (adjointTransition C p ρ i j)
      (C.baseSet i ∩ C.baseSet j) := by
  intro x hx
  exact (contMDiffAt_const.congr_of_eventuallyEq
    (adjointTransition_eventually_eq C p ρ i j hx)).contMDiffWithinAt

/-- Native smooth-vector-bundle mixin, proved on the constructed atlas. -/
instance adjointBundleCore_isContMDiff : (adjointBundleCore C p ρ).IsContMDiff I ∞ where
  contMDiffOn_coordChange := adjointTransition_contMDiffOn C p ρ I

end SmoothBase
end KnotHolonomy.Dots.Development.FlatCorrespondence
