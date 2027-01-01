import KnotHolonomy.P002I02.OriginalNativeCharts
import KnotHolonomy.P002I02.OriginalNativeDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0

/-!
Actual coordinate and colour arrows on the original combined atlas. The
physical fibre equality is part of the meaning of an arrow, exactly as in
the original OrbifoldTransition. Every original singular transition is
included without changing its domain, map, or colour isometry. Identity
arrows are constructed. Groupoid completeness and orientation are separate
output laws, not asserted by the atlas-data constructor.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalRegularFrame (a : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) :
    ASDAdjoint.Fiber S.bundle (originalRegularPoint S a x) ≃L[ℝ] ASDAdjoint.AdjointModel := by
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearEquivAt
    ℝ (originalRegularPoint S a x)
      (originalRegularPoint_mem_frame S a x hx)

def originalNativeOffAxisSet (i : OriginalNativeChart S) : Set (Model 4) :=
  {x : Model 4 | x ∈ originalNativeDomain S i ∧
    originalNativeProjection S i x ∉ Set.range (Completion.surfaceMap d)}

def OriginalNativeOffAxis (i : OriginalNativeChart S) : Type := originalNativeOffAxisSet S i

def originalNativePoint (i : OriginalNativeChart S) (x : OriginalNativeOffAxis S i) :
    ASDGeometry.Complement S.completion := ⟨originalNativeProjection S i x.val, x.property.2⟩

def originalNativeFrame (i : OriginalNativeChart S) (x : OriginalNativeOffAxis S i) :
    ASDAdjoint.Fiber S.bundle (originalNativePoint S i x) ≃L[ℝ] ASDAdjoint.AdjointModel := by
  cases i with
  | inl p => exact ((S.atlas.charts p).fiberIsometry ⟨x.val, x.property⟩).toContinuousLinearEquiv
  | inr a => exact originalRegularFrame S a x.val x.property.1

set_option genInjectivity false in
structure OriginalNativeArrow where
  sourceChart : OriginalNativeChart S
  targetChart : OriginalNativeChart S
  change : OpenPartialHomeomorph (Model 4) (Model 4)
  source_subset : change.source ⊆ originalNativeDomain S sourceChart
  target_subset : change.target ⊆ originalNativeDomain S targetChart
  smooth : ContDiffOn ℝ ∞ change change.source
  smooth_inverse : ContDiffOn ℝ ∞ change.symm change.target
  base_agreement : ∀ x ∈ change.source,
    originalNativeProjection S targetChart (change x) = originalNativeProjection S sourceChart x
  linear : Model 4 → ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel
  linear_smooth : ContDiffOn ℝ ∞
    (fun x => (linear x).toContinuousLinearEquiv.toContinuousLinearMap) change.source
  linear_inverse_smooth : ContDiffOn ℝ ∞
    (fun x => (linear x).symm.toContinuousLinearEquiv.toContinuousLinearMap) change.source
  actual_transition : ∀ (z : OriginalNativeOffAxis S sourceChart)
      (w : OriginalNativeOffAxis S targetChart)
      (_hz : z.val ∈ change.source) (_hw : w.val = change z.val)
      (hbase : originalNativePoint S targetChart w = originalNativePoint S sourceChart z)
      (T : ASDAdjoint.Fiber S.bundle (originalNativePoint S sourceChart z)),
    linear z.val (originalNativeFrame S sourceChart z T) =
      originalNativeFrame S targetChart w (hbase.symm ▸ T)

def originalNativeIdentityArrow (i : OriginalNativeChart S) : OriginalNativeArrow S where
  sourceChart := i
  targetChart := i
  change := OpenPartialHomeomorph.ofSet (originalNativeDomain S i) (originalNativeDomain_open S i)
  source_subset := subset_rfl
  target_subset := subset_rfl
  smooth := contDiffOn_id
  smooth_inverse := contDiffOn_id
  base_agreement := by intro x _; rfl
  linear := fun _ => LinearIsometryEquiv.refl ℝ ASDAdjoint.AdjointModel
  linear_smooth := contDiffOn_const
  linear_inverse_smooth := contDiffOn_const
  actual_transition := by
    intro z w _ hw _ T
    have hw' : w = z := Subtype.ext hw
    subst w
    rfl

/-- Every actual original singular overlap is retained verbatim. -/
def originalNativeSingularArrow (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q)) :
    OriginalNativeArrow S where
  sourceChart := Sum.inl p
  targetChart := Sum.inl q
  change := F.change
  source_subset := F.source_subset
  target_subset := F.target_subset
  smooth := F.smooth
  smooth_inverse := F.smooth_inverse
  base_agreement := F.base_agreement
  linear := F.linear
  linear_smooth := F.linear_smooth
  linear_inverse_smooth := F.linear_inverse_smooth
  actual_transition := F.actual_transition

def originalNativeArrowDerivative (F : OriginalNativeArrow S) (x : Model 4) :
    Model 4 ≃L[ℝ] Model 4 := by
  classical
  exact if hx : x ∈ F.change.source then
    originalPartialHomeomorphDerivative F.change F.smooth F.smooth_inverse x hx
  else ContinuousLinearEquiv.refl ℝ (Model 4)

theorem originalNativeArrowDerivative_eq (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    (originalNativeArrowDerivative S F x).toContinuousLinearMap =
      fderivWithin ℝ F.change F.change.source x := by
  simp only [originalNativeArrowDerivative, dite_eq_left hx]
  exact originalPartialHomeomorphDerivative_eq F.change F.smooth F.smooth_inverse x hx

/-- Exact same carrier, full singular charts, original preferred regular
charts/frames, cyclic rotations and actual physical colour arrows. This is
data only: no `NativeAtlasLaws`, orientation, or connection is assumed here. -/
def originalNativeAtlas : NativeAtlasData (Completion.Ambient d) where
  dimension := 4
  Chart := OriginalNativeChart S
  domain := originalNativeDomain S
  domain_open := originalNativeDomain_open S
  projection := originalNativeProjection S
  projection_continuous := originalNativeProjection_continuous S
  projection_open := originalNativeProjection_open S
  covers := originalNativeCharts_cover S
  order := originalNativeOrder S
  order_pos := originalNativeOrder_pos S
  deck := fun i g => originalNativeDeck S i g
  deck_mem := originalNativeDeck_mem S
  deck_zero := fun i x _ => originalNativeDeck_zero S i x
  deck_add := fun i g h x _ => originalNativeDeck_add S i g h x
  deck_projection := fun i g x _ => originalNativeDeck_projection S i g x
  projection_fibres := originalNativeProjection_fibres S
  deck_smooth := originalNativeDeck_smooth S
  deckDerivative := fun i g _ => originalNativeDeck S i g
  deckDerivative_eq := originalNativeDeck_derivative S
  Arrow := OriginalNativeArrow S
  sourceChart := OriginalNativeArrow.sourceChart
  targetChart := OriginalNativeArrow.targetChart
  arrowDomain := fun F => F.change.source
  arrowDomain_open := fun F => F.change.open_source
  arrowDomain_subset := OriginalNativeArrow.source_subset
  arrow := fun F => F.change
  arrow_mem := fun F _x hx => F.target_subset (F.change.map_source hx)
  arrow_projection := OriginalNativeArrow.base_agreement
  arrow_smooth := OriginalNativeArrow.smooth
  derivative := originalNativeArrowDerivative S
  derivative_eq := originalNativeArrowDerivative_eq S

#print axioms originalNativeSingularArrow
#print axioms originalNativeAtlas

end KnotHolonomy.P002I02
