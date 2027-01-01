import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartGeometry
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullOverlap

/-! The actual S-dependent three-dimensional atlas for B01. Full-to-full
arrows are the restrictions of the SAME original S.atlas fibre transitions;
retained regular arrows and every actual mixed inverse branch are included.
Every pair of lifts over one physical point has one of these actual arrows. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open ASDAdjoint BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualChartGeometry BoundaryActualFullOverlap

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def outward (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ActualArrow (ASDGeometry.endKnot (K := K) side) n :=
  restrictedArrow S hS side
    (fullRegularArrow (ASDGeometry.endKnot (K := K) side) n hS.metric.1.ne' c p)

inductive Transition (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) where
  | regular (p q : Complement (ASDGeometry.endKnot (K := K) side))
  | full (c c' : Circle)
      (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
  | outward (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
  | inward (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side))
      (x : E3) (hx : x ∈ (outward S hS side c p).domain)

def arrow (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    Transition S hS side → ActualArrow (ASDGeometry.endKnot (K := K) side) n
  | .regular p q => restrictedArrow S hS side (regularRegularArrow _ n p q)
  | .full c c' F => fullArrow S hS side c c' F
  | .outward c p => outward S hS side c p
  | .inward c p x hx => inverseArrowAt (outward S hS side c p) x hx

theorem arrow_source (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : Transition S hS side) {x : E3}
    (hx : x ∈ (arrow S hS side a).domain) :
    x ∈ actualDomain S hS side (arrow S hS side a).source := by
  cases a with
  | regular p q => exact hx.1.2
  | full c c' F => exact hx.1.2
  | outward c p => exact hx.1.2
  | inward c p y hy => exact hx.2

theorem arrow_target (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : Transition S hS side) {x : E3}
    (hx : x ∈ (arrow S hS side a).domain) :
    (arrow S hS side a).toFun x ∈ actualDomain S hS side (arrow S hS side a).target := by
  cases a with
  | regular p q => exact hx.2
  | full c c' F => exact hx.2
  | outward c p => exact hx.2
  | inward c p y hy => exact hx.1.2.1.2

def atlas (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    NativeAtlasData S3 :=
  { geometry S hS side with
    Arrow := Transition S hS side
    sourceChart := fun a => (arrow S hS side a).source
    targetChart := fun a => (arrow S hS side a).target
    arrowDomain := fun a => (arrow S hS side a).domain
    arrowDomain_open := fun a => (arrow S hS side a).domain_open
    arrowDomain_subset := fun a _ hx => arrow_source S hS side a hx
    arrow := fun a => (arrow S hS side a).toFun
    arrow_mem := fun a _ hx => arrow_target S hS side a hx
    arrow_projection := fun a => (arrow S hS side a).projection
    arrow_smooth := fun a => arrow_contDiffOn (arrow S hS side a)
    derivative := fun a => arrowDerivative (arrow S hS side a)
    derivative_eq := fun a => arrowDerivative_eq (arrow S hS side a) }

theorem regular_lift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (p q : Complement (ASDGeometry.endKnot (K := K) side)) (x y : E3)
    (hx : x ∈ (regularChart _ p).target) (hy : y ∈ (regularChart _ q).target)
    (h : regularProjection _ p x = regularProjection _ q y) :
    x ∈ (arrow S hS side (.regular p q)).domain ∧
      (arrow S hS side (.regular p q)).toFun x = y := by
  obtain ⟨hs,he⟩ := regularRegular_lift _ n p q x y hx hy h
  refine ⟨⟨⟨hs,hx⟩,?_⟩,he⟩
  change (regularRegularArrow _ n p q).toFun x ∈ (regularChart _ q).target
  rw [he]
  exact hy

theorem outward_lift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (p : Complement (ASDGeometry.endKnot (K := K) side)) (x y : E3)
    (hx : x ∈ nativeDomain S hS side c) (hy : y ∈ (regularChart _ p).target)
    (h : fullProjection (ASDGeometry.endKnot (K := K) side) n c x = regularProjection _ p y) :
    x ∈ (outward S hS side c p).domain ∧ (outward S hS side c p).toFun x = y := by
  obtain ⟨hs,he⟩ := fullRegular_lift _ n hS.metric.1.ne' c p x y
    (nativeDomain_subset S hS side c hx) hy h
  refine ⟨⟨⟨hs,hx⟩,?_⟩,he⟩
  change (fullRegularArrow _ n hS.metric.1.ne' c p).toFun x ∈ (regularChart _ p).target
  rw [he]
  exact hy

/-- Full, regular and both mixed directions are all retained. The full case
uses original S.atlas.overlap rather than a freely chosen colour transition. -/
theorem lift_complete (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i j : (atlas S hS side).Chart) (x y : E3)
    (hx : x ∈ (atlas S hS side).domain i) (hy : y ∈ (atlas S hS side).domain j)
    (h : (atlas S hS side).projection i x = (atlas S hS side).projection j y) :
    ∃ a : (atlas S hS side).Arrow,
      (atlas S hS side).sourceChart a = i ∧
      (atlas S hS side).targetChart a = j ∧
      x ∈ (atlas S hS side).arrowDomain a ∧ (atlas S hS side).arrow a x = y := by
  cases i with
  | inl c =>
    cases j with
    | inl c' =>
      obtain ⟨F,hF,he⟩ := fullArrow_lift_complete S hS side c c' x y hx hy h
      exact ⟨.full c c' F,rfl,rfl,hF,he⟩
    | inr p =>
      obtain ⟨hF,he⟩ := outward_lift S hS side c p x y hx hy h
      exact ⟨.outward c p,rfl,rfl,hF,he⟩
  | inr p =>
    cases j with
    | inl c =>
      obtain ⟨hF,he⟩ := outward_lift S hS side c p y x hy hx h.symm
      refine ⟨.inward c p y hF,rfl,rfl,?_,?_⟩
      · have hm := inverseArrowAt_mem (outward S hS side c p) y hF
        rw [he] at hm
        exact hm
      · have hm := inverseArrowAt_apply (outward S hS side c p) y hF
        rw [he] at hm
        exact hm
    | inr q =>
      obtain ⟨hF,he⟩ := regular_lift S hS side p q x y hx hy h
      exact ⟨.regular p q,rfl,rfl,hF,he⟩

#print axioms atlas
#print axioms lift_complete

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas
