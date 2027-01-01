import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartSelection

/-! The literal original sphere with the derived S-dependent full domains
and every retained ordinary chart. This geometric refinement keeps the
original projection and native derivatives. The subsequent actual atlas
specializes its arrow type to the original lifted fibre transitions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryActualChartSelection

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def actualDomain (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    BoundaryChart (ASDGeometry.endKnot (K := K) side) → Set E3
  | .inl c => nativeDomain S hS side c
  | .inr p => (regularChart _ p).target

theorem actualDomain_open (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side)) :
    IsOpen (actualDomain S hS side i) := by
  cases i with
  | inl c => exact nativeDomain_open S hS side c
  | inr p => exact (regularChart _ p).open_target

theorem actualDomain_subset (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side)) :
    actualDomain S hS side i ⊆ chartDomain (ASDGeometry.endKnot (K := K) side) i := by
  cases i with
  | inl c => exact nativeDomain_subset S hS side c
  | inr p => exact subset_rfl

theorem actualDomain_deck (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side))
    (g : ZMod (chartOrder n i)) {x : E3} (hx : x ∈ actualDomain S hS side i) :
    chartDeck n hS.metric.1.ne' i g x ∈ actualDomain S hS side i := by
  cases i with
  | inl c => exact nativeDomain_deck S hS side c g hx
  | inr p => exact hx

def restrictedArrow (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : ActualArrow (ASDGeometry.endKnot (K := K) side) n) :
    ActualArrow (ASDGeometry.endKnot (K := K) side) n where
  source := a.source
  target := a.target
  domain := (a.domain ∩ actualDomain S hS side a.source) ∩
    a.toFun ⁻¹' actualDomain S hS side a.target
  domain_open := ((arrow_contDiffOn a).continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (a.domain_open.inter (actualDomain_open S hS side a.source))
      (actualDomain_open S hS side a.target)
  domain_subset := fun _ hx => a.domain_subset hx.1.1
  toFun := a.toFun
  mapsTo := fun _ hx => a.mapsTo hx.1.1
  projection := fun _ hx => a.projection _ hx.1.1
  localDiffeomorph := fun _ hx => a.localDiffeomorph _ hx.1.1

/-- All fields are concrete original boundary geometry. No fibre transport
or core hypothesis is used to build this atlas. -/
def geometry (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    NativeAtlasData S3 :=
  { nativeAtlas (ASDGeometry.endKnot (K := K) side) n hS.metric.1.ne' with
    domain := actualDomain S hS side
    domain_open := actualDomain_open S hS side
    projection_continuous := fun i =>
      ((nativeAtlas _ n hS.metric.1.ne').projection_continuous i).mono
        (actualDomain_subset S hS side i)
    projection_open := fun i U hU hUD =>
      (nativeAtlas _ n hS.metric.1.ne').projection_open i U hU
        (hUD.trans (actualDomain_subset S hS side i))
    covers := by
      intro p
      by_cases hp : p ∈ range (ASDGeometry.endKnot (K := K) side)
      · obtain ⟨c,rfl⟩ := hp
        exact ⟨.inl c,BoundaryActualFullChart.axisCoordinate c,nativeDomain_axis S hS side c,
          BoundaryActualFullChart.axisCoordinate_projects (data S hS side c) hS.metric.1.ne'⟩
      · let p' : Complement (ASDGeometry.endKnot (K := K) side) := ⟨p,hp⟩
        obtain ⟨x,hx,hp⟩ := regular_covered _ p'
        exact ⟨.inr p',x,hx,hp⟩
    deck_mem := fun i g _ hx => actualDomain_deck S hS side i g hx
    deck_zero := fun i x hx => (nativeAtlas _ n hS.metric.1.ne').deck_zero i x
      (actualDomain_subset S hS side i hx)
    deck_add := fun i g h x hx => (nativeAtlas _ n hS.metric.1.ne').deck_add i g h x
      (actualDomain_subset S hS side i hx)
    deck_projection := fun i g x hx => (nativeAtlas _ n hS.metric.1.ne').deck_projection i g x
      (actualDomain_subset S hS side i hx)
    projection_fibres := fun i x y hx hy =>
      (nativeAtlas _ n hS.metric.1.ne').projection_fibres i x y
        (actualDomain_subset S hS side i hx) (actualDomain_subset S hS side i hy)
    deck_smooth := fun i g => ((nativeAtlas _ n hS.metric.1.ne').deck_smooth i g).mono
      (actualDomain_subset S hS side i)
    deckDerivative_eq := by
      intro i g x hx
      exact ((chartDeck n hS.metric.1.ne' i g).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        ((actualDomain_open S hS side i).uniqueDiffWithinAt hx)).symm
    arrowDomain := fun a => (restrictedArrow S hS side a).domain
    arrowDomain_open := fun a => (restrictedArrow S hS side a).domain_open
    arrowDomain_subset := fun _ _ hx => hx.1.2
    arrow_mem := fun _ _ hx => hx.2
    arrow_projection := fun a => (restrictedArrow S hS side a).projection
    arrow_smooth := fun a => arrow_contDiffOn (restrictedArrow S hS side a)
    derivative := fun a => arrowDerivative (restrictedArrow S hS side a)
    derivative_eq := fun a => arrowDerivative_eq (restrictedArrow S hS side a) }

theorem geometry_lift_complete (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i j : (geometry S hS side).Chart) (x y : E3)
    (hx : x ∈ (geometry S hS side).domain i)
    (hy : y ∈ (geometry S hS side).domain j)
    (h : (geometry S hS side).projection i x = (geometry S hS side).projection j y) :
    ∃ a : (geometry S hS side).Arrow,
      (geometry S hS side).sourceChart a = i ∧
      (geometry S hS side).targetChart a = j ∧
      x ∈ (geometry S hS side).arrowDomain a ∧ (geometry S hS side).arrow a x = y := by
  obtain ⟨a,ha,hb,hx',he⟩ := taggedAtlas_lift_complete
    (ASDGeometry.endKnot (K := K) side) n hS.metric.1.ne' i j x y
    (actualDomain_subset S hS side i hx) (actualDomain_subset S hS side j hy) h
  let b := transitionArrow (ASDGeometry.endKnot (K := K) side) n hS.metric.1.ne' a
  change b.source = i at ha
  change b.target = j at hb
  change b.toFun x = y at he
  refine ⟨b,ha,hb,?_,he⟩
  refine ⟨⟨hx',?_⟩,?_⟩
  · change x ∈ actualDomain S hS side b.source
    rw [ha]
    exact hx
  · change b.toFun x ∈ actualDomain S hS side b.target
    rw [he,hb]
    exact hy

#print axioms geometry
#print axioms geometry_lift_complete

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartGeometry
