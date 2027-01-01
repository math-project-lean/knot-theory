import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartSelection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullLiftOverlap

/-! Every original four-dimensional orbifold transition gives its actual
three-dimensional boundary change by the genuine fixed-time inverse lift.
The same transition supplies the smooth full-axis colour map. Completeness
uses the original S.atlas.overlap at arbitrary matching lifts, including all
deck preimages and all branch-axis points. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullOverlap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDAdjoint BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryFixedTimeDiffeomorph BoundaryFullLiftOverlap BoundaryI01Atlas

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def sourceOverlap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c')) :
    PartialDiffeomorph sourceModel sourceModel Source Source ∞ :=
  slice (fullOverlap (fullLift S hS side c) (fullLift S hS side c') F)
    (fun _ hp => fullOverlap_time _ _ F hp) sliceTime

def coordinateOverlap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c')) :
    PartialDiffeomorph 𝓘(ℝ,E3) 𝓘(ℝ,E3) E3 E3 ∞ :=
  (fullChartPartial c).symm.trans
    ((sourceOverlap S hS side c c' F).trans (fullChartPartial c'))

theorem coordinateOverlap_source (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    (x : E3) : x ∈ (coordinateOverlap S hS side c c' F).source ↔
      x ∈ (fullChart c).target ∧
      inclusion sliceTime ((fullChart c).symm x) ∈
        (fullOverlap (fullLift S hS side c) (fullLift S hS side c') F).source ∧
      (sourceOverlap S hS side c c' F) ((fullChart c).symm x) ∈ (fullChart c').source := Iff.rfl

theorem coordinateOverlap_point (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E3} (hx : x ∈ (coordinateOverlap S hS side c c' F).source) :
    (fullChart c').symm (coordinateOverlap S hS side c c' F x) =
      (sourceOverlap S hS side c c' F) ((fullChart c).symm x) :=
  (fullChart c').left_inv ((coordinateOverlap_source S hS side c c' F x).1 hx).2.2

theorem coordinateOverlap_fullPoint (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E3} (hx : x ∈ (coordinateOverlap S hS side c c' F).source) :
    inclusion sliceTime ((fullChart c').symm (coordinateOverlap S hS side c c' F x)) =
      fullOverlap (fullLift S hS side c) (fullLift S hS side c') F
        (inclusion sliceTime ((fullChart c).symm x)) := by
  rw [coordinateOverlap_point S hS side c c' F hx]
  exact forward_inclusion _ (fun _ hp => fullOverlap_time _ _ F hp) sliceTime
    ((coordinateOverlap_source S hS side c c' F x).1 hx).2.1

theorem coordinateOverlap_projection (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E3} (hx : x ∈ (coordinateOverlap S hS side c c' F).source) :
    fullProjection (ASDGeometry.endKnot (K := K) side) n c'
      (coordinateOverlap S hS side c c' F x) =
      fullProjection (ASDGeometry.endKnot (K := K) side) n c x := by
  have h := fullOverlap_cover (fullLift S hS side c) (fullLift S hS side c') F
    ((coordinateOverlap_source S hS side c c' F x).1 hx).2.1
  rw [← coordinateOverlap_fullPoint S hS side c c' F hx] at h
  have ht : tubeSourceCover n ((fullChart c').symm (coordinateOverlap S hS side c c' F x)) =
      tubeSourceCover n ((fullChart c).symm x) := congrArg Prod.fst h
  unfold fullProjection
  exact congrArg (tubeMap (ASDGeometry.endKnot (K := K) side)) ht

def fullArrow (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c')) :
    ActualArrow (ASDGeometry.endKnot (K := K) side) n where
  source := .inl c
  target := .inl c'
  domain := ((coordinateOverlap S hS side c c' F).source ∩ nativeDomain S hS side c) ∩
    (coordinateOverlap S hS side c c' F) ⁻¹' nativeDomain S hS side c'
  domain_open :=
    (((coordinateOverlap S hS side c c' F).contMDiffOn.continuousOn).mono inter_subset_left).isOpen_inter_preimage
        ((coordinateOverlap S hS side c c' F).open_source.inter (nativeDomain_open S hS side c))
        (nativeDomain_open S hS side c')
  domain_subset := fun _ hx => nativeDomain_subset S hS side c hx.1.2
  toFun := coordinateOverlap S hS side c c' F
  mapsTo := fun _ hx => nativeDomain_subset S hS side c' hx.2
  projection := fun _ hx => coordinateOverlap_projection S hS side c c' F hx.1.1
  localDiffeomorph := fun _ hx =>
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞
      (coordinateOverlap S hS side c c' F) hx.1.1

theorem fullArrow_source (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E3} (hx : x ∈ (fullArrow S hS side c c' F).domain) :
    lift S hS side c x ∈ F.change.source :=
  ((fullOverlap_mem_source (fullLift S hS side c) (fullLift S hS side c') F _).1
    ((coordinateOverlap_source S hS side c c' F x).1 hx.1.1).2.1).2.1

theorem fullArrow_lift_equation (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E3} (hx : x ∈ (fullArrow S hS side c c' F).domain) :
    lift S hS side c' ((fullArrow S hS side c c' F).toFun x) =
      F.change (lift S hS side c x) := by
  rw [lift_apply,lift_apply]
  change (fullLift S hS side c').chart
    (inclusion sliceTime ((fullChart c').symm (coordinateOverlap S hS side c c' F x))) = _
  rw [coordinateOverlap_fullPoint S hS side c c' F hx.1.1]
  exact fullOverlap_chart_equation (fullLift S hS side c) (fullLift S hS side c') F
    ((coordinateOverlap_source S hS side c c' F x).1 hx.1.1).2.1

theorem fullArrow_colour_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c')) :
    ContDiffOn ℝ ∞
      (fun x => (BoundaryActualColourTransition.actualTransition S.bundle F
        (fullLift S hS side c).reverse (fullLift S hS side c').reverse
        (lift S hS side c x)).toContinuousLinearEquiv.toContinuousLinearMap)
      (fullArrow S hS side c c' F).domain :=
  (BoundaryActualColourTransition.actualTransition_smooth S.bundle F _ _).comp
    ((lift_smooth S hS side c).mono (fun _ hx => hx.1.2))
    (fun _ hx => fullArrow_source S hS side c c' F hx)

theorem fullArrow_lift_complete (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle) (x y : E3)
    (hx : x ∈ nativeDomain S hS side c) (hy : y ∈ nativeDomain S hS side c')
    (h : fullProjection (ASDGeometry.endKnot (K := K) side) n c x =
      fullProjection (ASDGeometry.endKnot (K := K) side) n c' y) :
    ∃ F : OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'),
      x ∈ (fullArrow S hS side c c' F).domain ∧ (fullArrow S hS side c c' F).toFun x = y := by
  have hp := nativeDomain_fullSource S hS side c hx
  have hq := nativeDomain_fullSource S hS side c' hy
  have hb : fullEndTubePoint (d := d) side
      (fullNativeCover n (inclusion sliceTime ((fullChart c).symm x))) =
      fullEndTubePoint (d := d) side
        (fullNativeCover n (inclusion sliceTime ((fullChart c').symm y))) := by
    change ASDGeometry.openEndMap (d := d) side
      (fullProjection (ASDGeometry.endKnot (K := K) side) n c x,sliceTime) =
      ASDGeometry.openEndMap (d := d) side
        (fullProjection (ASDGeometry.endKnot (K := K) side) n c' y,sliceTime)
    rw [h]
  obtain ⟨F,hF,hFe⟩ := actual_full_overlap_exists S
    (BoundaryConnectionRestriction.endSurfacePoint (d := d) side sliceTime c)
    (BoundaryConnectionRestriction.endSurfacePoint (d := d) side sliceTime c') side
    (fullLift S hS side c) (fullLift S hS side c') hp hq hb
  have hs : sourceOverlap S hS side c c' F ((fullChart c).symm x) = (fullChart c').symm y :=
    congrArg Prod.fst hFe
  have hxs : x ∈ (coordinateOverlap S hS side c c' F).source := by
    apply (coordinateOverlap_source S hS side c c' F x).2
    refine ⟨(nativeDomain_subset S hS side c hx).1,hF,?_⟩
    rw [hs]
    exact (fullChart c').map_target (nativeDomain_subset S hS side c' hy).1
  have he : coordinateOverlap S hS side c c' F x = y := by
    change fullChart c' (sourceOverlap S hS side c c' F ((fullChart c).symm x)) = y
    rw [hs,(fullChart c').right_inv (nativeDomain_subset S hS side c' hy).1]
  refine ⟨F,⟨⟨hxs,hx⟩,?_⟩,he⟩
  change coordinateOverlap S hS side c c' F x ∈ nativeDomain S hS side c'
  rw [he]
  exact hy

#print axioms fullArrow_lift_equation
#print axioms fullArrow_colour_smooth
#print axioms fullArrow_lift_complete

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullOverlap
