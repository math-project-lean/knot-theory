import CT01OriginalSourceIntegralAnnulusRadialSeed

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralAngularChain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT01OriginalSourceIntegralAnnulusDirections CT01OriginalSourceIntegralAnnulusStrip
open CT01OriginalSourceIntegralAnnulusRadialSeed CT01OutgoingSameSeamSupportedChain

variable {K : Representative} (d : ImmersedDisk K)
local notation "M" => PuncturedSource d
local notation "Q" => {v : E2 // v ≠ 0}

def actualTranslatedAnnulusEnd (p : M) (s : unitInterval)
    (h : ∀ θ : Circle, (sourceAnnulusSlice d s θ).val-p.val ≠ 0) : C(Circle,Q) :=
  ⟨fun θ => ⟨(sourceAnnulusSlice d s θ).val-p.val,h θ⟩,
    ((continuous_subtype_val.comp (sourceAnnulusSlice d s).continuous).sub continuous_const).subtype_mk _⟩

theorem originalOuterTranslatedNonzero (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (θ : Circle) : (sourceAnnulusSlice d 1 θ).val-p.val ≠ 0 :=
  (sourceOuterDirectionSweep_one d p (original_integral_source_interior_radial_bounds d p hp).1 θ).choose

theorem originalInnerTranslatedNonzero (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (θ : Circle) : (sourceAnnulusSlice d 0 θ).val-p.val ≠ 0 :=
  (sourceInnerDirectionSweep_one d p (original_integral_source_interior_radial_bounds d p hp).2 θ).choose

def actualOuterAngularAt (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    C(Circle,Circle) :=
  sourcePlaneDirection.comp (actualTranslatedAnnulusEnd d p 1 (originalOuterTranslatedNonzero d p hp))

def actualInnerAngularAt (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    C(Circle,Circle) :=
  sourcePlaneDirection.comp (actualTranslatedAnnulusEnd d p 0 (originalInnerTranslatedNonzero d p hp))

private theorem push_range_boundary (f g : C(Circle,Circle))
    (H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g))
    (a : (chains Circle).X 1) (ha : (chains Circle).d 1 0 a = 0) :
    ∃ u : (chains Circle).X 2,
      (chains Circle).d 2 1 u = (push f).f 1 a - (push g).f 1 a := by
  let L := H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  have hh := ConcreteCategory.congr_hom h a
  change (push f).f 1 a =
    (L.hom 0 1).hom ((chains Circle).d 1 0 a) +
      (chains Circle).d 2 1 ((L.hom 1 2) a) + (push g).f 1 a at hh
  rw [ha,map_zero,zero_add] at hh
  exact ⟨L.hom 1 2 a, (eq_sub_iff_add_eq.mpr hh.symm)⟩

private theorem point_fills (a : (chains PUnit).X 1) (cycle : (chains PUnit).d 1 0 a = 0) :
    ∃ u : (chains PUnit).X 2, (chains PUnit).d 2 1 u = a := by
  let C := chains PUnit
  have H : IsZero (C.homology 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of PUnit) (by decide)
  let S := C.sc 1
  let q : LinearMap.ker S.g.hom := ⟨a,by
    change C.d 1 ((ComplexShape.down ℕ).next 1) a = 0
    rw [ChainComplex.next_nat_succ 0]
    exact cycle⟩
  have hq : moduleHomologyClass S q = 0 :=
    ConcreteCategory.congr_hom (H.eq_of_src (𝟙 (C.homology 1)) 0) (moduleHomologyClass S q)
  obtain ⟨u,hu⟩ := (moduleHomologyClass_eq_zero_iff S q).mp hq
  have E : ∃ v : C.X ((ComplexShape.down ℕ).prev 1),
      C.d ((ComplexShape.down ℕ).prev 1) 1 v = a := ⟨u,hu⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at E
  exact E

/-- The outer boundary term on the true source angular map carries the
same integral chain class as the given b with no sign change. -/
theorem original_outer_radial_keeps_integral_endpoint (p : M)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (b : (chains Circle).X 1) (hb : (chains Circle).d 1 0 b = 0) :
    ∃ u : (chains Circle).X 2,
      (chains Circle).d 2 1 u = b - (push (actualOuterAngularAt d p hp)).f 1 b := by
  let h := (original_integral_source_interior_radial_bounds d p hp).1
  let F := sourceOuterDirectionSweep d p h
  let g := actualOuterAngularAt d p hp
  let hom : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.id Circle)) (TopCat.ofHom g) :=
    { toContinuousMap := F
      map_zero_left := sourceOuterDirectionSweep_zero d p h
      map_one_left := fun θ => (sourceOuterDirectionSweep_one d p h θ).choose_spec }
  have e := push_range_boundary (ContinuousMap.id Circle) g hom b hb
  have hi : push (ContinuousMap.id Circle) = 𝟙 (chains Circle) := integralFunctor.map_id _
  rw [hi] at e
  exact e

/-- The inner literal endpoint is null after the same radial projection;
the result is an explicit integral 2-boundary, not merely degree zero. -/
theorem original_inner_radial_integral_boundary (p : M)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a : (chains Circle).X 1) (ha : (chains Circle).d 1 0 a = 0) :
    ∃ u : (chains Circle).X 2,
      (chains Circle).d 2 1 u = (push (actualInnerAngularAt d p hp)).f 1 a := by
  let h := (original_integral_source_interior_radial_bounds d p hp).2
  let F := sourceInnerDirectionSweep d p h
  let g := actualInnerAngularAt d p hp
  obtain ⟨q,hq⟩ := sourceInnerDirectionSweep_zero d p h
  let f : C(Circle,Circle) := ⟨fun _ => q, continuous_const⟩
  let hom : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toContinuousMap := F
      map_zero_left := hq
      map_one_left := fun θ => (sourceInnerDirectionSweep_one d p h θ).choose_spec }
  obtain ⟨W,hW⟩ := push_range_boundary f g hom a ha
  let j : C(PUnit,Circle) := ⟨fun _ => q, continuous_const⟩
  let k : C(Circle,PUnit) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let ak := (push k).f 1 a
  have dz := ConcreteCategory.congr_hom ((push k).comm 1 0) a
  change (chains PUnit).d 1 0 ak = ((push k).f 0).hom ((chains Circle).d 1 0 a) at dz
  rw [ha,map_zero] at dz
  obtain ⟨u,hu⟩ := point_fills ak dz
  have dj := ConcreteCategory.congr_hom ((push j).comm 2 1) u
  change (chains Circle).d 2 1 ((push j).f 2 u) = (push j).f 1 ((chains PUnit).d 2 1 u) at dj
  rw [hu] at dj
  have hc : push f = push k ≫ push j :=
    integralFunctor.map_comp (TopCat.ofHom k) (TopCat.ofHom j)
  have hcf : (push f).f 1 a = (push j).f 1 ak :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) hc) a
  refine ⟨(push j).f 2 u-W,?_⟩
  change ((chains Circle).d 2 1).hom ((push j).f 2 u-W) = _
  rw [map_sub]
  change (chains Circle).d 2 1 ((push j).f 2 u) - (chains Circle).d 2 1 W = _
  rw [dj,←hcf,hW]
  abel

#print axioms original_outer_radial_keeps_integral_endpoint
#print axioms original_inner_radial_integral_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralAngularChain
