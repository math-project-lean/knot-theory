import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Homeomorph.Lemmas
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Convex.Contractible
import KnotHolonomy.Geometry.SurfaceLocalGeometry
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import KnotHolonomy.Geometry.PuncturedTorusCharts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Determinant
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalBallHomology
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import KnotHolonomy.Geometry.SurfaceGenus
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary

/-!
# Native positive-atlas topological orientation and nonorientable-model exclusion
This is a textual production assembly PREPARED from the fixed first-PASS private modules.
Its integrated module origin has not been compiled or audited. ROOT owns the first shared integration.
The original standalone proof bodies are preserved below; only imports and explicit section closure change.
-/

/- BEGIN unchanged proof body: KnotHolonomy.Geometry.SurfaceTopologicalOrientation -/

/-!
# Integral local relative homology for topological surface orientation

The objects below are actual singular relative homology with integral
coefficients. Homeomorphism transport does not use derivatives.
The native positive-atlas comparison and the NonOrientableRel obstruction
are not supplied by these definitions.
-/
noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation

abbrev integralCoefficient : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The literal inclusion X \ A -> X. -/
def complementInclusion (A : Set X) : TopCat.of ↥Aᶜ ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance complementInclusion_mono (A : Set X) : Mono (complementInclusion A) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

/-- The actual singular pair (X, X \ A), not an abstract rank module. -/
def relativePair (A : Set X) : SSetPair.{u} :=
  SSetPair.of (TopCat.toSSet.map (complementInclusion A))

abbrev relativeH2Object (A : Set X) : ModuleCat.{u} ℤ :=
  (relativePair A).homology integralCoefficient 2

abbrev relativeH2 (A : Set X) : Type u := relativeH2Object A

abbrev localH2Object (x : X) : ModuleCat.{u} ℤ := relativeH2Object ({x} : Set X)
abbrev localH2 (x : X) : Type u := localH2Object x

/-- A whole homeomorphism restricts to the literal complementary subspaces. -/
def complementHomeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : ↥Aᶜ ≃ₜ ↥Bᶜ :=
  e.subtype (fun x => not_congr (h x))

/-- The pair isomorphism uses the actual singular functor on both maps. -/
def relativePairIso (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : relativePair A ≅ relativePair B :=
  MorphismProperty.Arrow.isoMk
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (complementHomeomorph e h)))
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo e)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
      rfl)

/-- Actual integral relative H2 transport induced by a whole homeomorphism. -/
def relativeH2Iso (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : relativeH2Object A ≅ relativeH2Object B :=
  (SSetPair.homologyFunctor (C := ModuleCat.{u} ℤ) integralCoefficient.{u} 2).mapIso (relativePairIso e h)

def localH2Iso (e : X ≃ₜ Y) (x : X) : localH2Object x ≅ localH2Object (e x) :=
  relativeH2Iso e (fun z => by simp only [Set.mem_singleton_iff, e.injective.eq_iff])


/-- The map of pairs (X,X\A) -> (X,X\B) for B subset A. -/
def relativePairRestriction {A B : Set X} (h : B ⊆ A) : relativePair A ⟶ relativePair B :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      ⟨fun x => ⟨x.val, fun hx => x.property (h hx)⟩,
        continuous_subtype_val.subtype_mk _⟩))
    (𝟙 _) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ 𝟙 _
      rw [Category.comp_id, ← TopCat.toSSet.map_comp]
      rfl)

/-- Restriction is induced on the actual integral relative chain complexes. -/
def relativeH2Restriction {A B : Set X} (h : B ⊆ A) :
    relativeH2Object A ⟶ relativeH2Object B :=
  SSetPair.homologyMap (relativePairRestriction h) integralCoefficient.{u} 2

/-- Restriction of an open-neighborhood relative class to the local group at x. -/
def localRestriction {A : Set X} {x : X} (hx : x ∈ A) :
    relativeH2Object A ⟶ localH2Object x :=
  relativeH2Restriction (Set.singleton_subset_iff.mpr hx)

/-- A local integral orientation is an actual isomorphism Z -> local H2. -/
abbrev LocalOrientation (x : X) := integralCoefficient.{u} ≅ localH2Object x

/-- This definition detects the actual integral local-homology orientation locus. -/
def orientationLocus (X : Type u) [TopologicalSpace X] : Set X :=
  {x | Nonempty (LocalOrientation x)}

/-- The distinguished unit in the actual rank-one integral coefficient module. -/
def integralUnit : integralCoefficient.{u} := ⟨1⟩

/-- A section is required to come locally from an actual neighborhood class.
This is the homological definition, with no nonorientability flag or exclusion field. -/
structure HomologicalOrientation (X : Type u) [TopologicalSpace X] where
  generator : ∀ x, x ∈ orientationLocus X → LocalOrientation x
  locally : ∀ x, ∀ _hx : x ∈ orientationLocus X,
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧
      ∃ z : relativeH2 A, ∀ y, ∀ hy : y ∈ A, ∀ hyl : y ∈ orientationLocus X,
        localRestriction hy z = (generator y hyl).hom integralUnit

/-- The local orientation fibers transport by the actual integral local-H2 isomorphism. -/
def localOrientationTransport (e : X ≃ₜ Y) (x : X)
    (o : LocalOrientation x) : LocalOrientation (e x) :=
  o ≪≫ localH2Iso e x

theorem orientationLocus_homeomorph (e : X ≃ₜ Y) (x : X) :
    x ∈ orientationLocus X ↔ e x ∈ orientationLocus Y := by
  constructor
  · rintro ⟨o⟩
    exact ⟨localOrientationTransport e x o⟩
  · rintro ⟨o⟩
    change Nonempty (LocalOrientation x)
    have h := localOrientationTransport e.symm (e x) o
    simpa only [e.symm_apply_apply] using Nonempty.intro h

/-- Naturality for the actual singular pairs, before taking homology. -/
theorem relativePairRestriction_naturality (e : X ≃ₜ Y)
    {A B : Set X} {C D : Set Y} (hBA : B ⊆ A) (hDC : D ⊆ C)
    (hAC : ∀ x, x ∈ A ↔ e x ∈ C) (hBD : ∀ x, x ∈ B ↔ e x ∈ D) :
    (relativePairIso e hAC).hom ≫ relativePairRestriction hDC =
      relativePairRestriction hBA ≫ (relativePairIso e hBD).hom := by
  apply MorphismProperty.Arrow.Hom.ext
  · change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
      TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
    rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
    congr 1
  · change TopCat.toSSet.map _ ≫ 𝟙 _ = 𝟙 _ ≫ TopCat.toSSet.map _
    simp

/-- The corresponding square in actual integral relative H2 commutes. -/
theorem relativeH2Restriction_naturality (e : X ≃ₜ Y)
    {A B : Set X} {C D : Set Y} (hBA : B ⊆ A) (hDC : D ⊆ C)
    (hAC : ∀ x, x ∈ A ↔ e x ∈ C) (hBD : ∀ x, x ∈ B ↔ e x ∈ D) :
    (relativeH2Iso e hAC).hom ≫ relativeH2Restriction hDC =
      relativeH2Restriction hBA ≫ (relativeH2Iso e hBD).hom := by
  change (SSetPair.homologyFunctor (C := ModuleCat.{u} ℤ) integralCoefficient 2).map _ ≫
      (SSetPair.homologyFunctor (C := ModuleCat.{u} ℤ) integralCoefficient 2).map _ =
    (SSetPair.homologyFunctor (C := ModuleCat.{u} ℤ) integralCoefficient 2).map _ ≫
      (SSetPair.homologyFunctor (C := ModuleCat.{u} ℤ) integralCoefficient 2).map _
  rw [← Functor.map_comp, ← Functor.map_comp,
    relativePairRestriction_naturality e hBA hDC hAC hBD]

/-- Target-indexed transport avoids any change of the chosen point. -/
def localH2IsoAt (e : X ≃ₜ Y) (y : Y) : localH2Object (e.symm y) ≅ localH2Object y :=
  relativeH2Iso e (fun z => by
    simp only [Set.mem_singleton_iff]
    exact e.eq_symm_apply)

theorem homeomorph_image_membership (e : X ≃ₜ Y) (A : Set X) (x : X) :
    x ∈ A ↔ e x ∈ e '' A := by
  simp only [e.injective.mem_set_image]

/-- Whole-homeomorphism transport commutes with localization to each literal point. -/
theorem localRestriction_transport (e : X ≃ₜ Y) {A : Set X}
    {y : Y} (hy : y ∈ e '' A) (z : relativeH2 A) :
    localRestriction hy
        ((relativeH2Iso e (homeomorph_image_membership e A)).hom z) =
      (localH2IsoAt e y).hom
        (localRestriction (show e.symm y ∈ A from by
          rcases hy with ⟨x, hx, hxy⟩
          simpa only [← hxy, e.symm_apply_apply] using hx) z) := by
  have hx : e.symm y ∈ A := by
    rcases hy with ⟨x, hx, hxy⟩
    simpa only [← hxy, e.symm_apply_apply] using hx
  have h := relativeH2Restriction_naturality e
    (Set.singleton_subset_iff.mpr hx) (Set.singleton_subset_iff.mpr hy)
    (homeomorph_image_membership e A)
    (fun t => show t ∈ ({e.symm y} : Set X) ↔ e t ∈ ({y} : Set Y) from by
      simp only [Set.mem_singleton_iff]
      exact e.eq_symm_apply)
  exact congrArg (fun f : relativeH2Object A ⟶ localH2Object y => f z) h

/-- An actual coherent local integral homology orientation transports under any
whole homeomorphism. No smoothness of that homeomorphism is assumed. -/
def HomologicalOrientation.transport (o : HomologicalOrientation X) (e : X ≃ₜ Y) :
    HomologicalOrientation Y where
  generator y hy :=
    (o.generator (e.symm y) (by
      have h := (orientationLocus_homeomorph e (e.symm y)).mpr
        (by simpa only [e.apply_symm_apply] using hy)
      exact h)) ≪≫ localH2IsoAt e y
  locally y hy := by
    have hx : e.symm y ∈ orientationLocus X :=
      (orientationLocus_homeomorph e (e.symm y)).mpr
        (by simpa only [e.apply_symm_apply] using hy)
    obtain ⟨A, hA, hxA, z, hz⟩ := o.locally (e.symm y) hx
    refine ⟨e '' A, e.isOpenMap A hA, ?_,
      (relativeH2Iso e (homeomorph_image_membership e A)).hom z, ?_⟩
    · exact ⟨e.symm y, hxA, e.apply_symm_apply y⟩
    · intro q hq hql
      rw [localRestriction_transport e hq z]
      have hql' : e.symm q ∈ orientationLocus X :=
        (orientationLocus_homeomorph e (e.symm q)).mpr
          (by simpa only [e.apply_symm_apply] using hql)
      rw [hz (e.symm q) _ hql']
      rfl

theorem nonempty_homologicalOrientation_homeomorph (e : X ≃ₜ Y) :
    Nonempty (HomologicalOrientation X) ↔ Nonempty (HomologicalOrientation Y) :=
  ⟨fun ⟨o⟩ => ⟨o.transport e⟩, fun ⟨o⟩ => ⟨o.transport e.symm⟩⟩

/-- Every chosen local generator is nonzero in actual integral local H2. -/
theorem localOrientation_generator_ne_zero {x : X} (o : LocalOrientation x) :
    o.hom integralUnit ≠ 0 := by
  intro h
  have h' : integralUnit.{u} = 0 := o.toLinearEquiv.injective (by
    change o.hom.hom integralUnit = o.hom.hom 0
    simpa only [map_zero] using h)
  have h'' := congrArg ULift.down h'
  change (1 : ℤ) = 0 at h''
  norm_num at h''

/-- An integral local generator cannot equal its own negative. This is the
actual obstruction needed for a computed orientation-reversing monodromy. -/
theorem localOrientation_generator_ne_neg {x : X} (o : LocalOrientation x) :
    o.hom integralUnit ≠ -(o.hom integralUnit) := by
  intro h
  have h' : integralUnit.{u} = -integralUnit.{u} :=
    o.toLinearEquiv.injective (by
      change o.hom.hom integralUnit = o.hom.hom (-integralUnit)
      simpa only [map_neg] using h)
  have h'' := congrArg ULift.down h'
  change (1 : ℤ) = -1 at h''
  norm_num at h''

end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: KnotHolonomy.Geometry.SurfaceTopologicalOrientation -/

/- BEGIN unchanged proof body: SSetPairBridge -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Both are colimits of the SAME original singular subspace inclusion. -/
def canonicalRelativeChainIso (A : Set X) :
    (relativePair A).chainComplex integralCoefficient.{u} ≅ integralRelativeChains Aᶜ := by
  change (relativePair A).chainComplex integralCoefficient.{u} ≅
    cokernel (SSet.chainComplexMap (relativePair A).hom integralCoefficient.{u})
  exact (relativePair A).isColimitCokernelCoforkChainComplex integralCoefficient.{u}
    |>.coconePointUniqueUpToIso (colimit.isColimit _)

/-- Definition faithfulness is an actual integral H2 isomorphism. -/
def canonicalRelativeH2Iso (A : Set X) :
    relativeH2Object A ≅ integralRelativeHomology 2 Aᶜ :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 2).mapIso
    (canonicalRelativeChainIso A)

def canonicalLocalH2Iso (x : X) :
    localH2Object x ≅ integralLocalHomology 2 x := canonicalRelativeH2Iso ({x} : Set X)

end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: SSetPairBridge -/

/- BEGIN unchanged proof body: HalfPlaneBoundaryZero -/

noncomputable section
open CategoryTheory Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology
abbrev NativePlane := EuclideanSpace ℝ (Fin 2)
abbrev NativeHalfPlane := EuclideanHalfSpace 2

def normalUnit : NativePlane := EuclideanSpace.single 0 1

def puncturedHalfPlaneSet (a : NativeHalfPlane) : Set NativePlane :=
  {z | 0 ≤ z 0 ∧ z ≠ a.val}

theorem puncturedHalfPlaneSet_starConvex (a : NativeHalfPlane) (ha : a.val 0 = 0) :
    StarConvex ℝ normalUnit (puncturedHalfPlaneSet a) := by
  intro y hy s t hs ht hst
  have hn : normalUnit 0 = 1 := by simp [normalUnit]
  have hy0 : 0 ≤ y 0 := hy.1
  constructor
  · change 0 ≤ (s • normalUnit + t • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn, mul_one]
    exact add_nonneg hs (mul_nonneg ht hy0)
  · intro heq
    have hz := congrArg (fun z : NativePlane => z 0) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hn, mul_one, ha] at hz
    have hs0 : s = 0 := by nlinarith [mul_nonneg ht hy0]
    have ht1 : t = 1 := by linarith
    apply hy.2
    simpa only [hs0, ht1, zero_smul, one_smul, zero_add] using heq

theorem puncturedHalfPlaneSet_nonempty (a : NativeHalfPlane) (ha : a.val 0 = 0) :
    (puncturedHalfPlaneSet a).Nonempty := by
  refine ⟨normalUnit, ?_, ?_⟩
  · simp [normalUnit]
  · intro heq
    have h := congrArg (fun z : NativePlane => z 0) heq
    simp [normalUnit, ha] at h

/-- Actual contractibility of a half-plane punctured at a boundary point. -/
theorem puncturedHalfPlaneSet_contractible (a : NativeHalfPlane) (ha : a.val 0 = 0) :
    ContractibleSpace ↥(puncturedHalfPlaneSet a) :=
  (puncturedHalfPlaneSet_starConvex a ha).contractibleSpace
    (puncturedHalfPlaneSet_nonempty a ha)

/-- The nested actual subspace and the plane subspace have the same topology. -/
def puncturedHalfPlaneHomeomorph (a : NativeHalfPlane) :
    ↥({a}ᶜ : Set NativeHalfPlane) ≃ₜ ↥(puncturedHalfPlaneSet a) where
  toFun z := ⟨z.val.val, z.val.property, fun h => z.property (Subtype.ext h)⟩
  invFun z := ⟨⟨z.val, z.property.1⟩, fun h => z.property.2 (congrArg Subtype.val h)⟩
  left_inv z := by ext; rfl
  right_inv z := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- This is a vanishing statement about the original local relative H2 group. -/
theorem nativeHalfPlane_boundary_localH2_subsingleton
    (a : NativeHalfPlane) (ha : a.val 0 = 0) :
    Subsingleton (integralLocalHomology 2 a) := by
  have hpuncture : ContractibleSpace ↥({a}ᶜ : Set NativeHalfPlane) :=
    (puncturedHalfPlaneHomeomorph a).contractibleSpace_iff.mpr
      (puncturedHalfPlaneSet_contractible a ha)
  letI := hpuncture
  letI : ContractibleSpace NativeHalfPlane :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  let e := integralRelativeConnectingEquivOfContractible 1 (by omega)
    ({a}ᶜ : Set NativeHalfPlane)
  haveI := integralSingularHomology_subsingleton_of_contractible 1 (by omega)
    ↥({a}ᶜ : Set NativeHalfPlane)
  exact e.injective.subsingleton

end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: HalfPlaneBoundaryZero -/

/- BEGIN unchanged proof body: NativeInteriorCharts -/

noncomputable section
open Set Filter Topology Manifold
open scoped Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry

/-- The original model embedding restricted to its literal positive-normal interior. -/
def modelInteriorPlaneChart : OpenPartialHomeomorph HalfPlane Plane where
  toFun := boundaryModel
  invFun := boundaryModel.symm
  source := {x | 0 < x.val 0}
  target := {y | 0 < y 0}
  map_source' := fun _ hx => hx
  map_target' := by
    intro y hy
    change 0 < (boundaryModel.symm y).val 0
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy.le]
    exact hy
  left_inv' := fun x _ => boundaryModel.left_inv x
  right_inv' := by
    intro y hy
    exact boundaryModel.right_inv (by
      refine ⟨⟨y, hy.le⟩, rfl⟩)
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  continuousOn_toFun := boundaryModel.continuous.continuousOn
  continuousOn_invFun := boundaryModel.continuous_symm.continuousOn

theorem modelInteriorPlaneChart_coe :
    (modelInteriorPlaneChart : HalfPlane → Plane) = boundaryModel := rfl

theorem modelInteriorPlaneChart_symm_coe :
    (modelInteriorPlaneChart.symm : Plane → HalfPlane) = boundaryModel.symm := rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]

/-- Each original native chart yields an actual open plane chart on its interior part. -/
def nativeInteriorPlaneChart (e : OpenPartialHomeomorph M HalfPlane) :
    OpenPartialHomeomorph M Plane := e.trans modelInteriorPlaneChart

def nativeInteriorPlaneTransition (e e' : OpenPartialHomeomorph M HalfPlane) :
    OpenPartialHomeomorph Plane Plane :=
  (nativeInteriorPlaneChart e).symm.trans (nativeInteriorPlaneChart e')

/-- The true open plane overlap is contained in the original native extended overlap. -/
theorem nativeInteriorPlaneTransition_source_subset (e e' : OpenPartialHomeomorph M HalfPlane) :
    (nativeInteriorPlaneTransition e e').source ⊆
      (boundaryModel.extendCoordChange e e').source := by
  intro y hy
  simp only [nativeInteriorPlaneTransition, nativeInteriorPlaneChart,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
    modelInteriorPlaneChart] at hy
  change (0 < y 0 ∧ boundaryModel.symm y ∈ e.target) ∧
    (e.symm (boundaryModel.symm y) ∈ e'.source ∧
      0 < (e' (e.symm (boundaryModel.symm y))).val 0) at hy
  rw [boundaryModel.extendCoordChange_source]
  refine ⟨boundaryModel.symm y, ?_, ?_⟩
  · simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] using (And.intro hy.1.2 hy.2.1)
  · exact boundaryModel.right_inv ⟨⟨y, hy.1.1.le⟩, rfl⟩

/-- Full derivatives here apply to actual smooth native transitions only.
The Jacobian inequality is inherited from the original OrientedAtlas field. -/
theorem nativeInteriorPlaneTransition_det_pos
    (A : OrientedAtlas M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (e' : OpenPartialHomeomorph M HalfPlane) (he' : e' ∈ A.charts)
    (y : Plane) (hy : y ∈ (nativeInteriorPlaneTransition e e').source) :
    0 < LinearMap.det (fderiv ℝ (nativeInteriorPlaneTransition e e') y).toLinearMap := by
  have hsource := nativeInteriorPlaneTransition_source_subset e e' hy
  have hnhds : (boundaryModel.extendCoordChange e e').source ∈ 𝓝 y :=
    Filter.mem_of_superset ((nativeInteriorPlaneTransition e e').open_source.mem_nhds hy)
      (nativeInteriorPlaneTransition_source_subset e e')
  have hp := A.positive e he e' he' y hsource
  change 0 < LinearMap.det
    (fderivWithin ℝ (boundaryModel.extendCoordChange e e')
      (boundaryModel.extendCoordChange e e').source y).toLinearMap at hp
  rw [fderivWithin_of_mem_nhds hnhds] at hp
  simpa only [nativeInteriorPlaneTransition, nativeInteriorPlaneChart,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelInteriorPlaneChart_coe, modelInteriorPlaneChart_symm_coe] using hp

end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeInteriorCharts -/

/- BEGIN unchanged proof body: NativeOrientationLocus -/
noncomputable section
open CategoryTheory Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry
local instance nativeHalfPlaneT1 : T1Space HalfPlane :=
  boundaryModel.isClosedEmbedding.toIsEmbedding.t1Space
variable {M : Type} [TopologicalSpace M] [T1Space M]

def nativeLocalH2ChartIso (e : OpenPartialHomeomorph M HalfPlane) (x : M)
    (hx : x ∈ e.source) : localH2Object x ≅ integralLocalHomology 2 (e x) :=
  canonicalLocalH2Iso x ≪≫ integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx

theorem native_boundary_localH2_subsingleton (e : OpenPartialHomeomorph M HalfPlane)
    (x : M) (hx : x ∈ e.source) (ha : (e x).val 0 = 0) :
    Subsingleton (localH2 x) := by
  letI := nativeHalfPlane_boundary_localH2_subsingleton (e x) ha
  exact (nativeLocalH2ChartIso e x hx).toLinearEquiv.injective.subsingleton

theorem native_boundary_not_orientationLocus (e : OpenPartialHomeomorph M HalfPlane)
    (x : M) (hx : x ∈ e.source) (ha : (e x).val 0 = 0) :
    x ∉ orientationLocus M := by
  intro h
  obtain ⟨o⟩ := h
  letI := native_boundary_localH2_subsingleton e x hx ha
  have hz : o.hom integralUnit = 0 := Subsingleton.elim _ _
  exact localOrientation_generator_ne_zero o hz

theorem orientationLocus_implies_native_chart_interior (e : OpenPartialHomeomorph M HalfPlane)
    (x : M) (hx : x ∈ e.source) (ho : x ∈ orientationLocus M) :
    0 < (e x).val 0 := by
  by_contra hn
  have ha : (e x).val 0 = 0 := le_antisymm (le_of_not_gt hn) (e x).property
  exact native_boundary_not_orientationLocus e x hx ha ho

/-- The rank-one fiber is supplied by actual point-complement singular homology. -/
def planeLocalH2Orientation (x : Plane) : integralCoefficient.{0} ≅ integralLocalHomology 2 x := by
  have hn : Module.finrank ℝ Plane = 0 + 2 := by simp [Plane]
  exact (ULift.moduleEquiv.trans (integralEuclideanLocalTopEquiv Plane 0 hn x).symm).toModuleIso

/-- An actual open interior chart supplies a local orientation, without rank assumptions. -/
def nativeInteriorPointOrientation (e : OpenPartialHomeomorph M HalfPlane)
    (x : M) (hx : x ∈ (nativeInteriorPlaneChart e).source) : LocalOrientation x :=
  planeLocalH2Orientation ((nativeInteriorPlaneChart e) x) ≪≫
    (integralLocalHomologyOpenPartialHomeomorphIso 2 (nativeInteriorPlaneChart e) x hx).symm ≪≫
      (canonicalLocalH2Iso x).symm

theorem native_chart_orientationLocus_iff (e : OpenPartialHomeomorph M HalfPlane)
    (x : M) (hx : x ∈ e.source) :
    x ∈ orientationLocus M ↔ 0 < (e x).val 0 := by
  refine ⟨orientationLocus_implies_native_chart_interior e x hx, fun h => ?_⟩
  have hi : x ∈ (nativeInteriorPlaneChart e).source := by
    simpa only [nativeInteriorPlaneChart, OpenPartialHomeomorph.trans_source,
      Set.mem_inter_iff, Set.mem_preimage, modelInteriorPlaneChart, Set.mem_ofPred_eq] using (And.intro hx h)
  exact ⟨nativeInteriorPointOrientation e x hi⟩
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeOrientationLocus -/

/- BEGIN unchanged proof body: ExponentialSeamCoordinates -/
noncomputable section
open CategoryTheory Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry PuncturedTorusCharts
/-- Genuine native normal0/tangent1 coordinates, with the radial sign explicit. -/
def seamComplexCoordinates (s : ℝ) : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      planeCoordinates.symm.toContinuousLinearMap)

theorem seamComplexCoordinates_apply (s : ℝ) (v : Plane) :
    seamComplexCoordinates s v = (s * v 0 : ℝ) + (v 1 : ℝ) * Complex.I := by
  simp [seamComplexCoordinates, Complex.equivRealProdCLM_symm_apply]

/-- Output convention coordinate0=real/coordinate1=imaginary. -/
def complexNativePlaneCoordinates : ℂ ≃L[ℝ] Plane := Complex.equivRealProdCLM.trans planeCoordinates

@[simp] theorem complexNativePlaneCoordinates_zero (z : ℂ) :
    complexNativePlaneCoordinates z 0 = z.re := by
  simp [complexNativePlaneCoordinates, planeCoordinates_apply]
@[simp] theorem complexNativePlaneCoordinates_one (z : ℂ) :
    complexNativePlaneCoordinates z 1 = z.im := by
  simp [complexNativePlaneCoordinates, planeCoordinates_apply]

def seamExponentialMap (u : ℂ) (s : ℝ) (v : Plane) : Plane :=
  complexNativePlaneCoordinates (u * Complex.exp (seamComplexCoordinates s v))

def seamExponentialDerivative (u : ℂ) (s : ℝ) (v : Plane) : Plane →L[ℝ] Plane :=
  complexNativePlaneCoordinates.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℝ ℂ) (u * Complex.exp (seamComplexCoordinates s v))).comp
      (seamComplexCoordinates s))

/-- Only the genuine exponential chart-coordinate function is differentiated. -/
theorem seamExponentialMap_hasFDerivAt (u : ℂ) (s : ℝ) (v : Plane) :
    HasFDerivAt (seamExponentialMap u s) (seamExponentialDerivative u s v) v := by
  have hexp := ((Complex.hasDerivAt_exp (seamComplexCoordinates s v)).hasFDerivAt.restrictScalars ℝ).comp v
    (seamComplexCoordinates s).hasFDerivAt
  have hmul := hexp.const_mul u
  have h := complexNativePlaneCoordinates.hasFDerivAt.comp v hmul
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp [seamExponentialDerivative, ContinuousLinearMap.comp_apply, mul_assoc, mul_comm]
    <;> ring

theorem seamExponentialDerivative_det (u : ℂ) (s : ℝ) (v : Plane) :
    LinearMap.det (seamExponentialDerivative u s v).toLinearMap =
      s * Complex.normSq (u * Complex.exp (seamComplexCoordinates s v)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb (w : Plane) (i : Fin 2) : b.repr w i = w i := by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb]
  simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    seamExponentialDerivative, seamComplexCoordinates_apply, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  <;> ring
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ExponentialSeamCoordinates -/

/- BEGIN unchanged proof body: ExponentialSeamSigns -/
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry
/-- The radial derivative is positive on the actual lower sheet. -/
theorem seamExponentialDerivative_positive (u : ℂ) (hu : u ≠ 0) (v : Plane) :
    0 < LinearMap.det (seamExponentialDerivative u 1 v).toLinearMap := by
  rw [seamExponentialDerivative_det, one_mul]
  exact Complex.normSq_pos.mpr (mul_ne_zero hu (Complex.exp_ne_zero _))
/-- The radial derivative is negative on the actual upper sheet. -/
theorem seamExponentialDerivative_negative (u : ℂ) (hu : u ≠ 0) (v : Plane) :
    LinearMap.det (seamExponentialDerivative u (-1) v).toLinearMap < 0 := by
  rw [seamExponentialDerivative_det, neg_one_mul]
  exact neg_lt_zero.mpr (Complex.normSq_pos.mpr (mul_ne_zero hu (Complex.exp_ne_zero _)))
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ExponentialSeamSigns -/

/- BEGIN unchanged proof body: NativeInteriorSmoothness -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry
variable {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]

theorem nativeInteriorPlaneTransition_symm (e e' : OpenPartialHomeomorph M HalfPlane) :
    (nativeInteriorPlaneTransition e e').symm = nativeInteriorPlaneTransition e' e := by
  simp only [nativeInteriorPlaneTransition,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

/-- Genuine original smooth atlas changes on their open interior overlap. -/
theorem nativeInteriorPlaneTransition_differentiableAt
    (A : OrientedAtlas M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (e' : OpenPartialHomeomorph M HalfPlane) (he' : e' ∈ A.charts)
    (y : Plane) (hy : y ∈ (nativeInteriorPlaneTransition e e').source) :
    DifferentiableAt ℝ (nativeInteriorPlaneTransition e e') y := by
  have hnhds : (boundaryModel.extendCoordChange e e').source ∈ 𝓝 y :=
    Filter.mem_of_superset ((nativeInteriorPlaneTransition e e').open_source.mem_nhds hy)
      (nativeInteriorPlaneTransition_source_subset e e')
  have h := (boundaryModel.contDiffOn_extendCoordChange (A.smooth he) (A.smooth he')).contDiffAt hnhds
  have hd := h.differentiableAt (by simp)
  simpa only [nativeInteriorPlaneTransition, nativeInteriorPlaneChart,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelInteriorPlaneChart_coe, modelInteriorPlaneChart_symm_coe] using hd

theorem nativeInteriorPlaneTransition_symm_differentiableAt
    (A : OrientedAtlas M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (e' : OpenPartialHomeomorph M HalfPlane) (he' : e' ∈ A.charts)
    (y : Plane) (hy : y ∈ (nativeInteriorPlaneTransition e e').source) :
    DifferentiableAt ℝ (nativeInteriorPlaneTransition e e').symm
      ((nativeInteriorPlaneTransition e e') y) := by
  rw [nativeInteriorPlaneTransition_symm]
  exact nativeInteriorPlaneTransition_differentiableAt A e' he' e he _
    ((nativeInteriorPlaneTransition e e').map_source hy)
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeInteriorSmoothness -/

/- BEGIN unchanged proof body: OpenChartLocalComparison -/
noncomputable section
open CategoryTheory ContinuousMap Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology
/-- Original same-pair chart comparison, with explicit genuine smooth transition hypotheses.
No global ordinary charted-space or tangent-orientation input is needed. -/
theorem integralLocalHomology_openChart_maps_eq_det_sign
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M]
    (e f : OpenPartialHomeomorph M E) (p : M) (hx : p ∈ e.source) (hy : p ∈ f.source)
    (hd : DifferentiableAt ℝ (e.symm.trans f) (e p))
    (hd' : DifferentiableAt ℝ (e.symm.trans f).symm ((e.symm.trans f) (e p))) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ (e.symm.trans f) (e p)).toLinearMap) : ℤ) •
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (e p)))
        (show MapsTo (Homeomorph.subRight (e p))
          ({e p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          e p hx).hom.hom =
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (f p)))
        (show MapsTo (Homeomorph.subRight (f p))
          ({f p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          f p hy).hom.hom := by
  let n := Module.finrank ℝ E
  let g := e.symm.trans f
  let c : ℤ := SignType.sign (LinearMap.det (fderiv ℝ g (e p)).toLinearMap)
  have hga : e p ∈ g.source := by
    change e p ∈ e.target ∧ e.symm (e p) ∈ f.source
    exact ⟨e.map_source hx, by rwa [e.left_inv hx]⟩
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hsign := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    g (e p) hga hd hd'
  let U := e.source ∩ f.source
  have hU : IsOpen U := e.open_source.inter f.open_source
  have hpU : p ∈ U := ⟨hx, hy⟩
  have hUe : U ⊆ e.source := fun _ hz => hz.1
  have hUf : U ⊆ f.source := fun _ hz => hz.2
  let J := integralLocalHomologyNeighborhoodIso n p U hU hpU
  let Jg := integralLocalHomologyNeighborhoodIso n (e p) g.source g.open_source hga
  let Ie := integralLocalHomologyOpenPartialHomeomorphIso n e p hx
  let If := integralLocalHomologyOpenPartialHomeomorphIso n f p hy
  let Ig := integralLocalHomologyOpenPartialHomeomorphIso n g (e p) hga
  have hUeg : MapsTo e U g.source := by
    intro z hz
    change e z ∈ e.target ∧ e.symm (e z) ∈ f.source
    refine ⟨e.map_source hz.1, ?_⟩
    rw [e.left_inv hz.1]
    exact hz.2
  let q : C(U, g.source) :=
    ⟨fun z => ⟨e z, hUeg z.property⟩,
      ((e.continuousOn.mono hUe).domRestrict).subtype_mk _⟩
  have hq : MapsTo q ({(⟨p, hpU⟩ : U)}ᶜ : Set U)
      ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    apply e.injOn z.property.1 hx
    exact congrArg (fun w : g.source => (w : E)) heq
  let F : C(U, E) := ⟨fun z => f z, (f.continuousOn.mono hUf).domRestrict⟩
  have hF : MapsTo F ({(⟨p, hpU⟩ : U)}ᶜ : Set U) ({f p}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (f.injOn z.property.2 hy heq))
  let G : C(g.source, E) := ⟨fun z => g z, g.continuousOn.domRestrict⟩
  have hG : MapsTo G ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source)
      ({g (e p)}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (g.injOn z.property hga heq))
  let Te := toContinuousMap (Homeomorph.subRight (e p))
  let Tf := toContinuousMap (Homeomorph.subRight (f p))
  let Tg := toContinuousMap (Homeomorph.subRight (g (e p)))
  have hTe : MapsTo Te ({e p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTf : MapsTo Tf ({f p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTg : MapsTo Tg ({g (e p)}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  change (integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom =
    c • integralRelativeHomologyMap n Te hTe at hsign
  have heJ : Ie.hom.hom.comp J.hom.hom =
      Jg.hom.hom.comp (integralRelativeHomologyMap n q hq) := by
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U hU hpU hUe]
    change integralRelativeHomologyMap n _ _ =
      (integralRelativeHomologyMap n _ _).comp (integralRelativeHomologyMap n _ _)
    rw [← integralRelativeHomologyMap_comp]
    rfl
  have hfJ : If.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n F hF :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f p U hU hpU hUf
  have hgJ : Ig.hom.hom.comp Jg.hom.hom = integralRelativeHomologyMap n G hG :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n g (e p) g.source g.open_source hga Subset.rfl
  have hmiddle : Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq)) =
      (integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq) := by
    rw [← LinearMap.comp_assoc, hgJ]
  have hmaps : Tg.comp (G.comp q) = Tf.comp F := by
    ext z
    change f (e.symm (e z)) - f (e.symm (e p)) = f z - f p
    rw [e.left_inv z.property.1, e.left_inv hx]
  let L := c • (integralRelativeHomologyMap n Te hTe).comp Ie.hom.hom
  let R := (integralRelativeHomologyMap n Tf hTf).comp If.hom.hom
  have hcomp : L.comp J.hom.hom = R.comp J.hom.hom := by
    calc
      L.comp J.hom.hom = (c • integralRelativeHomologyMap n Te hTe).comp
          (Ie.hom.hom.comp J.hom.hom) := by
        simp only [L, LinearMap.smul_comp, LinearMap.comp_assoc]
      _ = ((integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom).comp
          (Ie.hom.hom.comp J.hom.hom) := by rw [hsign]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          (Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq))) := by
        rw [heJ, LinearMap.comp_assoc]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          ((integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq)) := by
        rw [hmiddle]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (integralRelativeHomologyMap n F hF) := by
        rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp,
          ← integralRelativeHomologyMap_comp]
        simp only [hmaps]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (If.hom.hom.comp J.hom.hom) := by rw [hfJ]
      _ = R.comp J.hom.hom := (LinearMap.comp_assoc _ _ _).symm
  change L = R
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z := congrArg (fun k => k.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hcomp (J.inv.hom z)
  change L (J.hom.hom (J.inv.hom z)) = R (J.hom.hom (J.inv.hom z)) at h
  rw [hz] at h
  exact h

end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: OpenChartLocalComparison -/

/- BEGIN unchanged proof body: NativeLocalH2Comparison -/
noncomputable section
open CategoryTheory ContinuousMap Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry

variable {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace HalfPlane M]

/-- The actual original point-complement singular map, normalized by literal translation. -/
def normalizedOpenChartLocalH2Map (e : OpenPartialHomeomorph M Plane)
    (x : M) (hx : x ∈ e.source) :
    integralLocalHomology 2 x →ₗ[ℤ] integralLocalHomology 2 (0 : Plane) :=
  (integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.subRight (e x)))
    (show MapsTo (Homeomorph.subRight (e x)) ({e x}ᶜ : Set Plane) ({0}ᶜ : Set Plane)
      from fun _ hz => sub_ne_zero.mpr hz)).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom

/-- Positivity in the ORIGINAL native OrientedAtlas implies equality of the actual local H2 maps.
The only derivatives are smooth original chart transitions, never arbitrary homeomorphisms. -/
theorem native_normalized_localH2_maps_agree
    (A : OrientedAtlas M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (e' : OpenPartialHomeomorph M HalfPlane) (he' : e' ∈ A.charts)
    (x : M) (hx : x ∈ (nativeInteriorPlaneChart e).source)
    (hx' : x ∈ (nativeInteriorPlaneChart e').source) :
    normalizedOpenChartLocalH2Map (nativeInteriorPlaneChart e) x hx =
      normalizedOpenChartLocalH2Map (nativeInteriorPlaneChart e') x hx' := by
  let f := nativeInteriorPlaneChart e
  let f' := nativeInteriorPlaneChart e'
  have hy : f x ∈ (nativeInteriorPlaneTransition e e').source := by
    change f x ∈ f.target ∧ f.symm (f x) ∈ f'.source
    exact ⟨f.map_source hx, by rwa [f.left_inv hx]⟩
  have hd := nativeInteriorPlaneTransition_differentiableAt A e he e' he' (f x) hy
  have hd' := nativeInteriorPlaneTransition_symm_differentiableAt A e he e' he' (f x) hy
  have h := integralLocalHomology_openChart_maps_eq_det_sign f f' x hx hx' hd hd'
  have hp := nativeInteriorPlaneTransition_det_pos A e he e' he' (f x) hy
  have hn : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hs : SignType.sign
      (LinearMap.det (fderiv ℝ (f.symm.trans f') (f x)).toLinearMap) = 1 :=
    sign_pos hp
  rw [hn] at h
  simpa only [hs, SignType.coe_one, one_smul, f, f', normalizedOpenChartLocalH2Map] using h
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeLocalH2Comparison -/

/- BEGIN unchanged proof body: SSetPairBridgeNaturality -/
noncomputable section
open CategoryTheory CategoryTheory.Limits ContinuousMap Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology
variable {X : Type u} [TopologicalSpace X]

theorem canonicalRelativeChainIso_π (A : Set X) :
    (relativePair A).chainComplexπ integralCoefficient.{u} ≫ (canonicalRelativeChainIso A).hom =
      cokernel.π (integralSingularChainMap (singularSubspaceInclusion Aᶜ)) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((relativePair A).isColimitCokernelCoforkChainComplex integralCoefficient.{u})
    (colimit.isColimit _) WalkingParallelPair.one

theorem relativePairRestriction_chain_π {A B : Set X} (h : B ⊆ A) :
    (relativePair A).chainComplexπ integralCoefficient.{u} ≫
      SSetPair.chainComplexMap (relativePairRestriction h) integralCoefficient.{u} =
        (relativePair B).chainComplexπ integralCoefficient.{u} := by
  have hnat := ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app integralCoefficient.{u}).naturality
    (relativePairRestriction h)
  have hid : ((SSetPair.chainComplexFunctorRight (ModuleCat.{u} ℤ)).obj integralCoefficient.{u}).map
      (relativePairRestriction h) = 𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integralCoefficient.{u}).map
      (𝟙 (relativePair A).right) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  rw [hid, Category.id_comp] at hnat
  exact hnat.symm

/-- Actual same-inclusion cokernel comparison commutes with literal neighborhood restriction. -/
theorem canonicalRelativeChainIso_restriction {A B : Set X} (h : B ⊆ A) :
    SSetPair.chainComplexMap (relativePairRestriction h) integralCoefficient.{u} ≫
      (canonicalRelativeChainIso B).hom =
    (canonicalRelativeChainIso A).hom ≫
      integralRelativeChainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Aᶜ Bᶜ from fun _ hx hy => hx (h hy)) := by
  apply (cancel_epi ((relativePair A).chainComplexπ integralCoefficient.{u})).mp
  rw [← Category.assoc, relativePairRestriction_chain_π, canonicalRelativeChainIso_π,
    ← Category.assoc, canonicalRelativeChainIso_π]
  have hseq := (integralRelativeSequenceMap (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Aᶜ Bᶜ from fun _ hx hy => hx (h hy))).comm₂₃
  simpa [integralRelativeSequenceMap, integralRelativeChainSequence,
    integralSingularChainMap] using hseq

/-- This is a commutative square of the ORIGINAL relative H2 maps, not rank data. -/
theorem canonicalRelativeH2Iso_restriction {A B : Set X} (h : B ⊆ A) :
    relativeH2Restriction h ≫ (canonicalRelativeH2Iso B).hom =
      (canonicalRelativeH2Iso A).hom ≫
        ModuleCat.ofHom (integralRelativeHomologyMap 2 (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Aᶜ Bᶜ from fun _ hx hy => hx (h hy))) := by
  have hc := congrArg (fun f => HomologicalComplex.homologyMap f 2)
    (canonicalRelativeChainIso_restriction h)
  simpa only [HomologicalComplex.homologyMap_comp, relativeH2Restriction,
    SSetPair.homologyMap, canonicalRelativeH2Iso, Functor.mapIso_hom,
    integralRelativeHomologyMap, ModuleCat.ofHom_hom, HomologicalComplex.homologyFunctor] using hc
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: SSetPairBridgeNaturality -/

/- BEGIN unchanged proof body: NativeAtlasGenerators -/
noncomputable section
open CategoryTheory ContinuousMap Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry

def planeZeroTranslationIso (y : Plane) :
    integralLocalHomology 2 y ≅ integralLocalHomology 2 (0 : Plane) :=
  integralRelativeHomologyHomeomorphIso 2 (Homeomorph.subRight y) {y}ᶜ {0}ᶜ
    (fun _ hz => sub_ne_zero.mpr hz)
    (fun z hz => by
      intro heq
      apply hz
      calc
        z = (Homeomorph.subRight y) ((Homeomorph.subRight y).symm z) :=
          ((Homeomorph.subRight y).apply_symm_apply z).symm
        _ = (Homeomorph.subRight y) y := congrArg (Homeomorph.subRight y) heq
        _ = 0 := sub_self y)

variable {M : Type} [TopologicalSpace M] [T1Space M]

def normalizedPlaneChartIso (e : OpenPartialHomeomorph M Plane) (x : M) (hx : x ∈ e.source) :
    integralLocalHomology 2 x ≅ integralLocalHomology 2 (0 : Plane) :=
  integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx ≪≫ planeZeroTranslationIso (e x)

theorem normalizedPlaneChartIso_hom (e : OpenPartialHomeomorph M Plane) (x : M)
    (hx : x ∈ e.source) :
    (normalizedPlaneChartIso e x hx).hom.hom = normalizedOpenChartLocalH2Map e x hx := rfl

/-- A genuine local orientation from a fixed Euclidean generator and the actual native chart. -/
def normalizedChartOrientation (e : OpenPartialHomeomorph M Plane) (x : M)
    (hx : x ∈ e.source) : LocalOrientation x :=
  planeLocalH2Orientation 0 ≪≫ (normalizedPlaneChartIso e x hx).symm ≪≫ (canonicalLocalH2Iso x).symm

variable [ChartedSpace HalfPlane M]

theorem normalized_nativeChartOrientation_eq
    (A : OrientedAtlas M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (e' : OpenPartialHomeomorph M HalfPlane) (he' : e' ∈ A.charts)
    (x : M) (hx : x ∈ (nativeInteriorPlaneChart e).source)
    (hx' : x ∈ (nativeInteriorPlaneChart e').source) :
    normalizedChartOrientation (nativeInteriorPlaneChart e) x hx =
      normalizedChartOrientation (nativeInteriorPlaneChart e') x hx' := by
  have hi : normalizedPlaneChartIso (nativeInteriorPlaneChart e) x hx =
      normalizedPlaneChartIso (nativeInteriorPlaneChart e') x hx' := by
    apply CategoryTheory.Iso.ext
    apply ModuleCat.hom_ext
    simpa only [normalizedPlaneChartIso_hom] using
      (native_normalized_localH2_maps_agree A e he e' he' x hx hx')
  simp only [normalizedChartOrientation, hi]

def atlasNativeChart (A : OrientedAtlas M) (x : M) : OpenPartialHomeomorph M HalfPlane :=
  (A.covers x).choose

theorem atlasNativeChart_mem (A : OrientedAtlas M) (x : M) :
    atlasNativeChart A x ∈ A.charts := (A.covers x).choose_spec.1

theorem atlasNativeChart_source (A : OrientedAtlas M) (x : M) :
    x ∈ (atlasNativeChart A x).source := (A.covers x).choose_spec.2

theorem atlasNativeChart_interior_source (A : OrientedAtlas M) (x : M)
    (ho : x ∈ orientationLocus M) : x ∈ (nativeInteriorPlaneChart (atlasNativeChart A x)).source := by
  have hs := atlasNativeChart_source A x
  have hp := orientationLocus_implies_native_chart_interior (atlasNativeChart A x) x hs ho
  simpa only [nativeInteriorPlaneChart, OpenPartialHomeomorph.trans_source,
    Set.mem_inter_iff, Set.mem_preimage, modelInteriorPlaneChart, Set.mem_ofPred_eq] using ⟨hs, hp⟩

/-- OUTPUT pointwise generator family from the original native atlas, not a desired orientation input.
Its required local realization as a HomologicalOrientation remains a separate proof. -/
def nativeAtlasPointOrientation (A : OrientedAtlas M) (x : M) (ho : x ∈ orientationLocus M) :
    LocalOrientation x := normalizedChartOrientation
  (nativeInteriorPlaneChart (atlasNativeChart A x)) x (atlasNativeChart_interior_source A x ho)

theorem nativeAtlasPointOrientation_eq_chart (A : OrientedAtlas M) (x : M)
    (ho : x ∈ orientationLocus M) (e : OpenPartialHomeomorph M HalfPlane) (he : e ∈ A.charts)
    (hx : x ∈ (nativeInteriorPlaneChart e).source) :
    nativeAtlasPointOrientation A x ho = normalizedChartOrientation (nativeInteriorPlaneChart e) x hx :=
  normalized_nativeChartOrientation_eq A (atlasNativeChart A x) (atlasNativeChart_mem A x) e he
    x (atlasNativeChart_interior_source A x ho) hx
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeAtlasGenerators -/

/- BEGIN unchanged proof body: NativeAtlasCoherence -/
noncomputable section
open CategoryTheory ContinuousMap Set Module
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry
variable {M : Type} [TopologicalSpace M] [T1Space M]

theorem normalizedChartOrientation_generator_image
    (e : OpenPartialHomeomorph M Plane) (x : M) (hx : x ∈ e.source) :
    normalizedOpenChartLocalH2Map e x hx
      ((canonicalLocalH2Iso x).hom.hom ((normalizedChartOrientation e x hx).hom integralUnit)) =
        (planeLocalH2Orientation 0).hom integralUnit := by
  have hm : (normalizedChartOrientation e x hx).hom ≫ (canonicalLocalH2Iso x).hom ≫
      (normalizedPlaneChartIso e x hx).hom = (planeLocalH2Orientation 0).hom := by
    simp [normalizedChartOrientation, Category.assoc]
  have h := congrArg (fun f => f.hom integralUnit) hm
  exact h

variable [T2Space M] [ChartedSpace HalfPlane M]

/-- Genuine topological orientation OUTPUT from the original native positive atlas.
Every local generator comes from an actual relative singular H2 class on an open neighborhood. -/
def nativeAtlasHomologicalOrientation (A : OrientedAtlas M) : HomologicalOrientation M where
  generator := nativeAtlasPointOrientation A
  locally x hxl := by
    let e := atlasNativeChart A x
    let f := nativeInteriorPlaneChart e
    have he : e ∈ A.charts := atlasNativeChart_mem A x
    have hxf : x ∈ f.source := atlasNativeChart_interior_source A x hxl
    let μ : integralLocalHomology 2 (0 : Plane) := (planeLocalH2Orientation 0).hom integralUnit
    obtain ⟨K, hKs, hKcompact, hxK, a, ha, _hunique⟩ :=
      exists_compact_chart_neighborhood_class 2 f x hxf μ
    let U := interior K
    have hUK : U ⊆ K := interior_subset
    let hKU : MapsTo (ContinuousMap.id M) Kᶜ Uᶜ := fun _ hz hu => hz (hUK hu)
    let res := integralRelativeHomologyMap 2 (ContinuousMap.id M) hKU
    let z : relativeH2 U := (canonicalRelativeH2Iso U).inv.hom (res a)
    refine ⟨U, isOpen_interior, hxK, z, ?_⟩
    intro y hy hyl
    have hyK : y ∈ K := hUK hy
    have hyf : y ∈ f.source := hKs hyK
    let hUy : MapsTo (ContinuousMap.id M) Uᶜ ({y}ᶜ : Set M) :=
      fun z hz heq => by
        have hzy : z = y := heq
        subst z
        exact hz hy
    let hKy : MapsTo (ContinuousMap.id M) Kᶜ ({y}ᶜ : Set M) :=
      fun z hz heq => by
        have hzy : z = y := heq
        subst z
        exact hz hyK
    have hnat := canonicalRelativeH2Iso_restriction (Set.singleton_subset_iff.mpr hy)
    have hv := congrArg (fun g => g.hom z) hnat
    change (canonicalLocalH2Iso y).hom.hom (localRestriction hy z) =
      integralRelativeHomologyMap 2 (ContinuousMap.id M) hUy
        ((canonicalRelativeH2Iso U).hom.hom z) at hv
    have hz : (canonicalRelativeH2Iso U).hom.hom z = res a :=
      (canonicalRelativeH2Iso U).toLinearEquiv.apply_symm_apply (res a)
    rw [hz] at hv
    have hc : integralRelativeHomologyMap 2 (ContinuousMap.id M) hUy (res a) =
        integralRelativeHomologyMap 2 (ContinuousMap.id M) hKy a := by
      have hc := LinearMap.congr_fun
        (integralRelativeHomologyMap_comp 2 (ContinuousMap.id M) (ContinuousMap.id M) hKU hUy) a
      simpa only [res, ContinuousMap.comp_id, LinearMap.comp_apply] using hc.symm
    rw [hc] at hv
    have hvnorm : normalizedOpenChartLocalH2Map f y hyf
        ((canonicalLocalH2Iso y).hom.hom (localRestriction hy z)) = μ := by
      rw [hv]
      exact ha y hyK
    have hgen : normalizedOpenChartLocalH2Map f y hyf
        ((canonicalLocalH2Iso y).hom.hom ((nativeAtlasPointOrientation A y hyl).hom integralUnit)) = μ := by
      rw [nativeAtlasPointOrientation_eq_chart A y hyl e he hyf]
      exact normalizedChartOrientation_generator_image f y hyf
    apply (canonicalLocalH2Iso y).toLinearEquiv.injective
    apply (normalizedPlaneChartIso f y hyf).toLinearEquiv.injective
    change normalizedOpenChartLocalH2Map f y hyf
        ((canonicalLocalH2Iso y).hom.hom (localRestriction hy z)) =
      normalizedOpenChartLocalH2Map f y hyf
        ((canonicalLocalH2Iso y).hom.hom ((nativeAtlasPointOrientation A y hyl).hom integralUnit))
    exact hvnorm.trans hgen.symm
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: NativeAtlasCoherence -/

/- BEGIN unchanged proof body: ChartBallConstancy -/
noncomputable section
open CategoryTheory ContinuousMap Set Metric Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry

/-- Literal actual chart-ball subset, not an orientation certificate. -/
def chartBall {M : Type} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    (p : M) (r : ℝ) : Set M := e.symm '' closedBall (e p) r

theorem chartBall_subset_source {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (p : M) (r : ℝ)
    (hball : closedBall (e p) r ⊆ e.target) : chartBall e p r ⊆ e.source := by
  rintro x ⟨y, hy, rfl⟩
  exact e.map_target (hball hy)

theorem chartBall_coordinate_mem {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (p : M) (r : ℝ)
    (hball : closedBall (e p) r ⊆ e.target) {x : M} (hx : x ∈ chartBall e p r) :
    e x ∈ closedBall (e p) r := by
  rcases hx with ⟨y, hy, rfl⟩
  simpa only [e.right_inv (hball hy)] using hy

def normalizationToZero (y : Plane) :
    integralLocalHomology 2 y →ₗ[ℤ] integralLocalHomology 2 (0 : Plane) :=
  (planeZeroTranslationIso y).hom.hom

theorem centerTranslation_mapsTo (c y : Plane) :
    MapsTo (Homeomorph.addRight (c - y)) ({y}ᶜ : Set Plane) ({c}ᶜ : Set Plane) := by
  intro z hz h
  apply hz
  apply (Homeomorph.addRight (c - y)).injective
  have hy : Homeomorph.addRight (c - y) y = c := by
    change y + (c - y) = c
    abel
  exact h.trans hy.symm

theorem normalizationToZero_center_translation (c y : Plane) :
    (normalizationToZero c).comp
      (integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.addRight (c - y)))
        (centerTranslation_mapsTo c y)) = normalizationToZero y := by
  change (integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.subRight c))
    (fun _ hz => sub_ne_zero.mpr hz)).comp _ = _
  rw [← integralRelativeHomologyMap_comp]
  have hf : (toContinuousMap (Homeomorph.subRight c)).comp
      (toContinuousMap (Homeomorph.addRight (c - y))) =
        toContinuousMap (Homeomorph.subRight y) := by
    apply ContinuousMap.ext
    intro z
    change z + (c - y) - c = z - y
    abel
  simp only [hf]
  rfl

theorem ballComplement_mapsTo (c : Plane) (r : ℝ) (y : Plane) (hy : y ∈ closedBall c r) :
    MapsTo (ContinuousMap.id Plane) (closedBall c r)ᶜ ({y}ᶜ : Set Plane) := by
  intro z hz heq
  change z = y at heq
  subst z
  exact hz hy

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- Every actual relative class on an actual chart-ball has constant normalized local images.
This uses the public original excision square and actual closed-ball translation map. -/
theorem normalized_chartBall_class_constant
    (e : OpenPartialHomeomorph M Plane) (p : M) (hp : p ∈ e.source)
    (r : ℝ) (hr : 0 ≤ r) (hball : closedBall (e p) r ⊆ e.target)
    (a : integralRelativeHomology 2 (chartBall e p r)ᶜ)
    (x : M) (hx : x ∈ chartBall e p r) :
    normalizedOpenChartLocalH2Map e x (chartBall_subset_source e p r hball hx)
      (integralRelativeHomologyMap 2 (ContinuousMap.id M)
        (show (chartBall e p r)ᶜ ⊆ ({x}ᶜ : Set M) from
          fun _ hz heq => hz (heq.symm ▸ hx)) a) =
    normalizedOpenChartLocalH2Map e p hp
      (integralRelativeHomologyMap 2 (ContinuousMap.id M)
        (show (chartBall e p r)ᶜ ⊆ ({p}ᶜ : Set M) from
          fun _ hz heq => hz (heq.symm ▸ ⟨e p, mem_closedBall_self hr, e.left_inv hp⟩)) a) := by
  let C := integralRelativeHomologyOpenPartialHomeomorphIso 2 e (closedBall (e p) r)
    (isCompact_closedBall (e p) r) hball
  let b := C.hom.hom a
  have hpK : p ∈ chartBall e p r := ⟨e p, mem_closedBall_self hr, e.left_inv hp⟩
  have hxp := chartBall_coordinate_mem e p r hball hx
  have hxSquare := LinearMap.congr_fun
    (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction 2 e
      (closedBall (e p) r) (isCompact_closedBall (e p) r) hball x hx) a
  have hpSquare := LinearMap.congr_fun
    (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction 2 e
      (closedBall (e p) r) (isCompact_closedBall (e p) r) hball p hpK) a
  simp only [LinearMap.comp_apply] at hxSquare hpSquare
  change normalizationToZero (e x) _ = normalizationToZero (e p) _
  have hxN := congrArg (normalizationToZero (e x)) hxSquare
  have hpN := congrArg (normalizationToZero (e p)) hpSquare
  have htrans := LinearMap.congr_fun
    (integralRelativeHomologyMap_closedBall_translation 2 (e p) r (e x) hxp) b
  have hnorm := LinearMap.congr_fun (normalizationToZero_center_translation (e p) (e x))
    (integralRelativeHomologyMap 2 (ContinuousMap.id Plane)
      (ballComplement_mapsTo (e p) r (e x) hxp) b)
  simp only [LinearMap.comp_apply] at htrans hnorm
  exact hxN.trans ((hnorm.symm.trans (congrArg (normalizationToZero (e p)) htrans)).trans hpN.symm)
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ChartBallConstancy -/

/- BEGIN unchanged proof body: OrientationLocalConstancy -/
noncomputable section
open CategoryTheory ContinuousMap Set Metric Module
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry
variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- An actual chart-ball may be chosen inside any prescribed open neighborhood. -/
theorem exists_chartBall_inside_open
    (e : OpenPartialHomeomorph M Plane) (p : M) (hp : p ∈ e.source)
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall (e p) r ⊆ e.target ∧
      chartBall e p r ⊆ U ∧ p ∈ interior (chartBall e p r) := by
  have himg : IsOpen (e '' (e.source ∩ U)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left
  have hpimg : e p ∈ e '' (e.source ∩ U) := ⟨p, ⟨hp, hpU⟩, rfl⟩
  obtain ⟨r, hr, hballimg⟩ := nhds_basis_closedBall.mem_iff.mp (himg.mem_nhds hpimg)
  have hball : closedBall (e p) r ⊆ e.target := by
    intro y hy
    rcases hballimg hy with ⟨z, hz, rfl⟩
    exact e.map_source hz.1
  have hKU : chartBall e p r ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    rcases hballimg hy with ⟨z, hz, rfl⟩
    simpa only [e.left_inv hz.1] using hz.2
  have hV : IsOpen (e.symm '' ball (e p) r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball)
  have hpV : p ∈ e.symm '' ball (e p) r := ⟨e p, mem_ball_self hr, e.left_inv hp⟩
  exact ⟨r, hr, hball, hKU, interior_maximal (image_mono ball_subset_closedBall) hV hpV⟩

/-- Actual restriction from a neighborhood to a smaller closed set commutes with localization. -/
theorem canonicalLocalH2_restrict_relativeClass {U K : Set M} (hKU : K ⊆ U)
    (z : relativeH2 U) (x : M) (hx : x ∈ K) :
    (canonicalLocalH2Iso x).hom.hom (localRestriction (hKU hx) z) =
      integralRelativeHomologyMap 2 (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) Kᶜ ({x}ᶜ : Set M) from by
          intro y hy heq
          change y = x at heq
          subst y
          exact hy hx)
        (integralRelativeHomologyMap 2 (ContinuousMap.id M)
          (show MapsTo (ContinuousMap.id M) Uᶜ Kᶜ from fun _ hy hk => hy (hKU hk))
          ((canonicalRelativeH2Iso U).hom.hom z)) := by
  let hUK : MapsTo (ContinuousMap.id M) Uᶜ Kᶜ := fun _ hy hk => hy (hKU hk)
  let hKx : MapsTo (ContinuousMap.id M) Kᶜ ({x}ᶜ : Set M) := by
    intro y hy heq
    change y = x at heq
    subst y
    exact hy hx
  have hv := congrArg (fun g => g.hom z)
    (canonicalRelativeH2Iso_restriction (singleton_subset_iff.mpr (hKU hx)))
  have hc := LinearMap.congr_fun
    (integralRelativeHomologyMap_comp 2 (ContinuousMap.id M) (ContinuousMap.id M) hUK hKx)
      ((canonicalRelativeH2Iso U).hom.hom z)
  simp only [ContinuousMap.comp_id, LinearMap.comp_apply] at hc
  exact hv.trans hc

/-- All points in an actual open plane chart have the genuine nonzero local-H2 fiber. -/
theorem openChart_orientationLocus (e : OpenPartialHomeomorph M Plane) (x : M) (hx : x ∈ e.source) :
    x ∈ orientationLocus M := ⟨normalizedChartOrientation e x hx⟩

def orientationChartValue (o : HomologicalOrientation M) (e : OpenPartialHomeomorph M Plane)
    (x : e.source) : integralLocalHomology 2 (0 : Plane) :=
  normalizedOpenChartLocalH2Map e x x.property
    ((canonicalLocalH2Iso (x : M)).hom.hom
      ((o.generator x (openChart_orientationLocus e x x.property)).hom integralUnit))

/-- Genuine local relative classes force normalized orientation values to be locally constant. -/
theorem orientationChartValue_isLocallyConstant (o : HomologicalOrientation M)
    (e : OpenPartialHomeomorph M Plane) : IsLocallyConstant (orientationChartValue o e) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨U, hU, hxU, z, hz⟩ := o.locally x (openChart_orientationLocus e x x.property)
  obtain ⟨r, hr, hball, hKU, hxKint⟩ := exists_chartBall_inside_open e x x.property U hU hxU
  let K := chartBall e x r
  let hUK : MapsTo (ContinuousMap.id M) Uᶜ Kᶜ := fun _ hy hk => hy (hKU hk)
  let a := integralRelativeHomologyMap 2 (ContinuousMap.id M) hUK
    ((canonicalRelativeH2Iso U).hom.hom z)
  let V : Set e.source := Subtype.val ⁻¹' interior K
  refine ⟨V, isOpen_interior.preimage continuous_subtype_val, hxKint, ?_⟩
  intro y hy
  have hyK : (y : M) ∈ K := interior_subset hy
  have hxK : (x : M) ∈ K := interior_subset hxKint
  have hresy := canonicalLocalH2_restrict_relativeClass hKU z y hyK
  have hresx := canonicalLocalH2_restrict_relativeClass hKU z x hxK
  rw [hz y (hKU hyK) (openChart_orientationLocus e y y.property)] at hresy
  rw [hz x (hKU hxK) (openChart_orientationLocus e x x.property)] at hresx
  have hnormy := congrArg (normalizedOpenChartLocalH2Map e y y.property) hresy
  have hnormx := congrArg (normalizedOpenChartLocalH2Map e x x.property) hresx
  exact hnormy.trans ((normalized_chartBall_class_constant e x x.property r hr.le hball a y hyK).trans hnormx.symm)

/-- Connected source is used on the actual chart domain, not an abstract rank condition. -/
theorem orientationChartValue_eq_of_isPreconnected (o : HomologicalOrientation M)
    (e : OpenPartialHomeomorph M Plane) (he : IsPreconnected e.source)
    (x y : e.source) : orientationChartValue o e x = orientationChartValue o e y := by
  letI : PreconnectedSpace e.source := isPreconnected_iff_preconnectedSpace.mp he
  exact (orientationChartValue_isLocallyConstant o e).apply_eq_of_preconnectedSpace x y
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: OrientationLocalConstancy -/

/- BEGIN unchanged proof body: ConnectedChartObstruction -/
noncomputable section
open CategoryTheory Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open DifferentialGeometry.Topology SurfaceLocalGeometry
variable {M : Type} [TopologicalSpace M] [T2Space M]

theorem orientationChartValue_overlap_det_sign (o : HomologicalOrientation M)
    (e f : OpenPartialHomeomorph M Plane) (x : M) (he : x ∈ e.source) (hf : x ∈ f.source)
    (hd : DifferentiableAt ℝ (e.symm.trans f) (e x))
    (hd' : DifferentiableAt ℝ (e.symm.trans f).symm ((e.symm.trans f) (e x))) :
    (SignType.sign (LinearMap.det (fderiv ℝ (e.symm.trans f) (e x)).toLinearMap) : ℤ) •
      orientationChartValue o e ⟨x, he⟩ = orientationChartValue o f ⟨x, hf⟩ := by
  have h := integralLocalHomology_openChart_maps_eq_det_sign e f x he hf hd hd'
  have hn : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hn] at h
  have hv := LinearMap.congr_fun h
    ((canonicalLocalH2Iso x).hom.hom
      ((o.generator x (openChart_orientationLocus e x he)).hom integralUnit))
  exact hv

theorem orientationChartValue_ne_neg (o : HomologicalOrientation M)
    (e : OpenPartialHomeomorph M Plane) (x : e.source) :
    orientationChartValue o e x ≠ -orientationChartValue o e x := by
  intro h
  apply localOrientation_generator_ne_neg (o.generator x (openChart_orientationLocus e x x.property))
  apply (canonicalLocalH2Iso (x : M)).toLinearEquiv.injective
  apply (normalizedPlaneChartIso e x x.property).toLinearEquiv.injective
  simpa [normalizedPlaneChartIso_hom, orientationChartValue] using h

/-- Two connected genuine plane-chart sources with a positive and a negative overlap cannot
carry a genuine locally realized integral orientation. Hypotheses describe actual charts,
actual overlap points and actual derivatives; no orientation/exclusion certificate is an input. -/
theorem two_connected_charts_opposite_overlap_obstruction
    (e f : OpenPartialHomeomorph M Plane)
    (heConnected : IsPreconnected e.source) (hfConnected : IsPreconnected f.source)
    (xp xm : M) (hep : xp ∈ e.source) (hfp : xp ∈ f.source)
    (hem : xm ∈ e.source) (hfm : xm ∈ f.source)
    (hdp : DifferentiableAt ℝ (e.symm.trans f) (e xp))
    (hdp' : DifferentiableAt ℝ (e.symm.trans f).symm ((e.symm.trans f) (e xp)))
    (hdm : DifferentiableAt ℝ (e.symm.trans f) (e xm))
    (hdm' : DifferentiableAt ℝ (e.symm.trans f).symm ((e.symm.trans f) (e xm)))
    (hpos : 0 < LinearMap.det (fderiv ℝ (e.symm.trans f) (e xp)).toLinearMap)
    (hneg : LinearMap.det (fderiv ℝ (e.symm.trans f) (e xm)).toLinearMap < 0) :
    ¬ Nonempty (HomologicalOrientation M) := by
  rintro ⟨o⟩
  have hp := orientationChartValue_overlap_det_sign o e f xp hep hfp hdp hdp'
  have hm := orientationChartValue_overlap_det_sign o e f xm hem hfm hdm hdm'
  have sp := sign_pos hpos
  have sm := _root_.sign_neg hneg
  have hp' : orientationChartValue o e ⟨xp, hep⟩ = orientationChartValue o f ⟨xp, hfp⟩ := by
    simpa only [sp, SignType.coe_one, one_smul] using hp
  have hm' : -orientationChartValue o e ⟨xm, hem⟩ = orientationChartValue o f ⟨xm, hfm⟩ := by
    have smInt : (SignType.sign
        (LinearMap.det (fderiv ℝ (e.symm.trans f) (e xm)).toLinearMap) : ℤ) = -1 := by
      rw [sm]
      rfl
    rw [smInt] at hm
    simpa only [neg_zsmul, one_zsmul] using hm
  have heq := orientationChartValue_eq_of_isPreconnected o e heConnected ⟨xp, hep⟩ ⟨xm, hem⟩
  have hfq := orientationChartValue_eq_of_isPreconnected o f hfConnected ⟨xp, hfp⟩ ⟨xm, hfm⟩
  apply orientationChartValue_ne_neg o e ⟨xp, hep⟩
  exact hp'.trans (hfq.trans (hm'.symm.trans (congrArg Neg.neg heq.symm)))
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ConnectedChartObstruction -/

/- BEGIN unchanged proof body: ActualPlaneChartInverse -/
noncomputable section
open CategoryTheory Set Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry
/-- The inverse operator is constructed from the actual nonzero finite-dimensional determinant. -/
def planeDerivativeEquiv (L : Plane →L[ℝ] Plane) (h : LinearMap.det L.toLinearMap ≠ 0) :
    Plane ≃L[ℝ] Plane :=
  (LinearMap.equivOfIsUnitDet (f := L.toLinearMap) (isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv

@[simp] theorem planeDerivativeEquiv_coe (L : Plane →L[ℝ] Plane)
    (h : LinearMap.det L.toLinearMap ≠ 0) : (planeDerivativeEquiv L h : Plane →L[ℝ] Plane) = L := by
  apply ContinuousLinearMap.ext
  intro x
  simp [planeDerivativeEquiv]

/-- The actual chart inverse is differentiable from its forward derivative; no extra smooth
inverse certificate and no derivative of a whole surface homeomorphism is assumed. -/
theorem actualPlaneChart_inverse_differentiableAt (e : OpenPartialHomeomorph Plane Plane)
    (x : Plane) (hx : x ∈ e.source) (L : Plane →L[ℝ] Plane)
    (hf : HasFDerivAt e L x) (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    DifferentiableAt ℝ e.symm (e x) := by
  let D := planeDerivativeEquiv L hdet
  have hf' : HasFDerivAt e (D : Plane →L[ℝ] Plane) (e.symm (e x)) := by
    rw [e.left_inv hx]
    simpa only [D, planeDerivativeEquiv_coe] using hf
  exact (e.hasFDerivAt_symm (e.map_source hx) hf').differentiableAt

variable {M : Type} [TopologicalSpace M] [T2Space M]
/-- The connected-chart obstruction needs only genuine forward derivatives at the two overlaps;
actual chart inverses and their derivatives are generated from the nonzero determinant. -/
theorem two_connected_charts_opposite_overlap_obstruction_of_hasFDerivAt
    (e f : OpenPartialHomeomorph M Plane)
    (heConnected : IsPreconnected e.source) (hfConnected : IsPreconnected f.source)
    (xp xm : M) (hep : xp ∈ e.source) (hfp : xp ∈ f.source)
    (hem : xm ∈ e.source) (hfm : xm ∈ f.source)
    (Lp Lm : Plane →L[ℝ] Plane)
    (hdp : HasFDerivAt (e.symm.trans f) Lp (e xp))
    (hdm : HasFDerivAt (e.symm.trans f) Lm (e xm))
    (hpos : 0 < LinearMap.det Lp.toLinearMap)
    (hneg : LinearMap.det Lm.toLinearMap < 0) : ¬ Nonempty (HomologicalOrientation M) := by
  have hpSource : e xp ∈ (e.symm.trans f).source := by
    change e xp ∈ e.target ∧ e.symm (e xp) ∈ f.source
    exact ⟨e.map_source hep, by rwa [e.left_inv hep]⟩
  have hmSource : e xm ∈ (e.symm.trans f).source := by
    change e xm ∈ e.target ∧ e.symm (e xm) ∈ f.source
    exact ⟨e.map_source hem, by rwa [e.left_inv hem]⟩
  apply two_connected_charts_opposite_overlap_obstruction e f heConnected hfConnected xp xm hep hfp hem hfm
    hdp.differentiableAt
    (actualPlaneChart_inverse_differentiableAt (e.symm.trans f) (e xp) hpSource Lp hdp (ne_of_gt hpos))
    hdm.differentiableAt
    (actualPlaneChart_inverse_differentiableAt (e.symm.trans f) (e xm) hmSource Lm hdm (ne_of_lt hneg))
  · rw [hdp.fderiv]
    exact hpos
  · rw [hdm.fderiv]
    exact hneg
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ActualPlaneChartInverse -/

/- BEGIN unchanged proof body: ActualCoreOrientationCaller -/
noncomputable section
open Set
set_option autoImplicit false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceGenus
/-- The literal original Core0 positive native atlas supplies a genuine coherent local H2 orientation. -/
def actualCoreHomologicalOrientation (S : CompactSurfaceCore.{0}) : HomologicalOrientation S.carrier :=
  nativeAtlasHomologicalOrientation S.orientation
/-- Any whole homeomorphism transports that output; no derivative of the homeomorphism is used. -/
def actualCoreHomologicalOrientation_homeomorph (S : CompactSurfaceCore.{0})
    {Y : Type} [TopologicalSpace Y] (e : S.carrier ≃ₜ Y) : HomologicalOrientation Y :=
  (actualCoreHomologicalOrientation S).transport e
#check actualCoreHomologicalOrientation
#print axioms actualCoreHomologicalOrientation
#check actualCoreHomologicalOrientation_homeomorph
#print axioms actualCoreHomologicalOrientation_homeomorph
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ActualCoreOrientationCaller -/

/- BEGIN unchanged proof body: ActualUniverseOrientationCaller -/
noncomputable section
open Set
set_option autoImplicit false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceGenus SurfaceGenusUniverse
universe u
/-- The fixed native Universe supplier preserves the original Core atlas in a genuine small Core. -/
def actualCoreSmallHomologicalOrientation (S : CompactSurfaceCore.{u}) :
    HomologicalOrientation (smallCore S).carrier := actualCoreHomologicalOrientation (smallCore S)
/-- An arbitrary whole homeomorphism from the original universe-u Core to a Type0 target.
Only the accepted genuine native shrinking homeomorphism is composed with that homeomorphism. -/
def actualCoreHomologicalOrientation_homeomorph_toSmallTarget (S : CompactSurfaceCore.{u})
    {Y : Type} [TopologicalSpace Y] (e : S.carrier ≃ₜ Y) : HomologicalOrientation Y := by
  letI : Small.{0} S.carrier := carrierSmall S.carrier
  let h : S.carrier ≃ₜ (smallCore S).carrier := smallHomeomorph S.carrier
  let e0 : (smallCore S).carrier ≃ₜ Y := h.symm.trans e
  exact (actualCoreSmallHomologicalOrientation S).transport e0
set_option pp.universes true in
#check actualCoreSmallHomologicalOrientation
#print axioms actualCoreSmallHomologicalOrientation
set_option pp.universes true in
#check actualCoreHomologicalOrientation_homeomorph_toSmallTarget
#print axioms actualCoreHomologicalOrientation_homeomorph_toSmallTarget
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ActualUniverseOrientationCaller -/

/- BEGIN unchanged proof body: ActualNonOrientableSeam -/
noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.SurfaceTopologicalOrientation
open SurfaceLocalGeometry SurfaceClassificationHomology SurfaceClassificationNativeBoundary
open LeanEval.Topology.ClassificationOfSurfaces
universe u
/-- The two independently constructed plane coordinate maps agree literally by their coordinates. -/
theorem actualComplexModelPlane_coordinates_eq (z : ℂ) :
    complexModelPlaneHomeomorph z = complexNativePlaneCoordinates z := by
  ext k
  fin_cases k
  · change complexModelPlaneHomeomorph z 0 = complexNativePlaneCoordinates z 0
    rw [complexNativePlaneCoordinates_zero]
    exact (complexModelPlaneHomeomorph_coordinates z).1
  · change complexModelPlaneHomeomorph z 1 = complexNativePlaneCoordinates z 1
    rw [complexNativePlaneCoordinates_one]
    exact (complexModelPlaneHomeomorph_coordinates z).2

/-- The upper formula is used on an actual open neighbourhood, rather than outside the chart domain. -/
theorem nonOrientableANativeChart_upper_hasFDerivAt {S : Type u} [TopologicalSpace S]
    [ChartedSpace HalfPlane S] (p n : ℕ) (e : S ≃ₜ Quot (NonOrientableRel p n))
    (i : Fin p) (v : Plane)
    (ht : v 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (hh : 0 < v 0) :
    HasFDerivAt ((nonOrientableANativeChart p n e i).symm.trans
      (nonOrientableInteriorNativeChart p n))
      (seamExponentialDerivative (nonOrientableAEdgeCenter p n i 0 : ℂ) (-1) v) v := by
  apply (seamExponentialMap_hasFDerivAt (nonOrientableAEdgeCenter p n i 0 : ℂ) (-1) v).congr_of_eventuallyEq
  have hc0 : Continuous (fun z : Plane => z 0) := by fun_prop
  have hc1 : Continuous (fun z : Plane => z 1) := by fun_prop
  have htN : ∀ᶠ z in 𝓝 v, z 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) :=
    (isOpen_Ioo.preimage hc1).mem_nhds ht
  have hhN : ∀ᶠ z in 𝓝 v, 0 < z 0 := (isOpen_lt continuous_const hc0).mem_nhds hh
  filter_upwards [htN, hhN] with z hzt hzh
  change nonOrientableInteriorNativeChart p n ((nonOrientableANativeChart p n e i).symm z) = _
  rw [(nonOrientableANativeChart_upper_overlap_native p n e i z hzt hzh).2,
    actualComplexModelPlane_coordinates_eq]
  simp [seamExponentialMap, seamComplexCoordinates_apply]

/-- The lower formula gives the genuine derivative on its other open overlap component. -/
theorem nonOrientableANativeChart_lower_hasFDerivAt {S : Type u} [TopologicalSpace S]
    [ChartedSpace HalfPlane S] (p n : ℕ) (e : S ≃ₜ Quot (NonOrientableRel p n))
    (i : Fin p) (v : Plane)
    (ht : v 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (hh : v 0 < 0) :
    HasFDerivAt ((nonOrientableANativeChart p n e i).symm.trans
      (nonOrientableInteriorNativeChart p n))
      (seamExponentialDerivative (nonOrientableAEdgeCenter p n i 1 : ℂ) 1 v) v := by
  apply (seamExponentialMap_hasFDerivAt (nonOrientableAEdgeCenter p n i 1 : ℂ) 1 v).congr_of_eventuallyEq
  have hc0 : Continuous (fun z : Plane => z 0) := by fun_prop
  have hc1 : Continuous (fun z : Plane => z 1) := by fun_prop
  have htN : ∀ᶠ z in 𝓝 v, z 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) :=
    (isOpen_Ioo.preimage hc1).mem_nhds ht
  have hhN : ∀ᶠ z in 𝓝 v, z 0 < 0 := (isOpen_lt hc0 continuous_const).mem_nhds hh
  filter_upwards [htN, hhN] with z hzt hzh
  change nonOrientableInteriorNativeChart p n ((nonOrientableANativeChart p n e i).symm z) = _
  rw [(nonOrientableANativeChart_lower_overlap_native p n e i z hzt hzh).2,
    actualComplexModelPlane_coordinates_eq]
  simp [seamExponentialMap, seamComplexCoordinates_apply]

/-- The original native positive atlas cannot map homeomorphically to the genuine same-direction
nonorientable quotient. Only the minimal one-boundary target needed by the final genus consumer is supplied. -/
theorem nonOrientable_singleBoundary_no_homeomorph (S : SurfaceGenus.CompactSurfaceCore.{u})
    (p : ℕ) (hp : 1 ≤ p) : ¬ Nonempty (S.carrier ≃ₜ Quot (NonOrientableRel p 1)) := by
  rintro ⟨e⟩
  letI : T2Space (Quot (NonOrientableRel p 1)) := e.t2Space
  let i : Fin p := ⟨0, by omega⟩
  let E := nonOrientableANativeChart p 1 e i
  let F := nonOrientableInteriorNativeChart p 1
  let vp : Plane := nativeFoldCoordinateHomeomorph (0, -1)
  let vm : Plane := nativeFoldCoordinateHomeomorph (0, 1)
  have hw : 0 < nonOrientableAHalfWidth p 1 := (nonOrientableAHalfWidth_bounds p 1 i).1
  have hTp : vp ∈ E.target := by
    rw [nonOrientableANativeChart_target]
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, -1))).1 ∈ Ioo (-nonOrientableAHalfWidth p 1) (nonOrientableAHalfWidth p 1)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩
  have hTm : vm ∈ E.target := by
    rw [nonOrientableANativeChart_target]
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, 1))).1 ∈ Ioo (-nonOrientableAHalfWidth p 1) (nonOrientableAHalfWidth p 1)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩
  have hvtp : vp 1 ∈ Ioo (-nonOrientableAHalfWidth p 1) (nonOrientableAHalfWidth p 1) := by
    rw [(nativeFoldCoordinateHomeomorph_coordinates (0, -1)).2]
    exact ⟨neg_lt_zero.mpr hw, hw⟩
  have hvtm : vm 1 ∈ Ioo (-nonOrientableAHalfWidth p 1) (nonOrientableAHalfWidth p 1) := by
    rw [(nativeFoldCoordinateHomeomorph_coordinates (0, 1)).2]
    exact ⟨neg_lt_zero.mpr hw, hw⟩
  have hvp : vp 0 < 0 := by rw [(nativeFoldCoordinateHomeomorph_coordinates (0, -1)).1]; norm_num
  have hvm : 0 < vm 0 := by rw [(nativeFoldCoordinateHomeomorph_coordinates (0, 1)).1]; norm_num
  let xp := E.symm vp
  let xm := E.symm vm
  have hep : xp ∈ E.source := E.map_target hTp
  have hem : xm ∈ E.source := E.map_target hTm
  have hfp : xp ∈ F.source := (nonOrientableANativeChart_lower_overlap_native p 1 e i vp hvtp hvp).1
  have hfm : xm ∈ F.source := (nonOrientableANativeChart_upper_overlap_native p 1 e i vm hvtm hvm).1
  have heConnected : IsPreconnected E.source := (nonOrientableANativeChart_source_connected p 1 e i).isPreconnected
  have hfConnected : IsPreconnected F.source :=
    (actualInteriorNativeChart_source_connected _ (nonOrientableRel_outside_discInterior p 1)).isPreconnected
  have hdp := nonOrientableANativeChart_lower_hasFDerivAt p 1 e i vp hvtp hvp
  have hdm := nonOrientableANativeChart_upper_hasFDerivAt p 1 e i vm hvtm hvm
  have hExP : E xp = vp := E.right_inv hTp
  have hExM : E xm = vm := E.right_inv hTm
  have hno := two_connected_charts_opposite_overlap_obstruction_of_hasFDerivAt E F
    heConnected hfConnected xp xm hep hfp hem hfm
    (seamExponentialDerivative (nonOrientableAEdgeCenter p 1 i 1 : ℂ) 1 vp)
    (seamExponentialDerivative (nonOrientableAEdgeCenter p 1 i 0 : ℂ) (-1) vm)
    (by rwa [hExP]) (by rwa [hExM])
    (seamExponentialDerivative_positive _ (Circle.coe_ne_zero _) vp)
    (seamExponentialDerivative_negative _ (Circle.coe_ne_zero _) vm)
  exact hno ⟨actualCoreHomologicalOrientation_homeomorph_toSmallTarget S e⟩
end KnotHolonomy.Geometry.SurfaceTopologicalOrientation
end
/- END unchanged proof body: ActualNonOrientableSeam -/

