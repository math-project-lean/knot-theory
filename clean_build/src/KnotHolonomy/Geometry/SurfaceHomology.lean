import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Homotopy.Equiv

/-!
# Actual rational first singular homology and homological genus relations

The coefficient module is the actual universe lift of Q, explicitly linearly
isomorphic to Q. Genus is an actual H1 linear-isomorphism predicate, not a
numerical field or an unconditional finrank/2 definition. No finite/even
homology theorem for arbitrary surfaces is assumed.
-/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Geometry.SurfaceHomology

/-- Actual rank-one rational coefficients in the same object universe as the space. -/
abbrev rationalCoefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

def rationalCoefficientLinearEquiv : rationalCoefficient.{u} ≃ₗ[ℚ] ℚ := ULift.moduleEquiv

theorem rationalCoefficient_finrank : Module.finrank ℚ rationalCoefficient.{u} = 1 := by
  rw [rationalCoefficientLinearEquiv.finrank_eq]
  simp

/-- The actual first singular homology functor with actual rational coefficients. -/
abbrev H1Functor : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj rationalCoefficient.{u}

abbrev H1Object (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℚ :=
  H1Functor.obj (TopCat.of X)

/-- The underlying actual rational module of first singular homology. -/
abbrev H1Q (X : Type u) [TopologicalSpace X] : Type u := H1Object X

/-- Actual rational first homology has dimension 2g, certified by a genuine linear isomorphism. -/
def HasHomologicalGenus (X : Type u) [TopologicalSpace X] (g : ℕ) : Prop :=
  Nonempty (H1Q X ≃ₗ[ℚ] (Fin (2 * g) → ℚ))

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem finiteDimensional_of_hasHomologicalGenus {g : ℕ} (h : HasHomologicalGenus X g) :
    FiniteDimensional ℚ (H1Q X) := by
  obtain ⟨e⟩ := h
  exact e.symm.finiteDimensional

theorem finrank_of_hasHomologicalGenus {g : ℕ} (h : HasHomologicalGenus X g) :
    Module.finrank ℚ (H1Q X) = 2 * g := by
  obtain ⟨e⟩ := h
  rw [e.finrank_eq]
  simp

theorem even_finrank_of_hasHomologicalGenus {g : ℕ} (h : HasHomologicalGenus X g) :
    Even (Module.finrank ℚ (H1Q X)) := by
  refine ⟨g, ?_⟩
  rw [finrank_of_hasHomologicalGenus h]
  omega

theorem hasHomologicalGenus_unique {g h : ℕ}
    (hg : HasHomologicalGenus X g) (hh : HasHomologicalGenus X h) : g = h := by
  have h₁ := finrank_of_hasHomologicalGenus hg
  have h₂ := finrank_of_hasHomologicalGenus hh
  omega

/-- Actual H1 linear equivalences transport the homological genus relation. -/
theorem hasHomologicalGenus_iff_of_linearEquiv (e : H1Q X ≃ₗ[ℚ] H1Q Y) (g : ℕ) :
    HasHomologicalGenus X g ↔ HasHomologicalGenus Y g := by
  constructor
  · rintro ⟨v⟩
    exact ⟨e.symm.trans v⟩
  · rintro ⟨v⟩
    exact ⟨e.trans v⟩

/-- An actual homotopy gives equality of the actual first singular-homology maps. -/
theorem H1_map_eq_of_homotopy {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) :
    H1Functor.map (TopCat.ofHom f) = H1Functor.map (TopCat.ofHom g) := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map (TopCat.ofHom f)) 1 =
    HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map (TopCat.ofHom g)) 1
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{u} ℚ) (X := TopCat.of X) (Y := TopCat.of Y)
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H rationalCoefficient 1

theorem H1_map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    H1Functor.map (TopCat.ofHom f) = H1Functor.map (TopCat.ofHom g) :=
  H1_map_eq_of_homotopy h.some

/-- The actual maps of a homotopy equivalence induce an actual categorical H1 isomorphism. -/
def homotopyEquivH1Iso (e : ContinuousMap.HomotopyEquiv X Y) : H1Object X ≅ H1Object Y where
  hom := H1Functor.map (TopCat.ofHom e.toFun)
  inv := H1Functor.map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← H1Functor.map_comp]
    exact (H1_map_eq_of_homotopic e.left_inv).trans (H1Functor.map_id (TopCat.of X))
  inv_hom_id := by
    rw [← H1Functor.map_comp]
    exact (H1_map_eq_of_homotopic e.right_inv).trans (H1Functor.map_id (TopCat.of Y))

/-- Genuine linear H1 equivalence induced by the actual homotopy equivalence. -/
def homotopyEquivH1LinearEquiv (e : ContinuousMap.HomotopyEquiv X Y) : H1Q X ≃ₗ[ℚ] H1Q Y :=
  (homotopyEquivH1Iso e).toLinearEquiv

theorem hasHomologicalGenus_iff_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (g : ℕ) :
    HasHomologicalGenus X g ↔ HasHomologicalGenus Y g :=
  hasHomologicalGenus_iff_of_linearEquiv (homotopyEquivH1LinearEquiv e) g

end KnotHolonomy.Geometry.SurfaceHomology

