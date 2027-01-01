import Mathlib.Topology.Sets.Compacts
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import KnotHolonomy.Geometry.SurfaceHomology
import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
SOURCE-FIRST, UNBUILT: the actual support diagram and its colimit, not an
assumed compact-support cohomology or a final PD/epi result. The underlying
relative cohomology and coefficient object are the existing literal ones.
This does not construct the open-cover MV diagram, cofinal comparison,
filtered-colimit exactness, above-four vanishing or cap naturality.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.CompactSupportCohomology064

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open TopologicalSpace

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The SAME actual pair, not a replacement cochain model. -/
def supportPair (K : Compacts X) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of X) (K : Set X)ᶜ

/-- Enlarging support reverses the map of pairs. Cohomology reverses it again. -/
def supportPairMap {K L : Compacts X} (hKL : K ≤ L) :
    supportPair L ⟶ supportPair K :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hx hxK => hx (hKL hxK))

@[simp]
theorem supportPairMap_id (K : Compacts X) :
    supportPairMap (le_refl K) = 𝟙 (supportPair K) := by
  exact TopPair.ofSubsetMap_id (fun _ hx => hx)

@[simp]
theorem supportPairMap_comp {K L M : Compacts X}
    (hKL : K ≤ L) (hLM : L ≤ M) :
    supportPairMap hLM ≫ supportPairMap hKL = supportPairMap (hKL.trans hLM) := by
  unfold supportPairMap
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
    (g := 𝟙 (TopCat.of X)) (g' := 𝟙 (TopCat.of X))
    (B := (M : Set X)ᶜ) (B' := (L : Set X)ᶜ) (B'' := (K : Set X)ᶜ)
    (fun _ hx hxL => hx (hLM hxL))
    (fun _ hx hxK => hx (hKL hxK))
    (fun _ hx hxK => hx (hLM (hKL hxK)))
    (Category.id_comp _)

/-- The covariant support diagram on the EXISTING ordered type of compacts.
Its filtered structure is supplied by the existing semilattice/nonempty
instance, not a new axiom or a new proof of filtered-colimit exactness. -/
def supportCohomologyDiagram (n : ℕ) : Compacts X ⥤ ModuleCat.{u} ℚ where
  obj K := (supportPair K).singularCohomology
    rationalCoefficient.{u} ℚ rationalCoefficient.{u} n
  map h := TopPair.singularCohomologyMap
    (R := rationalCoefficient.{u}) (k := ℚ) (M := rationalCoefficient.{u})
    (supportPairMap (leOfHom h)) n
  map_id K := by
    change TopPair.singularCohomologyMap
      (R := rationalCoefficient.{u}) (k := ℚ) (M := rationalCoefficient.{u})
      (supportPairMap (le_refl K)) n = _
    rw [supportPairMap_id, TopPair.singularCohomologyMap_id]
  map_comp {K L M} f g := by
    rw [← TopPair.singularCohomologyMap_comp]
    exact congrArg
      (fun k : supportPair M ⟶ supportPair K => TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := rationalCoefficient.{u}) k n)
      (supportPairMap_comp (leOfHom f) (leOfHom g)).symm

/-- Compact-support cohomology is CONSTRUCTED from the actual relative groups.
This definition does not identify a fixed support group with this colimit. -/
def compactSupportCohomology (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} ℚ :=
  colimit (supportCohomologyDiagram (X := X) n)

/-- The actual structure map, retaining the original rational coefficient object. -/
def supportClassToColimit (n : ℕ) (K : Compacts X) :
    (supportPair K).singularCohomology rationalCoefficient.{u} ℚ rationalCoefficient.{u} n ⟶
      compactSupportCohomology X n :=
  colimit.ι (supportCohomologyDiagram (X := X) n) K

@[reassoc]
theorem supportClassToColimit_compat (n : ℕ) {K L : Compacts X} (hKL : K ≤ L) :
    (supportCohomologyDiagram (X := X) n).map (homOfLE hKL) ≫
      supportClassToColimit n L = supportClassToColimit n K :=
  colimit.w (supportCohomologyDiagram (X := X) n) (homOfLE hKL)

end KnotHolonomy.ContractRevision20261114.CompactSupportCohomology064
