import KnotHolonomy.ContractRevision20261114.CompactSupportCohomology064
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Basic.UnivLE
import Mathlib.Logic.Small.Defs

/-!
SOURCE-FIRST TYPED DRAFT / UNBUILT. Exactly three literal heads.
The actual space and support pairs are in Type0/TopPair0. The coefficient
category has arbitrary carrier universeu: original chain Runit stays
rationalCoefficient.{u}=ULiftQ, and only the SAME constant Hom target T
varies. The scalar ring remains Q:Type0; all degrees and empty X survive.

This is a NEW small-base application of the existing independent-universe
TopPair cohomology core and stock small-shape ModuleCat colimits. It is NOT
an application of the SAME-u012 wrapper to a mismatched target. No caller
HasColimits, AB5, injectivity, exactness or vanishing premise is added.
At u=0 the three formulas agree with the corresponding012 formulas; no
specialization declaration is added here. At u>0 no rfl comparison with
old scalar064's Runit0 is asserted.

Old012/064/001 and all frozen sources remain unchanged. No exact-filtered
colimit adapter, Kronecker, downstream MV/vanishing batch, native varying
local-system/cochain identity, actual cap or current-family application is
claimed. Actual elaboration, instances, generated ALLowners and native
binding are UNKNOWN. This source and auxiliary parents are UNBUILT;
independent review PENDING and formal/technical/completion credit0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportCohomology074

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open CompactSupportCohomology064 TopologicalSpace

universe u
variable {X : Type} [TopologicalSpace X]

/-- Literal original supportPair0 geometry and Runit.u, with ONE fixed
arbitrary target T throughout the entire support functor. -/
def targetSupportCohomologyDiagram (T : ModuleCat.{u} ℚ) (n : ℕ) :
    Compacts X ⥤ ModuleCat.{u} ℚ where
  obj K := (supportPair K).singularCohomology rationalCoefficient.{u} ℚ T n
  map h := TopPair.singularCohomologyMap
    (R := rationalCoefficient.{u}) (k := ℚ) (M := T)
    (supportPairMap (leOfHom h)) n
  map_id K := by
    change TopPair.singularCohomologyMap
      (R := rationalCoefficient.{u}) (k := ℚ) (M := T)
      (supportPairMap (le_refl K)) n = _
    rw [supportPairMap_id, TopPair.singularCohomologyMap_id]
  map_comp {K L N} f g := by
    rw [← TopPair.singularCohomologyMap_comp]
    exact congrArg
      (fun k : supportPair N ⟶ supportPair K => TopPair.singularCohomologyMap
        (R := rationalCoefficient.{u}) (k := ℚ) (M := T) k n)
      (supportPairMap_comp (leOfHom f) (leOfHom g)).symm

/-- The colimit of that SAME actual small-base/large-target diagram. -/
def targetCompactSupportCohomology (X : Type) [TopologicalSpace X]
    (T : ModuleCat.{u} ℚ) (n : ℕ) : ModuleCat.{u} ℚ :=
  colimit (targetSupportCohomologyDiagram (X := X) T n)

/-- The actual colimit coprojection, not a supplied support-class map. -/
def targetSupportClassToColimit (T : ModuleCat.{u} ℚ) (n : ℕ) (K : Compacts X) :
    (supportPair K).singularCohomology rationalCoefficient.{u} ℚ T n ⟶
      targetCompactSupportCohomology X T n :=
  colimit.ι (targetSupportCohomologyDiagram (X := X) T n) K

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportCohomology074
