import PD071056BoundaryNaturalityV2
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

/-- The actual middle term of the original signed row, not a freely chosen replacement. -/
def dualSupportMiddleIso {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    (dualSupportRow K L).X₂.homology q ≅
      supportCohomology (TopCat.of Y) coeff K q ⊞ supportCohomology (TopCat.of Y) coeff L q := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α:=ℕ) ℚ coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) q
  exact F.mapIso (biprod.opIso (PD05.supportChains K) (PD05.supportChains L)) ≪≫
    F.mapBiprod (Opposite.op (PD05.supportChains K)) (Opposite.op (PD05.supportChains L))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.dualSupportMiddleIso
