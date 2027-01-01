import PD071056DualSupportRow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def supportIntersectionComparison {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    supportCohomology (TopCat.of Y) coeff (K ∩ L) q ⟶ (dualSupportRow K L).X₁.homology q :=
  HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (PD05.ambientSmallToFull K L).op) q

theorem supportIntersectionComparison_isIso {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (q : ℕ) :
    IsIso (supportIntersectionComparison K L q) := by
  let : QuasiIso (PD05.ambientSmallToFull K L) := by
    constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    rw [← PD05.actualAmbientSupportHomologyIso_hom K L hK hL n]
    infer_instance
  let := RationalCap.rational_linearYoneda_quasiIso (PD05.ambientSmallToFull K L)
  unfold supportIntersectionComparison
  infer_instance

def supportIntersectionComparisonIso {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (q : ℕ) :
    supportCohomology (TopCat.of Y) coeff (K ∩ L) q ≅ (dualSupportRow K L).X₁.homology q := by
  let := supportIntersectionComparison_isIso K L hK hL q
  exact asIso (supportIntersectionComparison K L q)

/-- Actual cohomological connecting map with the original signed row convention. -/
def supportCohomologyBoundary {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (q : ℕ) :
    supportCohomology (TopCat.of Y) coeff (K ∪ L) q ⟶
      supportCohomology (TopCat.of Y) coeff (K ∩ L) (q+1) :=
  (dualSupportRow_shortExact K L).δ q (q+1) rfl ≫
    (supportIntersectionComparisonIso K L hK hL (q+1)).inv

theorem dualSupportCohomology_middle_exact {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (q : ℕ) :
    ((dualSupportRow K L).map
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) q)).Exact :=
  (dualSupportRow_shortExact K L).homology_exact₂ q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.supportCohomologyBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.dualSupportCohomology_middle_exact
