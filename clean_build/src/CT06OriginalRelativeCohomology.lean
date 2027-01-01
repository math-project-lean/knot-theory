import CT06OriginalH2Class
import CT06OriginalRelativeCochains
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology Opposite

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCohomology

open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT06OriginalRelativeCochains

variable (X : Type) [TopologicalSpace X] (A : Set X)

/-- The same linear dual functor as the native CT06 cochain complex. -/
abbrev sourceCochains : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((HomologicalComplex.opFunctor (ModuleCat ℤ) (ComplexShape.down ℕ)) ⋙
    ((linearYoneda ℤ (ModuleCat.{0} ℤ)).obj coeff).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (op (relativeChains X A))

abbrev sourceSC := (sourceCochains X A).sc 2
abbrev SourceCoRep := LinearMap.ker (sourceSC X A).g.hom
abbrev SourceHco := (sourceSC X A).homology

theorem sourceCoRep_closed (a : SourceCoRep X A) :
    (relativeChains X A).d 3 2 ≫ a.val = 0 := by
  have ha := LinearMap.mem_ker.mp a.property
  change ((sourceCochains X A).d 2 ((ComplexShape.up ℕ).next 2)).hom a.val = 0 at ha
  rw [(ComplexShape.up ℕ).next_eq'
    (show (ComplexShape.up ℕ).Rel 2 3 from rfl)] at ha
  exact ha

theorem sourceCoRep_original_cocycle (a : SourceCoRep X A) :
    RelativeCocycleTwo A (integerCochain X A 2 a.val) :=
  integerCochain_cocycle_of_closed X A a.val (sourceCoRep_closed X A a)

/-- Descend an original relative cocycle to the identical native dual complex. -/
def sourceCoRep (φ : Cochain 2 X) (hφ : RelativeCocycleTwo A φ) : SourceCoRep X A :=
  ⟨descendCochain X A 2 φ hφ.1, by
    apply LinearMap.mem_ker.mpr
    change ((sourceCochains X A).d 2 ((ComplexShape.up ℕ).next 2)).hom _ = 0
    rw [(ComplexShape.up ℕ).next_eq'
      (show (ComplexShape.up ℕ).Rel 2 3 from rfl)]
    exact descendCochain_closed X A φ hφ⟩

theorem sourceCoRep_readback (φ : Cochain 2 X) (hφ : RelativeCocycleTwo A φ) :
    integerCochain X A 2 (sourceCoRep X A φ hφ).val = φ :=
  integerCochain_descend X A 2 φ hφ.1

/-- The original relative degree-one primitive is precisely vanishing of the
same categorical relative cohomology class. -/
theorem sourceCoClass_zero_iff_primitive (a : SourceCoRep X A) :
    moduleHomologyClass (sourceSC X A) a = 0 ↔
      ∃ ψ : Cochain 1 X, RelativeCochain 1 A ψ ∧
        ∀ c : Chain 2 X,
          integerCochain X A 2 a.val c = ψ ((integralSingularChains X).d 2 1 c) := by
  rw [moduleHomologyClass_eq_zero_iff]
  change (∃ b : (sourceCochains X A).X ((ComplexShape.up ℕ).prev 2),
    ((sourceCochains X A).d ((ComplexShape.up ℕ).prev 2) 2).hom b = a.val) ↔ _
  rw [(ComplexShape.up ℕ).prev_eq'
    (show (ComplexShape.up ℕ).Rel 1 2 from rfl)]
  exact integerCochain_coboundary_iff X A a.val

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCohomology
