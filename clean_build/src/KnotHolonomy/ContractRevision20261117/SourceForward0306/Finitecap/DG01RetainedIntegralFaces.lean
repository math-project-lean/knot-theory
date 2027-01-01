import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CurrentIntegralBasisReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem awFront_original (σ : integralSingularSimplex 4 X) :
    (awFaces (TopCat.of X) 2 2 σ).1 = faceTwoOfFour false σ := by rfl

theorem awBack_original (σ : integralSingularSimplex 4 X) :
    (awFaces (TopCat.of X) 2 2 σ).2 = faceTwoOfFour true σ := by
  let b : ⦋2⦌ ⟶ ⦋4⦌ := SimplexCategory.mkHom
    ⟨fun i => ⟨i.val+2,by omega⟩,fun _ _ h => Nat.add_le_add_right h 2⟩
  have matchb : awBack 2 2 = b := by
    ext i
    change 2 + i.val = i.val + 2
    omega
  change (TopCat.toSSet.obj (TopCat.of X)).map (awBack 2 2).op σ = _
  rw [matchb]
  rfl
#print axioms awFront_original
#print axioms awBack_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
