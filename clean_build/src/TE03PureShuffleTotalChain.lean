import TE03PureShuffleTotalCommute
import TE03PureAWTotalChain

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem actualShuffleChainMap_commutes_component (X Y : TopCat.{0}) (n : ℕ) :
    shuffleTotalMap X Y (n+1) ≫ (chainComplexQ (actualProduct X Y)).d (n+1) n =
      (awTotalComplex X Y).d (n+1) n ≫ shuffleTotalMap X Y n := by
  rw [awTotalComplex_d]
  exact shuffleTotalMap_commutes X Y n

/-- The original signed shuffle as an actual chain map from the same
signed tensor total complex to the original literal product complex. -/
def actualShuffleChainMap (X Y : TopCat.{0}) :
    awTotalComplex X Y ⟶ chainComplexQ (actualProduct X Y) :=
  ChainComplex.ofHom (shuffleTotalMap X Y) (actualShuffleChainMap_commutes_component X Y)

theorem actualShuffleChainMap_f (X Y : TopCat.{0}) (n : ℕ) :
    (actualShuffleChainMap X Y).f n = shuffleTotalMap X Y n := rfl

/-- A real unit tensor in the actual summand maps to the exact
original signed shuffle sum, with neither normalization nor a cast. -/
theorem actualShuffleChainMap_original_units (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (actualShuffleChainMap X Y).f (p+q)
        (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩
          (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      shuffleAtUnits X Y a b := by
  let z : awTotal X Y (p+q) := awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩
    (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
  refine (congrArg (fun f : awTotal X Y (p+q) ⟶
    (chainComplexQ (actualProduct X Y)).X (p+q) => f z)
      (actualShuffleChainMap_f X Y (p+q))).trans ?_
  exact shuffleTotalMap_original_units X Y p q a b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
