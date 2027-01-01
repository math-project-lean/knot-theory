import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-! The actual induced map of a homotopy equivalence is bijective on
fundamental groups, including literal endpoint transport by equality. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceHomotopyFundamentalGroup
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def homotopyEquivPi1 (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e.toFun x) :=
  MulEquiv.ofBijective (FundamentalGroup.map e.toFun x) (by
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
    letI : E.functor.Full := E.fullyFaithfulFunctor.full
    constructor
    · intro a b h
      apply End.ext
      apply E.functor.map_injective
      exact congrArg End.asHom h
    · intro a
      obtain ⟨b, hb⟩ := E.functor.map_surjective
        (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x) a.asHom
      refine ⟨End.of b, ?_⟩
      apply End.ext
      exact hb)

theorem mapOfEq_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (x : X) {y : Y} (h : e.toFun x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq e.toFun h) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl]
  exact (homotopyEquivPi1 e x).bijective

#print axioms homotopyEquivPi1
#print axioms mapOfEq_bijective_of_homotopyEquiv
end KnotHolonomy.ContractRevision20261109.SourceHomotopyFundamentalGroup
