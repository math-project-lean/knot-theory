import TE03PureAWTotalBoundarySquared
import TE03PureAWTotalCompare

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Bundle precisely the original rational tensor totalization, with its
actual signed tensor differential, in every nonnegative degree. -/
def awTotalComplex (X Y : TopCat.{0}) : ChainComplex (ModuleCat ℚ) ℕ :=
  ChainComplex.of (awTotal X Y) (awTotalBoundary X Y) (awTotalBoundary_sq X Y)

theorem awTotalComplex_X (X Y : TopCat.{0}) (n : ℕ) :
    (awTotalComplex X Y).X n = awTotal X Y n := rfl

/-- The bundled differential in adjacent degrees is the literal
signed tensor differential; there is no change of graded carrier. -/
theorem awTotalComplex_d (X Y : TopCat.{0}) (n : ℕ) :
    (awTotalComplex X Y).d (n+1) n = awTotalBoundary X Y n :=
  ChainComplex.of_d (awTotal X Y) (awTotalBoundary X Y) n

/-- The original unnormalized Alexander–Whitney map is a chain map from
the genuine singular chains of the literal topological product. -/
def actualAWChainMap (X Y : TopCat.{0}) :
    chainComplexQ (actualProduct X Y) ⟶ awTotalComplex X Y :=
  ChainComplex.ofHom (awTotalMap X Y) (by
    intro n
    rw [awTotalComplex_d]
    exact (awTotalMap_commutes X Y n).symm)

theorem actualAWChainMap_f (X Y : TopCat.{0}) (n : ℕ) :
    (actualAWChainMap X Y).f n = awTotalMap X Y n := rfl

/-- Read the bundled map back on a genuine original singular unit.
Its chosen bidegree is the original front/back tensor with no residual
transport, quotient, or replacement generator. -/
theorem actualAWChainMap_original_unit_component (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q)) :
    awTotalComponent X Y (p+q) ⟨(p,q),rfl⟩
        ((actualAWChainMap X Y).f (p+q) (originalUnit (actualProduct X Y) s)) =
      productFaceTensor X Y s (awFront p q) (awBack p q) := by
  let z := originalUnit (actualProduct X Y) s
  have read_f :
      awTotalComponent X Y (p + q) ⟨(p, q), rfl⟩ ((actualAWChainMap X Y).f (p + q) z) =
        awTotalComponent X Y (p + q) ⟨(p, q), rfl⟩ (awTotalMap X Y (p + q) z) :=
    congrArg (fun f : (chainComplexQ (actualProduct X Y)).X (p + q) ⟶ awTotal X Y (p + q) =>
      awTotalComponent X Y (p + q) ⟨(p, q), rfl⟩ (f z)) (actualAWChainMap_f X Y (p + q))
  exact read_f.trans ((awTotalMap_component_canonical X Y p q z).trans
    (actualAWBidegree_original_unit X Y p q s))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
