import TE03PureAWBoundaryCommon

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Literal postcomposition in the actual singular simplicial set. -/
def originalSimplexPush {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (a : originalSimplex X n) : originalSimplex Y n :=
  (TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) a

/-- The actual unnormalized rational singular chain map of a
continuous map; the source and target are the original complex. -/
def originalChainPush {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainComplexQ X ⟶ chainComplexQ Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient

/-- The pushforward sends the literal original unit to the literal
unit of the genuine postcomposed simplex. -/
theorem originalChainPush_unit {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (a : originalSimplex X n) :
    (originalChainPush f).f n (originalUnit X a) = originalUnit Y (originalSimplexPush f a) := by
  exact congrArg (fun k : rationalCoefficient ⟶ (chainComplexQ Y).X n =>
    k (ULift.up (1:ℚ)))
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
      (TopCat.toSSet.map f) rationalCoefficient a)

/-- The literal underlying topological subspace with its induced
topology and actual continuous inclusion. -/
def originalSubspaceTop (X : TopCat.{0}) (A : Set X) : TopCat.{0} := TopCat.of A

def originalSubspaceInclusion (X : TopCat.{0}) (A : Set X) :
    originalSubspaceTop X A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Chains supported on this actual subspace, as the exact linear
image of its original unnormalized chain group in that degree. -/
def originalSubspaceChainSupport (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    Submodule ℚ ((chainComplexQ X).X n) :=
  LinearMap.range ((originalChainPush (originalSubspaceInclusion X A)).f n).hom

theorem originalSubspaceUnit_mem (X : TopCat.{0}) (A : Set X) {n : ℕ}
    (a : originalSimplex (originalSubspaceTop X A) n) :
    originalUnit X (originalSimplexPush (originalSubspaceInclusion X A) a) ∈
      originalSubspaceChainSupport X A n :=
  ⟨originalUnit (originalSubspaceTop X A) a, originalChainPush_unit (originalSubspaceInclusion X A) a⟩

/-- The genuine differential preserves the image of the actual
subspace rational singular chains, with the same original carrier. -/
theorem originalSubspaceChainSupport_boundary (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (z : (chainComplexQ X).X (n+1)) (hz : z ∈ originalSubspaceChainSupport X A (n+1)) :
    (chainComplexQ X).d (n+1) n z ∈ originalSubspaceChainSupport X A n := by
  rcases hz with ⟨w, hw⟩
  change (originalChainPush (originalSubspaceInclusion X A)).f (n+1) w = z at hw
  subst z
  refine ⟨(chainComplexQ (originalSubspaceTop X A)).d (n+1) n w, ?_⟩
  exact (congrArg
    (fun k : (chainComplexQ (originalSubspaceTop X A)).X (n+1) ⟶ (chainComplexQ X).X n => k w)
    ((originalChainPush (originalSubspaceInclusion X A)).comm (n+1) n)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
