import Original946IntegerRationalChain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralIntegerCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceIntegerRationalChain001
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def originalQChain (k : ℕ) : Chain k X →+ (chainComplexQ X).X k :=
  (integerRationalDegree (singularSet X) k).hom.toAddMonoidHom

theorem originalQChain_natural (f : C(X,Y)) (k : ℕ) (c : Chain k X) :
    (chainMap f).f k (originalQChain k c)=
      originalQChain k ((integralSingularChainMap f).f k c) := by
  have h := congrArg (fun F => F.f k c)
    (integerRationalChainMap_naturality (TopCat.toSSet.map (TopCat.ofHom f)))
  exact h.symm

theorem originalQChain_boundary (k : ℕ) (c : Chain (k+1) X) :
    (chainComplexQ X).d (k+1) k (originalQChain (k+1) c)=
      originalQChain k ((integralSingularChains X).d (k+1) k c) := by
  have h := congrArg (fun F => F c) (integerRationalDegree_boundary (singularSet X) k)
  exact h


#print axioms originalQChain
#print axioms originalQChain_boundary
end KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
