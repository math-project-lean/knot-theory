import KnotHolonomy.ContractRevision20261109.SourceIntegralCarrierBoundary001

/-! Coefficient change on the original integral-chain interface. This wrapper
only exposes the already proved coefficient map using the exact original
chain-complex definitions, so callers need not unfold categorical instances. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceIntegralChainQInterface001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceRationalChainElement001
universe u
variable {X Y:Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralElementQ (n:ℕ) (a:(integralSingularChains X).X n) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X n :=
  integralChainQ (TopCat.of X) n a

theorem integralElementQ_boundary (n:ℕ) (a:(integralSingularChains X).X (n+1)) :
    integralElementQ (n+1) a ≫ (chainComplexQ X).d (n+1) n=
    integralElementQ n ((integralSingularChains X).d (n+1) n a) :=
  integralChainQ_boundary (TopCat.of X) n a

theorem integralElementQ_naturality (f:C(X,Y)) (n:ℕ) (a:(integralSingularChains X).X n) :
    integralElementQ n a ≫ (chainMap f).f n=
    integralElementQ n ((integralSingularChainMap f).f n a) :=
  integralChainQ_naturality (TopCat.ofHom f) n a

theorem integralElementQ_add (n:ℕ) (a b:(integralSingularChains X).X n) :
    integralElementQ n (a+b)=integralElementQ n a+integralElementQ n b := by
  simp only [integralElementQ,integralChainQ,map_add,rationalElement_add]

theorem integralElementQ_neg (n:ℕ) (a:(integralSingularChains X).X n) :
    integralElementQ n (-a) = -integralElementQ n a := by
  simp only [integralElementQ,integralChainQ,map_neg,rationalElement_neg]

theorem integralElementQ_zero (n:ℕ) : integralElementQ (X:=X) n 0=0 := by
  simp only [integralElementQ,integralChainQ,map_zero,rationalElement_zero]

#print axioms integralElementQ_boundary
#print axioms integralElementQ_naturality
end KnotHolonomy.ContractRevision20261109.SourceIntegralChainQInterface001
