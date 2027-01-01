import P040DG05RankTwoCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
open PD04 DG01 DG01.RationalCap

/-- Equality on the actual unit generators determines a rational singular-chain map. -/
theorem qChain_hom_ext {X : Type} [TopologicalSpace X] (k : ℕ) {M : ModuleCat ℚ}
    (f g : (awQChains (TopCat.of X)).X k ⟶ M)
    (h : ∀ σ, f.hom (unitQ k σ) = g.hom (unitQ k σ)) : f = g := by
  apply (TopCat.toSSet.obj (TopCat.of X)).chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = v.down • (ULift.up (1:ℚ) : coeff) := by ext; simp
  change f.hom (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=coeff) σ).hom v) =
    g.hom (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=coeff) σ).hom v)
  rw [hv]
  simp only [map_smul]
  exact congrArg (fun w => v.down • w) (h σ)


#print axioms qChain_hom_ext
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
