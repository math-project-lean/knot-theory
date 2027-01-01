import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeSupportedCycle001
import KnotHolonomy.ContractRevision20261109.SourceRationalChainElement001

/-! Restrict the SAME original chain to its proved geometric carrier.
Boundary and inclusion identities are consequences of injectivity of the
actual singular-chain inclusion. No new cycle or generator is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Module
namespace KnotHolonomy.ContractRevision20261109.SourceIntegralCarrierBoundary001
open DifferentialGeometry.Topology
universe u
variable {X:Type u} [TopologicalSpace X]

def carrierChain (n:ℕ) (A:Set X) (c:(integralSingularChains X).X n)
    (hc:c∈integralSingularChainsIn n A) : (integralSingularChains A).X n :=
  integralSingularChainRestriction n A ⟨c,hc⟩

theorem carrierChain_inclusion (n:ℕ) (A:Set X) (c:(integralSingularChains X).X n)
    (hc:c∈integralSingularChainsIn n A) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n
      (carrierChain n A c hc)=c :=
  integralSingularChainRestriction_inclusion n A ⟨c,hc⟩

theorem carrierChain_boundary (n:ℕ) (A:Set X)
    (c:(integralSingularChains X).X (n+1)) (b:(integralSingularChains X).X n)
    (hc:c∈integralSingularChainsIn (n+1) A) (hb:b∈integralSingularChainsIn n A)
    (h:(integralSingularChains X).d (n+1) n c=b) :
    (integralSingularChains A).d (n+1) n (carrierChain (n+1) A c hc)=
      carrierChain n A b hb := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainMap_boundary,carrierChain_inclusion,carrierChain_inclusion,h]

theorem carrierChain_neg (n:ℕ) (A:Set X) (c:(integralSingularChains X).X n)
    (hc:c∈integralSingularChainsIn n A) :
    carrierChain n A (-c) ((integralSingularChainsIn n A).neg_mem hc)=
      -carrierChain n A c hc := by
  apply integralSingularChainInclusion_injective n A
  rw [carrierChain_inclusion,map_neg,carrierChain_inclusion]

theorem carrierChain_zero (n:ℕ) (A:Set X) :
    carrierChain n A 0 ((integralSingularChainsIn n A).zero_mem)=0 := by
  apply integralSingularChainInclusion_injective n A
  rw [carrierChain_inclusion,map_zero]

theorem carrierChain_subset (n:ℕ) {A B:Set X} (hAB:A⊆B)
    (c:(integralSingularChains X).X n)
    (hA:c∈integralSingularChainsIn n A) (hB:c∈integralSingularChainsIn n B) :
    (integralSingularChainMap (ContinuousMap.inclusion hAB)).f n
      (carrierChain n A c hA)=carrierChain n B c hB := by
  apply integralSingularChainInclusion_injective n B
  have hmap : integralSingularChainMap (ContinuousMap.inclusion hAB) ≫
      integralSingularChainMap (singularSubspaceInclusion B)=
        integralSingularChainMap (singularSubspaceInclusion A) := by
    rw [←integralSingularChainMap_comp]
    rfl
  have he:=congrArg (fun f=>f.f n (carrierChain n A c hA)) hmap
  exact he.trans (carrierChain_inclusion n A c hA) |>.trans
    (carrierChain_inclusion n B c hB).symm

theorem carrierChain_subspace_support (n:ℕ) (A B:Set X)
    (c:(integralSingularChains X).X n)
    (hA:c∈integralSingularChainsIn n A) (hB:c∈integralSingularChainsIn n B) :
    carrierChain n B c hB∈integralSingularChainsIn n (subspaceIntersection A B) := by
  rw [integralSingularChainsIn_subspace_iff,carrierChain_inclusion]
  exact hA

#print axioms carrierChain_boundary
#print axioms carrierChain_subset
end KnotHolonomy.ContractRevision20261109.SourceIntegralCarrierBoundary001
