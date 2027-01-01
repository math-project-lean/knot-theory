import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ShellClassOnTrueCapCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06BoundaryCutLocallyBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
variable {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (C : Set (GC01.Double B))
local notation "A" => cutDenom B ((inclusion B true) ⁻¹' C)
variable (bot : ∀ y,y 3 = -1 → G y ∈ B) (avoid : shellSet (capShellMaps B G) ⊆ Cᶜ)
def halfFace (b : Bool) (π : permN 4) : integralSingularSimplex 3 (A) :=
  (integralSingularSimplexEquiv 3 _).symm
    ⟨fun t => ⟨G ((integralSingularSimplexEquiv 3 _ (fourFace π (if b then 4 else 0))) t),by
      by_cases hh : b = false ∨ π 3 ≠ 3
      · exact Or.inr (avoid ⟨true,b,π,hh,t,rfl⟩)
      · push_neg at hh
        obtain ⟨bb,pp⟩ := hh
        cases b
        · exact (bb rfl).elim
        · apply Or.inl;apply bot; simpa [pp] using four_endpoint_coordinate π true t⟩,by fun_prop⟩
theorem inc_halfFace (b : Bool) (π : permN 4) :
    integralSingularSimplexMap 3 (singularSubspaceInclusion (A)) (halfFace B G C bot avoid b π) =
    integralSingularSimplexMap 3 G (fourFace π (if b then 4 else 0)) := by
  apply (integralSingularSimplexEquiv 3 _).injective;ext t;rfl
def halfFaceSum (b : Bool) : Chain 3 (A) := ∑ π : permN 4, (Equiv.Perm.sign π : ℤ) • integralSimplexChain 3 (halfFace B G C bot avoid b π)
def halfBoundary := halfFaceSum B G C bot avoid false + halfFaceSum B G C bot avoid true
theorem inc_halfFaceSum (b : Bool) : ((integralSingularChainMap (singularSubspaceInclusion (A))).f 3).hom (halfFaceSum B G C bot avoid b) =
    ((integralSingularChainMap G).f 3).hom (fourFaceSum (if b then 4 else 0)) := by
  unfold halfFaceSum fourFaceSum;simp only [map_sum,map_zsmul];apply Finset.sum_congr rfl;intro π _
  apply congrArg (fun a => (Equiv.Perm.sign π : ℤ) • a)
  exact (integralSimplexChain_map _ _ _).trans (congrArg (integralSimplexChain 3) (inc_halfFace B G C bot avoid b π) |>.trans (integralSimplexChain_map _ _ _).symm)
theorem halfBoundary_chainFormula : ((integralSingularChainMap (singularSubspaceInclusion (A))).f 3).hom (halfBoundary B G C bot avoid) =
    ((integralSingularChains X).d 4 3).hom (((integralSingularChainMap G).f 4).hom fourActual) := by
  have h := ConcreteCategory.congr_hom ((integralSingularChainMap G).comm 4 3) fourActual
  change _ = ((integralSingularChainMap G).f 3).hom (((integralSingularChains (V 4)).d 4 3).hom fourActual) at h
  rw [fourCube_chain_boundary,map_add] at h
  rw [halfBoundary,map_add,inc_halfFaceSum,inc_halfFaceSum];exact h.symm
#print axioms halfBoundary_chainFormula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
