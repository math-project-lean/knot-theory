import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04SignedCubeAffineFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev Shuffle22Index := Fin 6 × Bool × Bool
def interleave22 (s : Fin 6) : Equiv.Perm (Fin 4) :=
  let a := Equiv.swap (0:Fin 4) 1
  let b := Equiv.swap (1:Fin 4) 2
  let c := Equiv.swap (2:Fin 4) 3
  ![1,b,b*c,b*a,b*a*c,b*a*c*b] s
def blockAxes22 (a b : Bool) : Equiv.Perm (Fin 4) :=
  (if a then Equiv.swap (0:Fin 4) 1 else 1) * (if b then Equiv.swap (2:Fin 4) 3 else 1)
def orderedBlock22 (u : Shuffle22Index) := blockAxes22 u.2.1 u.2.2 * interleave22 u.1
def stepWord22 (u : Shuffle22Index) := fun i : Fin 4 => orderedBlock22 u i
private theorem blockWordsDistinct : ∀ u v : Shuffle22Index, stepWord22 u = stepWord22 v → u = v := by decide
theorem orderedBlock22_bijective : Bijective orderedBlock22 := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨fun u v h => blockWordsDistinct u v (congrArg DFunLike.coe h),by simp [Shuffle22Index,Fintype.card_perm,Nat.factorial]⟩
def shuffle22Equiv := Equiv.ofBijective orderedBlock22 orderedBlock22_bijective
def blockSign (b : Bool) : ℤ := if b then -1 else 1
def shuffleSign22 (s : Fin 6) : ℤ := ![1,-1,1,1,-1,1] s
theorem shuffle22_sign (u : Shuffle22Index) : (Equiv.Perm.sign (orderedBlock22 u) : ℤ) =
    blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1 := by
  rcases u with ⟨s,a,b⟩
  fin_cases s <;> cases a <;> cases b <;> norm_num [orderedBlock22,blockAxes22,interleave22,blockSign,shuffleSign22,Equiv.Perm.sign_swap]
theorem original_four_cube_shuffle_expansion {X : Type} [TopologicalSpace X] (g : Equiv.Perm (Fin 4) → C(StdSimplex ℝ (Fin 5),X)) :
    cubeChain 4 g = ∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) •
      integralSimplexChain 4 ((integralSingularSimplexEquiv 4 X).symm (g (orderedBlock22 u))) := by
  unfold cubeChain
  rw [← Equiv.sum_comp shuffle22Equiv]
  apply Finset.sum_congr rfl; intro u _
  change (Equiv.Perm.sign (orderedBlock22 u) : ℤ) • _ = _
  rw [shuffle22_sign]; rfl
#print axioms original_four_cube_shuffle_expansion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
