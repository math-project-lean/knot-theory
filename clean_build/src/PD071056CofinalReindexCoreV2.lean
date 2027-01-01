import PD071056LimitKernelWitness
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

variable {I J : Type} [Preorder I] [Preorder J]
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module ℚ (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[ℚ] G j) (φ : J →o I)

def reindexTransition (j k : J) (h : j ≤ k) : G (φ j) →ₗ[ℚ] G (φ k) :=
  f (φ j) (φ k) (φ.monotone h)

instance reindexDirectedSystem [DirectedSystem G (fun {_ _} h => f _ _ h)] :
    DirectedSystem (fun j => G (φ j)) (fun {_ _} h => reindexTransition G f φ _ _ h) where
  map_self := by
    intro j x
    exact DirectedSystem.map_self (f:=fun {_ _} h => f _ _ h) x
  map_map := by
    intro k j i h h' x
    exact DirectedSystem.map_map (f:=fun {_ _} h => f _ _ h) (φ.monotone h) (φ.monotone h') x

variable [DecidableEq I] [DecidableEq J]

def cofinalReindexMap :
    Module.DirectLimit (fun j => G (φ j)) (reindexTransition G f φ) →ₗ[ℚ] Module.DirectLimit G f :=
  Module.DirectLimit.lift ℚ J (fun j => G (φ j)) (reindexTransition G f φ)
    (fun j => Module.DirectLimit.of ℚ I G f (φ j)) (by
      intro j k h x
      exact Module.DirectLimit.of_f (hij:=φ.monotone h))

theorem cofinalReindexMap_of (j : J) (x : G (φ j)) :
    cofinalReindexMap G f φ
      (Module.DirectLimit.of ℚ J (fun j => G (φ j)) (reindexTransition G f φ) j x) =
    Module.DirectLimit.of ℚ I G f (φ j) x :=
by
  unfold cofinalReindexMap
  exact Module.DirectLimit.lift_of (R:=ℚ) (ι:=J) (G:=fun j => G (φ j))
    (f:=reindexTransition G f φ) _ _ x
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
