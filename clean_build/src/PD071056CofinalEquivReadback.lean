import PD071056CofinalReindexEquivV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
variable {I J : Type} [Preorder I] [Preorder J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [IsDirectedOrder I] [IsDirectedOrder J]
    (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module ℚ (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[ℚ] G j)
    [DirectedSystem G (fun {_ _} h => f _ _ h)]
    (φ : J →o I) (cofinal : ∀ i, ∃ j, i ≤ φ j)

theorem cofinalReindexEquiv_apply
    (z : Module.DirectLimit (fun j => G (φ j)) (reindexTransition G f φ)) :
    cofinalReindexEquiv G f φ cofinal z = cofinalReindexMap G f φ z := rfl

theorem cofinalReindexEquiv_of (j : J) (x : G (φ j)) :
    cofinalReindexEquiv G f φ cofinal
      (Module.DirectLimit.of ℚ J (fun j => G (φ j)) (reindexTransition G f φ) j x) =
    Module.DirectLimit.of ℚ I G f (φ j) x :=
  cofinalReindexMap_of G f φ j x
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
