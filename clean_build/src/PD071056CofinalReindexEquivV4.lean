import PD071056CofinalReindexCoreV2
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
include cofinal

omit [Nonempty J] [IsDirectedOrder J] [DirectedSystem G (fun {_ _} h => f _ _ h)] in
theorem cofinalReindexMap_surjective : Function.Surjective (cofinalReindexMap G f φ) := by
  intro z
  obtain ⟨i,x,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨j,hij⟩ := cofinal i
  refine ⟨Module.DirectLimit.of ℚ J (fun j => G (φ j)) (reindexTransition G f φ) j
    (f i (φ j) hij x),?_⟩
  rw [cofinalReindexMap_of,Module.DirectLimit.of_f]

omit [Nonempty I] in
theorem cofinalReindexMap_kernel
    (z : Module.DirectLimit (fun j => G (φ j)) (reindexTransition G f φ))
    (hz : cofinalReindexMap G f φ z = 0) : z = 0 := by
  obtain ⟨j,x,rfl⟩ := Module.DirectLimit.exists_of z
  rw [cofinalReindexMap_of] at hz
  obtain ⟨i,hji,he⟩ := Module.DirectLimit.of.zero_exact hz
  obtain ⟨k,hik⟩ := cofinal i
  obtain ⟨l,hjl,hkl⟩ := exists_ge_ge j k
  have hx : reindexTransition G f φ j l hjl x = 0 := by
    have e := DirectedSystem.map_map (f:=fun {_ _} h => f _ _ h) hji
      (hik.trans (φ.monotone hkl)) x
    rw [he,map_zero] at e
    exact e.symm
  rw [← Module.DirectLimit.of_f (hij:=hjl),hx,map_zero]

omit [Nonempty I] in
theorem cofinalReindexMap_injective : Function.Injective (cofinalReindexMap G f φ) := by
  intro x y h
  apply sub_eq_zero.mp
  apply cofinalReindexMap_kernel G f φ cofinal
  rw [map_sub,h,sub_self]

/-- The canonical cofinal map is inverted only after finite representative/zero witnesses establish bijectivity. -/
def cofinalReindexEquiv :
    Module.DirectLimit (fun j => G (φ j)) (reindexTransition G f φ) ≃ₗ[ℚ] Module.DirectLimit G f :=
  LinearEquiv.ofBijective (cofinalReindexMap G f φ)
    ⟨cofinalReindexMap_injective G f φ cofinal,cofinalReindexMap_surjective G f φ cofinal⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
