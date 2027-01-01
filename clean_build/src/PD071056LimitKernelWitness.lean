import PD071056BoundaryWitnesses
import PD071056AmbientGlobalReadbackV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

section
variable {I : Type} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
    {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module ℚ (A i)] [∀ i, Module ℚ (B i)] [∀ i, Module ℚ (C i)]
    (a : ∀ i j, i ≤ j → A i →ₗ[ℚ] A j)
    (b : ∀ i j, i ≤ j → B i →ₗ[ℚ] B j)
    (c : ∀ i j, i ≤ j → C i →ₗ[ℚ] C j)
    (α : ∀ i, A i →ₗ[ℚ] B i) (β : ∀ i, B i →ₗ[ℚ] C i)
    (hα : ∀ i j (h : i ≤ j), (α j).comp (a i j h) = (b i j h).comp (α i))
    (hβ : ∀ i j (h : i ≤ j), (β j).comp (b i j h) = (c i j h).comp (β i))

/-- A kernel element is lifted only after one actual finite enlargement; no fixed stage is postulated. -/
theorem directed_limit_kernel_witness
    [DirectedSystem C (fun {_ _} h => c _ _ h)]
    (finiteLift : ∀ i y, β i y = 0 → ∃ x, α i x = y)
    (z : Module.DirectLimit B b)
    (hz : Module.DirectLimit.map β hβ z = 0) :
    ∃ w : Module.DirectLimit A a, Module.DirectLimit.map α hα w = z := by
  obtain ⟨i,y,rfl⟩ := Module.DirectLimit.exists_of z
  have hzero : Module.DirectLimit.of ℚ I C c i (β i y) = 0 := by
    rw [← Module.DirectLimit.map_apply_of β hβ]
    exact hz
  obtain ⟨j,hij,he⟩ := Module.DirectLimit.of.zero_exact hzero
  have hn := LinearMap.congr_fun (hβ i j hij) y
  change β j (b i j hij y) = c i j hij (β i y) at hn
  obtain ⟨x,hx⟩ := finiteLift j (b i j hij y) (hn.trans he)
  refine ⟨Module.DirectLimit.of ℚ I A a j x,?_⟩
  rw [Module.DirectLimit.map_apply_of,hx,Module.DirectLimit.of_f]

theorem directed_limit_composition_zero
    (zero : ∀ i, (β i).comp (α i) = 0) :
    (Module.DirectLimit.map β hβ).comp (Module.DirectLimit.map α hα) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨i,x,rfl⟩ := Module.DirectLimit.exists_of z
  change Module.DirectLimit.map β hβ (Module.DirectLimit.map α hα
    (Module.DirectLimit.of ℚ I A a i x)) = 0
  rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of]
  have e := LinearMap.congr_fun (zero i) x
  change β i (α i x) = 0 at e
  rw [e,map_zero]
end

section
variable {I : Type} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
    {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module ℚ (A i)] [∀ i, Module ℚ (B i)]
    (a : ∀ i j, i ≤ j → A i →ₗ[ℚ] A j)
    (b : ∀ i j, i ≤ j → B i →ₗ[ℚ] B j)
    (α : ∀ i, A i →ₗ[ℚ] B i)
    (hα : ∀ i j (h : i ≤ j), (α j).comp (a i j h) = (b i j h).comp (α i))

theorem directed_limit_mono_kernel
    [DirectedSystem B (fun {_ _} h => b _ _ h)]
    (mono : ∀ i, Function.Injective (α i))
    (z : Module.DirectLimit A a) (hz : Module.DirectLimit.map α hα z = 0) : z = 0 := by
  obtain ⟨i,x,rfl⟩ := Module.DirectLimit.exists_of z
  have he : Module.DirectLimit.of ℚ I B b i (α i x) = 0 := by
    rw [← Module.DirectLimit.map_apply_of α hα]
    exact hz
  obtain ⟨j,hij,he⟩ := Module.DirectLimit.of.zero_exact he
  have hn := LinearMap.congr_fun (hα i j hij) x
  change α j (a i j hij x) = b i j hij (α i x) at hn
  have hx : a i j hij x = 0 := mono j ((hn.trans he).trans (map_zero (α j)).symm)
  rw [← Module.DirectLimit.of_f (hij:=hij),hx,map_zero]
end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
