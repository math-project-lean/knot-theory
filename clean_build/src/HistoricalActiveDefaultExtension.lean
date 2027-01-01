import HistoricalOpenIntervalC1
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Filter Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

theorem active749_default_extension {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenEmbedding f) (A : Set X) (hA : IsOpen A)
    (α : ℝ → Y) (ca : ∀ t∈Icc (0:ℝ) 1,ContinuousAt α t)
    (ins : MapsTo α (Icc (0:ℝ) 1) (f '' A)) :
    ∃ η : ℝ → X, (∀ t,η t∈A) ∧
      (∀ t∈Icc (0:ℝ) 1,ContinuousAt η t) ∧
      (∀ t∈Icc (0:ℝ) 1,(fun s=>f (η s)) =ᶠ[𝓝 t] α) := by
  classical
  obtain ⟨q0,hq0,eq0⟩ := ins (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)
  let q : A := ⟨q0,hq0⟩
  letI : Nonempty A := ⟨q⟩
  let F : A → Y := fun z=>f z.val
  have hF : IsOpenEmbedding F := hf.comp hA.isOpenEmbedding_subtypeVal
  let H := hF.toOpenPartialHomeomorph F
  have inside (t) (ht : t∈Icc (0:ℝ) 1) : α t∈range F := by
    obtain ⟨z,hz,eq⟩ := ins ht
    exact ⟨⟨z,hz⟩,eq⟩
  let γ : ℝ → A := fun t=>if α t∈range F then H.symm (α t) else q
  have ev (t) (ht : t∈Icc (0:ℝ) 1) : ∀ᶠ s in 𝓝 t,α s∈range F :=
    (ca t ht).eventually (hF.isOpen_range.mem_nhds (inside t ht))
  have cg (t) (ht : t∈Icc (0:ℝ) 1) : ContinuousAt γ t := by
    have ct : α t∈H.target := by
      change α t∈F '' univ
      simpa only [image_univ] using inside t ht
    apply ((H.continuousAt_symm ct).comp (ca t ht)).congr_of_eventuallyEq
    filter_upwards [ev t ht] with s hs
    simp only [γ,ite_eq_left hs,Function.comp_apply]
  refine ⟨fun t=>(γ t).val,(fun t=>(γ t).property),?_,?_⟩
  · intro t ht
    exact continuous_subtype_val.continuousAt.comp (cg t ht)
  · intro t ht
    filter_upwards [ev t ht] with s hs
    change F (γ s)=α s
    simp only [γ,ite_eq_left hs]
    exact H.right_inv (by
      change α s∈F '' univ
      simpa only [image_univ] using hs)
#print axioms active749_default_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
