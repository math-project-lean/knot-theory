import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricAssembly001
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
universe v w
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (Model 4) N]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (Model 4) M]
def overlapOneLeg (i : N → M) (G : N → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (W : Set M) (a b : M) : Set ℝ :=
  {l | ∃ η : ℝ → N, (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 η t) ∧
    MapsTo (i ∘ η) (Icc (0:ℝ) 1) W ∧ i (η 0)=a ∧ i (η 1)=b ∧
    (∫ t in (0:ℝ)..1,Real.sqrt (G (η t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) η t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) η t 1)))=l}

inductive overlapChain {X : Type*} (A : X → X → Set ℝ) : X → X → ℝ → Prop where
  | leg {x y l} : l∈A x y → overlapChain A x y l
  | join {x y z s t} : overlapChain A x y s → overlapChain A y z t → overlapChain A x z (s+t)

theorem overlapOneLeg_transport
    (e : PartialDiffeomorph (𝓡 4) (𝓡 4) N M ∞)
    (hs : ∀ q : N, q∈e.source)
    (G : N → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (H : M → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (h : ∀ q u v,H (e q) (mfderiv (𝓡 4) (𝓡 4) e q u) (mfderiv (𝓡 4) (𝓡 4) e q v)=G q u v)
    {W : Set M} (hw : W ⊆ e.target) :
    overlapOneLeg e G W = overlapOneLeg id H W := by
  have sm (q : N) := (e.contMDiffOn_toFun q (hs q)).contMDiffAt (e.open_source.mem_nhds (hs q))
  have push (η : ℝ → N) {t : ℝ} (reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 η t) :
      let α := (e : N → M) ∘ η
      H (α t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) α t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) α t 1)=
      G (η t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) η t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) η t 1) := by
    intro α
    have D := mfderiv_comp t ((sm _).mdifferentiableAt (by simp)) (reg.mdifferentiableAt (by simp))
    have D1 : mfderiv 𝓘(ℝ,ℝ) (𝓡 4) α t 1=mfderiv (𝓡 4) (𝓡 4) e (η t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) η t 1) := congrArg (fun L=>L 1) D
    rw [D1]; exact h _ _ _
  funext a b; ext l; constructor
  · rintro ⟨η,reg,stay,h0,h1,rfl⟩
    refine ⟨(e : N → M) ∘ η,fun t ht => ((sm _).of_le (by simp)).comp t (reg t ht),stay,h0,h1,?_⟩
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg Real.sqrt (push η (reg t ht))
  · rintro ⟨α,reg,stay,h0,h1,rfl⟩
    let η := e.symm ∘ α
    have tar (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : α t∈e.target := hw (stay ht)
    have inv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 η t :=
      (((e.contMDiffOn_invFun _ (tar t ht)).contMDiffAt (e.open_target.mem_nhds (tar t ht))).of_le (by simp)).comp t (reg t ht)
    have post (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ((e : N → M) ∘ η) =ᶠ[𝓝 t] α := by
      filter_upwards [(reg t ht).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (tar t ht))] with s hs
      exact e.right_inv hs
    refine ⟨η,inv,fun t ht=>(post t ht).self_of_nhds.symm ▸ stay ht,((post 0 (by simp)).self_of_nhds).trans h0,((post 1 (by simp)).self_of_nhds).trans h1,?_⟩
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (post t ht).mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡 4)
    let J := fun (q : M) (L : ℝ →L[ℝ] Model 4) => H q (L 1) (L 1)
    exact congrArg Real.sqrt ((push η (inv t ht)).symm.trans (congrArg₂ J (post t ht).self_of_nhds hd))

#print axioms overlapOneLeg_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
