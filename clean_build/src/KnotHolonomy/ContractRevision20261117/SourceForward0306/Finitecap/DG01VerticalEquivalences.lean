import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualNegativeContraction
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier

def subsetEmbedding {F : Type*} [TopologicalSpace F] {B U : Set F} (h : B ⊆ U) : C(B,U) :=
  ⟨fun p => ⟨p.val,h p.property⟩,continuous_subtype_val.subtype_mk _⟩

def verticalEquiv {F : Type*} [TopologicalSpace F] {B U : Set F} (h : B ⊆ U)
    (K : C(ScaleTime × U,U)) (h0 : ∀ u, K (scaleTimeZero,u) = u)
    (h1 : ∀ u, (K (scaleTimeOne,u)).val ∈ B) (hf : ∀ s u, u.val ∈ B → K (s,u) = u) :
    ContinuousMap.HomotopyEquiv B U := by
  let i := subsetEmbedding h
  let r : C(U,B) := ⟨fun u => ⟨(K (scaleTimeOne,u)).val,h1 u⟩,
    (continuous_subtype_val.comp (K.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hl : r.comp i = ContinuousMap.id B := by
    ext p
    exact congrArg (fun u : U => u.val) (hf scaleTimeOne (i p) p.property)
  have hr : (ContinuousMap.id U).Homotopy (i.comp r) := ⟨K,h0,fun _ => rfl⟩
  exact ⟨i,r,hl ▸ ContinuousMap.Homotopic.refl _,ContinuousMap.Homotopic.symm ⟨hr⟩⟩

theorem actualVerticalEquivalences (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let V := enlargedNegative B U
    let N := range (inclusion B false)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    IsOpen U ∧ ∃ hB : B ⊆ U, ∃ hN : N ⊆ V, IsOpen V ∧
    range (inclusion B true) ∩ V = inclusion B true '' U ∧
    interior (range (inclusion B true)) ∪ V = univ ∧
    ∃ e : ContinuousMap.HomotopyEquiv B U, e.toFun = subsetEmbedding hB ∧
    ∃ f : ContinuousMap.HomotopyEquiv N V, f.toFun = subsetEmbedding hN := by
  obtain ⟨ε,hε,γ,H,hH,_,hU,hB,hV,hI,hcov,K,k0,k1,kf,_,L,l0,l1,lf,_⟩ := actualNegativeContraction x d n hn
  let hN : range (inclusion (actualBoundary x d n hn) false) ⊆ enlargedNegative (actualBoundary x d n hn) (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) :=
    fun _ h => Or.inl h
  exact ⟨ε,hε,γ,H,hH,hU,hB,hN,hV,hI,hcov,verticalEquiv hB K k0 k1 kf,rfl,verticalEquiv hN L l0 l1 lf,rfl⟩
#print axioms actualVerticalEquivalences
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
