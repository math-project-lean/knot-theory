import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01NegativePasting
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

theorem actualNegativeContraction (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ∃ H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ U, (∀ z, (H z).val = γ z.val) ∧
    (∀ p : B, γ (p.val,0) = p.val) ∧ IsOpen U ∧ B ⊆ U ∧ IsOpen (enlargedNegative B U) ∧
    range (inclusion B true) ∩ enlargedNegative B U = inclusion B true '' U ∧
    interior (range (inclusion B true)) ∪ enlargedNegative B U = univ ∧
    ∃ K : C(ScaleTime × U, U), (∀ u, K (scaleTimeZero,u) = u) ∧
      (∀ u, (K (scaleTimeOne,u)).val ∈ B) ∧
      (∀ s u, u.val ∈ B → K (s,u) = u) ∧
      (∀ s z, K (s,H z) = H (scaleHalfCollar B ε (s,z))) ∧
      let V := enlargedNegative B U
      ∃ L : C(ScaleTime × V,V), (∀ y, L (scaleTimeZero,y) = y) ∧
      (∀ y, (L (scaleTimeOne,y)).val ∈ range (inclusion B false)) ∧
      (∀ s y, y.val ∈ range (inclusion B false) → L (s,y) = y) ∧
      ∀ (s : ScaleTime) (u : U), (L (s,⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩)).val =
        inclusion B true (K (s,u)).val := by
  obtain ⟨ε,hε,γ,H,hH,hzero,hU,hB,hV,hI,hcov,K,k0,k1,kf,kr⟩ := actualCollarContraction x d n hn
  exact ⟨ε,hε,γ,H,hH,hzero,hU,hB,hV,hI,hcov,K,k0,k1,kf,kr,
    pasteNegative _ _ (actualBoundary_closed x d n hn) hB K k0 k1 kf⟩
#print axioms actualNegativeContraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
