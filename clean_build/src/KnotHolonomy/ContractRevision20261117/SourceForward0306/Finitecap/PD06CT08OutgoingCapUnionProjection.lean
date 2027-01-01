import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01ActualSigmaOpenCover
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "I" => ct01ActualIncoming x d G
local notation "O" => ct01ActualOutgoing x d G
local notation "B" => (I ∪ O)

/-- The actual cap union in original Σ is the literal topological disjoint
sum of its two original open ranges. Both inclusion formulae are exact. -/
def ct08_actual_cap_union_sum_homeomorph : (I ⊕ O) ≃ₜ ↥B := by
  obtain ⟨_,hI,hO,sep,_⟩ := ct01_actual_sigma_open_cover x d G
  let i : C(I,↥B) := ContinuousMap.inclusion subset_union_left
  let o : C(O,↥B) := ContinuousMap.inclusion subset_union_right
  let f : C(I ⊕ O,↥B) := ⟨Sum.elim i o,i.continuous.sumElim o.continuous⟩
  have fi : Function.Injective f := by
    intro a b e
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : ↥B => t.val) e))
      | inr b => exact False.elim (Set.disjoint_left.mp sep a.property ((congrArg (fun t : ↥B => t.val) e).symm ▸ b.property))
    | inr a =>
      cases b with
      | inl b => exact False.elim (Set.disjoint_left.mp sep b.property ((congrArg (fun t : ↥B => t.val) e) ▸ a.property))
      | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : ↥B => t.val) e))
  have fs : Function.Surjective f := by
    intro b
    rcases b.property with hi|ho
    · exact ⟨Sum.inl ⟨b.val,hi⟩,rfl⟩
    · exact ⟨Sum.inr ⟨b.val,ho⟩,rfl⟩
  have oi : IsOpenMap i := by
    have h : IsOpenEmbedding (Subtype.val ∘ i : I → OriginalSigma x d G) :=
      hI.isOpenEmbedding_subtypeVal
    exact (IsOpenEmbedding.of_comp i (hI.union hO).isOpenEmbedding_subtypeVal h).isOpenMap
  have oo : IsOpenMap o := by
    have h : IsOpenEmbedding (Subtype.val ∘ o : O → OriginalSigma x d G) :=
      hO.isOpenEmbedding_subtypeVal
    exact (IsOpenEmbedding.of_comp o (hI.union hO).isOpenEmbedding_subtypeVal h).isOpenMap
  have isOpF : IsOpenMap f := by
    intro U u
    have H : f '' U = i '' (Sum.inl ⁻¹' U) ∪ o '' (Sum.inr ⁻¹' U) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        cases q with
        | inl q => exact Or.inl ⟨q,hq,rfl⟩
        | inr q => exact Or.inr ⟨q,hq,rfl⟩
      · rintro (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
        · exact ⟨Sum.inl q,hq,rfl⟩
        · exact ⟨Sum.inr q,hq,rfl⟩
    rw [H]
    exact (oi _ (u.preimage continuous_inl)).union (oo _ (u.preimage continuous_inr))
  exact (Equiv.ofBijective f ⟨fi,fs⟩).toHomeomorphOfContinuousOpen f.continuous isOpF

def ct08_actual_cap_union_project_outgoing (q : O) : C(↥B,O) :=
  (⟨Sum.elim (fun _ : I => q) id, continuous_const.sumElim continuous_id⟩ : C((I ⊕ O),O)).comp
    ⟨(ct08_actual_cap_union_sum_homeomorph x d G).symm,
      (ct08_actual_cap_union_sum_homeomorph x d G).symm.continuous⟩

theorem ct08_cap_union_project_outgoing_in (q : O) (p : I) :
    ct08_actual_cap_union_project_outgoing x d G q ⟨p.val,Or.inl p.property⟩ = q := by
  have e := (ct08_actual_cap_union_sum_homeomorph x d G).symm_apply_apply (Sum.inl p)
  change (ct08_actual_cap_union_sum_homeomorph x d G).symm ⟨p.val,Or.inl p.property⟩ = Sum.inl p at e
  change Sum.elim (fun _ : I => q) id
    ((ct08_actual_cap_union_sum_homeomorph x d G).symm ⟨p.val,Or.inl p.property⟩) = _
  rw [e]
  rfl

theorem ct08_cap_union_project_outgoing_out (q p : O) :
    ct08_actual_cap_union_project_outgoing x d G q ⟨p.val,Or.inr p.property⟩ = p := by
  have e := (ct08_actual_cap_union_sum_homeomorph x d G).symm_apply_apply (Sum.inr p)
  change (ct08_actual_cap_union_sum_homeomorph x d G).symm ⟨p.val,Or.inr p.property⟩ = Sum.inr p at e
  change Sum.elim (fun _ : I => q) id
    ((ct08_actual_cap_union_sum_homeomorph x d G).symm ⟨p.val,Or.inr p.property⟩) = _
  rw [e]
  rfl

#print axioms ct08_actual_cap_union_sum_homeomorph
#print axioms ct08_cap_union_project_outgoing_in
#print axioms ct08_cap_union_project_outgoing_out
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
