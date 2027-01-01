import GP031053CapCoresV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalBall
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualCapSphereCollar
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- A sufficiently thin outer **physical** collar contains every point
of the unit ball within that exact boundary-defining width. Consequently
the already-existing GP02 compact core genuinely equals a closed ball
inside the same native cap chart. -/
theorem actualOutgoingCappedCore_is_closedBall :
    ∃ δ : ℝ, 0 < δ ∧ δ < capAttachmentWidth x d / 2 ∧ δ < 1 ∧
      outgoingCappedCore x d δ = closedBall (0:E4) (Real.sqrt (1-δ)) := by
  let T := (capSphereCollar x d).target
  let B : Set E4 := closedBall 0 1
  let bad := B \ T
  have K : IsCompact bad := IsCompact.diff (isCompact_closedBall (x := (0:E4)) (r := 1)) (capSphereCollar x d).open_target
  have positive (y : E4) (h : y ∈ bad) : 0 < ballDefiner y := by
    have le : ‖y‖ ≤ 1 := by simpa only [B,mem_closedBall,dist_zero_right] using (show y ∈ B from h.1)
    have ne : ‖y‖ ≠ 1 := by
      intro e
      have hs : y ∈ sphere (0:E4) 1 := by simpa only [mem_sphere,dist_zero_right] using e
      exact h.2 (capSphereCollar_sphere_subset_target x d hs)
    rw [ballDefiner,real_inner_self_eq_norm_sq]
    nlinarith [lt_of_le_of_ne le ne,norm_nonneg y]
  have bound : ∃ e : ℝ, 0 < e ∧ ∀ y ∈ bad, e ≤ ballDefiner y := by
    by_cases h : bad.Nonempty
    · obtain ⟨z,hz,least⟩ := K.exists_isMinOn h ballDefiner_contDiff.continuous.continuousOn
      exact ⟨_,positive z hz,fun y hy => least hy⟩
    · exact ⟨1,by norm_num,fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨e,ep,eb⟩ := bound
  let δ := min (min (capAttachmentWidth x d / 4) (1/2)) e
  have dp : 0 < δ := by unfold δ; exact lt_min (lt_min (by linarith [capAttachmentWidth_pos x d]) (by norm_num)) ep
  have dw : δ < capAttachmentWidth x d / 2 :=
    (le_trans (min_le_left _ _) (min_le_left _ _)).trans_lt (by linarith [capAttachmentWidth_pos x d])
  have d1 : δ < 1 := (le_trans (min_le_left _ _) (min_le_right _ _)).trans_lt (by norm_num)
  have de : δ ≤ e := min_le_right _ _
  refine ⟨δ,dp,dw,d1,?_⟩
  ext y
  have q : (Real.sqrt (1-δ))^2 = 1-δ := Real.sq_sqrt (by linarith)
  have rs : 0 ≤ Real.sqrt (1-δ) := Real.sqrt_nonneg _
  change (y ∈ B ∧ ¬ (y ∈ T ∧ ballDefiner y < δ)) ↔ y ∈ closedBall (0:E4) _
  have hm : y ∈ closedBall (0:E4) (Real.sqrt (1-δ)) ↔ ‖y‖ ≤ Real.sqrt (1-δ) := by
    simp only [mem_closedBall,dist_zero_right]
  rw [hm]
  constructor
  · intro h
    have bn : δ ≤ ballDefiner y := by
      by_contra! hy
      have t : y ∈ T := by
        by_contra hT
        exact (not_lt_of_ge (de.trans (eb y ⟨h.1,hT⟩))) hy
      exact h.2 ⟨t,hy⟩
    rw [ballDefiner,real_inner_self_eq_norm_sq] at bn
    by_contra! hY
    nlinarith [norm_nonneg y]
  · intro h
    have nn : 0 ≤ ‖y‖ := norm_nonneg y
    have sq : ‖y‖^2 ≤ 1-δ := by nlinarith
    have yn : ‖y‖ ≤ 1 := by
      by_contra! hf
      nlinarith
    refine ⟨by simpa only [B,mem_closedBall,dist_zero_right] using yn,?_⟩
    rintro ⟨_,hy⟩
    rw [ballDefiner,real_inner_self_eq_norm_sq] at hy
    linarith

#print axioms actualOutgoingCappedCore_is_closedBall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalBall
