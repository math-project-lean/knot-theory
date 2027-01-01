import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SheetTorsor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG24 GG01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
abbrev actualBranchSheet (a q : physicalEndOpen S.completion true) : ActualOutgoingLiftedEnd x d S.completion n :=
  ⟨(actualPhysicalLocalLift x d S.completion n a q,q),actualPhysicalLocalLift_projection x d S.completion n a q⟩

private theorem actualBranchSheet_continuousAt (a q : physicalEndOpen S.completion true)
    (hq : q∈actualPhysicalBranchDomain x d S.completion n a) :
    ContinuousAt (actualBranchSheet x d S a) q :=
  tendsto_subtype_rng.mpr ((actualPhysicalLocalLift_continuousAt_on x d S a q hq).prodMk continuousAt_id)

private theorem outgoingPower_projection (k : ℕ) (e : ActualOutgoingLiftedEnd x d S.completion n) :
    ((actualOutgoingPositiveDeck x d S.completion n)^[k] e).val.2=e.val.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

private theorem fixedSheetLabel_germ (a b q : physicalEndOpen S.completion true)
    (ha : q∈actualPhysicalBranchDomain x d S.completion n a)
    (hb : q∈actualPhysicalBranchDomain x d S.completion n b)
    (k : ℕ) (hk : (actualOutgoingPositiveDeck x d S.completion n)^[k] (actualBranchSheet x d S a q)=
      actualBranchSheet x d S b q) :
    ∀ᶠ z in 𝓝 q, (actualOutgoingPositiveDeck x d S.completion n)^[k] (actualBranchSheet x d S a z)=
      actualBranchSheet x d S b z := by
  let π : ActualOutgoingLiftedEnd x d S.completion n → physicalEndOpen S.completion true := fun e=>e.val.2
  have hπ : IsLocalHomeomorph π := (actualBoundary_localHomeomorph x d n).pullback_snd
    (actualPhysicalEndProjection S.completion true).continuous
  obtain ⟨C,hC,hπC⟩ := hπ (actualBranchSheet x d S b q)
  let F := fun z => (actualOutgoingPositiveDeck x d S.completion n)^[k] (actualBranchSheet x d S a z)
  have hF : ContinuousAt F q := ((actualOutgoingPositiveDeck x d S.completion n).continuous.iterate k).continuousAt.comp
    (actualBranchSheet_continuousAt x d S a q ha)
  have hFq : F q=actualBranchSheet x d S b q := hk
  have h₁ := hF (C.open_source.mem_nhds (hFq.symm ▸ hC))
  have h₂ := (actualBranchSheet_continuousAt x d S b q hb) (C.open_source.mem_nhds hC)
  filter_upwards [h₁,h₂] with z hz₁ hz₂
  apply C.injOn hz₁ hz₂
  rw [←hπC]
  exact outgoingPower_projection x d S k _

theorem actualOverlapSheetLabel_positive [NeZero n] (a b q : physicalEndOpen S.completion true)
    (ha : q∈actualPhysicalBranchDomain x d S.completion n a)
    (hb : q∈actualPhysicalBranchDomain x d S.completion n b) :
    ∃ k : ℕ,k<n ∧ ∀ᶠ z in 𝓝 q, (actualOutgoingPositiveDeck x d S.completion n)^[k]
      (actualBranchSheet x d S a z)=actualBranchSheet x d S b z := by
  obtain ⟨k,hk,H⟩ := actualOutgoingSheet_orbit_positive x d n S.completion
    (actualBranchSheet x d S a q) (actualBranchSheet x d S b q) rfl
  exact ⟨k,hk,fixedSheetLabel_germ x d S a b q ha hb k H⟩

theorem actualOverlapSheetLabel_zero (S₀ : ASDSetup.Raw.{u} d.disk 0 x.omega)
    (a b q : physicalEndOpen S₀.completion true)
    (ha : q∈actualPhysicalBranchDomain x d S₀.completion 0 a)
    (hb : q∈actualPhysicalBranchDomain x d S₀.completion 0 b) :
    (∃ k : ℕ,∀ᶠ z in 𝓝 q, (actualOutgoingPositiveDeck x d S₀.completion 0)^[k]
      (actualBranchSheet x d S₀ a z)=actualBranchSheet x d S₀ b z) ∨
    (∃ k : ℕ,∀ᶠ z in 𝓝 q, (actualOutgoingPositiveDeck x d S₀.completion 0)^[k]
      (actualBranchSheet x d S₀ b z)=actualBranchSheet x d S₀ a z) := by
  rcases actualOutgoingSheet_orbit_zero x d S₀.completion
    (actualBranchSheet x d S₀ a q) (actualBranchSheet x d S₀ b q) rfl with ⟨k,H⟩ | ⟨k,H⟩
  · exact Or.inl ⟨k,fixedSheetLabel_germ x d S₀ a b q ha hb k H⟩
  · exact Or.inr ⟨k,fixedSheetLabel_germ x d S₀ b a q hb ha k H⟩
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply GG13CoverNative GG13CoverLift
open scoped ContDiff
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (p₁ p₂ : Completion.Surface d.disk) (g₁ g₂ : P → Model 4)
  (o₁ : ∀ s,g₁ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₁).chart)
  (o₂ : ∀ s,g₂ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₂).chart)
  (e₁ : ∀ s,(coverPoint n (S.atlas.charts p₁).chart ⟨g₁ s,o₁ s⟩).val ∈ actualEndOpen S.completion true)
  (e₂ : ∀ s,(coverPoint n (S.atlas.charts p₂).chart ⟨g₂ s,o₂ s⟩).val ∈ actualEndOpen S.completion true)
  (u₁ u₂ t : P)
local notation "Q₁" => actualNativeEndPoint x d S p₁ g₁ o₁ e₁
local notation "Q₂" => actualNativeEndPoint x d S p₂ g₂ o₂ e₂
local notation "L₁" => actualNativeParameterLift x d S p₁ g₁ o₁ e₁
  (actualNativeSpatialBranch x d S p₁ g₁ o₁ e₁ u₁)
  (actualNativeSpatialBranch_projection x d S p₁ g₁ o₁ e₁ u₁)
local notation "L₂" => actualNativeParameterLift x d S p₂ g₂ o₂ e₂
  (actualNativeSpatialBranch x d S p₂ g₂ o₂ e₂ u₂)
  (actualNativeSpatialBranch_projection x d S p₂ g₂ o₂ e₂ u₂)

theorem actualNativeOverlap_fixedSignedLabel
    (h₁ : t∈actualLocalColumnDomain x d S p₁ g₁ o₁ e₁ u₁)
    (h₂ : t∈actualLocalColumnDomain x d S p₂ g₂ o₂ e₂ u₂)
    (hg : ContDiffAt ℝ ∞ g₁ t)
    (hSame : Q₁ =ᶠ[𝓝 t] Q₂) :
    (∃ k : ℕ,∀ᶠ s in 𝓝 t,(actualOutgoingPositiveDeck x d S.completion n)^[k] (L₁ s)=L₂ s) ∨
    (∃ k : ℕ,∀ᶠ s in 𝓝 t,(actualOutgoingPositiveDeck x d S.completion n)^[k] (L₂ s)=L₁ s) := by
  have ht : Q₁ t=Q₂ t := hSame.eq_of_nhds
  have h₂' : Q₁ t∈actualPhysicalBranchDomain x d S.completion n (Q₂ u₂) := by rw [ht]; exact h₂
  have H : (∃ k : ℕ, ∀ᶠ z in 𝓝 (Q₁ t), (actualOutgoingPositiveDeck x d S.completion n)^[k]
      (actualBranchSheet x d S (Q₁ u₁) z)=actualBranchSheet x d S (Q₂ u₂) z) ∨
    (∃ k : ℕ, ∀ᶠ z in 𝓝 (Q₁ t), (actualOutgoingPositiveDeck x d S.completion n)^[k]
      (actualBranchSheet x d S (Q₂ u₂) z)=actualBranchSheet x d S (Q₁ u₁) z) := by
    cases n with
    | zero => exact actualOverlapSheetLabel_zero x d S _ _ _ h₁ h₂'
    | succ m =>
      obtain ⟨k,_,H⟩ := actualOverlapSheetLabel_positive x d S _ _ _ h₁ h₂'
      exact Or.inl ⟨k,H⟩
  have hc := actualNativeEndPoint_continuousAt x d S p₁ g₁ o₁ e₁ t hg
  rcases H with ⟨k,H⟩ | ⟨k,H⟩
  · left; refine ⟨k,?_⟩
    filter_upwards [hc H,hSame] with s hs hq
    change (actualOutgoingPositiveDeck x d S.completion n)^[k] (actualBranchSheet x d S (Q₁ u₁) (Q₁ s)) =
      actualBranchSheet x d S (Q₂ u₂) (Q₂ s)
    rw [←hq]; exact hs
  · right; refine ⟨k,?_⟩
    filter_upwards [hc H,hSame] with s hs hq
    change (actualOutgoingPositiveDeck x d S.completion n)^[k] (actualBranchSheet x d S (Q₂ u₂) (Q₂ s)) =
      actualBranchSheet x d S (Q₁ u₁) (Q₁ s)
    rw [←hq]; exact hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOverlapSheetLabel_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOverlapSheetLabel_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualNativeOverlap_fixedSignedLabel
