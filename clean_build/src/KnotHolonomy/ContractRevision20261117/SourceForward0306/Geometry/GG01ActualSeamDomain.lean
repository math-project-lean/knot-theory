import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualSeamGerm
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open Filter
open scoped _root_.Topology
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "B" => collarBase x d n S.completion
local notation "F" => uniformizingMap S.completion n C
theorem originalFullSeam_domain (hn : 0<n) (q : EitherFilled x d n) :
    B q ∈ (C).chart.target ↔ ∃ z : MatchedFull x d n S.completion C,z.val.1=q := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := GG25Canonical.positiveNativeUniformizing_onto n hn ((C).chart.symm (B q))
    refine ⟨⟨(q,v),?_,?_⟩,rfl⟩
    · change normalUniformizingCoordinates n v ∈ (C).chart.source
      rw [hv]; exact (C).chart.map_target h
    · change (C).chart (normalUniformizingCoordinates n v)=B q
      rw [hv]; exact (C).chart.right_inv h
  · rintro ⟨z,rfl⟩
    have h : (C).chart (normalUniformizingCoordinates n z.val.2)=B z.val.1 := z.property.2
    rw [←h]; exact (C).chart.map_source z.property.1
theorem originalPuncturedSeam_domain (hn : 0<n) (q : EitherFilled x d n)
    (h : B q∈(C).chart.target) (hp : ¬eitherBranch x d n q) :
    ∃ L : EitherFilled x d n → Model 4, ContinuousAt L q ∧
      (∀ᶠ y in 𝓝 q,L y∈OffAxisSource (G:=S.completion) n C ∧ F (L y)=B y) ∧
      ∀ᶠ w in 𝓝 (L q),∀ y,F w=B y → L y=w := by
  obtain ⟨z,rfl⟩ := (originalFullSeam_domain x d n S p hn q).mp h
  obtain ⟨L,he,cc,ep,eu⟩ := actualSeam_selectedGerm x d n S.completion C hn z hp
  exact ⟨L,cc,ep,he.symm ▸ eu⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.originalPuncturedSeam_domain
