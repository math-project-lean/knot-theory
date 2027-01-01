import Posted906GateV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG01 GG13CoverNative GP01 GG13
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega)
set_option quotPrecheck false
local notation "chart(" p ")" => (S.atlas.charts p).chart
theorem posted906_original_parameter_smooth_germ (p : Completion.Surface d.disk) (side : Bool)
    (c : P) (γ : P→Model 4) (k : P→UnitS3 × capAttachmentTimeOpen x d)
    (off : ∀ᶠ t in 𝓝 c,γ t∈OffAxisSource n (chart(p)))
    (eq : ∀ᶠ t in 𝓝 c,originalCollarAmbient x d S.completion side (k t)=uniformizingMap S.completion n (chart(p)) (γ t))
    (hc : ContDiffAt ℝ ∞ γ c) :
    ContMDiffAt 𝓘(ℝ,P) ambientEndModel ∞ k c := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let F := actualOriginalSideBandDiffeomorph x d S.completion side
  let K := F ∘ k
  let B := actualOriginalSideBand x d S.completion side
  let P₀ := capAttachmentOriginalPiece x d S.completion
  have smooth : ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun t=>(K t).val.val) c := by
    let t := c
    let v : OffAxisSource (G:=S.completion) n (chart(p)) := ⟨γ t,off.self_of_nhds⟩
    let b := coverPoint n (chart(p)) v
    let J := coverBaseExtension S p b
    have hj := ((coverBaseExtension_smoothAt S p b v).of_le (by simp)).comp t hc.contMDiffAt
    have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) (J (γ t)) := (actualComplement_inclusion_contMDiff S.completion (J (γ t))).of_le (by simp)
    apply (hi.comp t hj).congr_of_eventuallyEq
    filter_upwards [off,eq] with w hw e
    change originalCollarAmbient x d S.completion side (k w)=(coverBaseExtension S p b (γ w)).val
    rw [coverBaseExtension_apply S p b (⟨γ w,hw⟩ : OffAxisSource (G:=S.completion) n (chart(p)))]
    exact e
  have cp : ContMDiffAt _ (𝓡 4) ∞ (fun t=>(K t).val) c := (ContMDiffAt.subtypeVal_comp_iff P₀ (fun t=>(K t).val) c).mp smooth
  have cb : ContMDiffAt _ (𝓡 4) ∞ K c := (ContMDiffAt.subtypeVal_comp_iff B K c).mp cp
  have h := F.symm.contMDiff.contMDiffAt.comp c cb
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>(F.symm_apply_apply (k t)).symm))

#print axioms posted906_original_parameter_smooth_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
