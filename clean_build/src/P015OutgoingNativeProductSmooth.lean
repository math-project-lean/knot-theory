import P015OutgoingAcceptedWindow
import P015OutgoingAcceptedInverseTransfer
import P015OutgoingAcceptedSmoothTransfer
import P015ProductCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open GG01 GG02 GG25Canonical GC03
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Geometry Completion

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)} {hn : 0<n}
  {g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn g β p a) (q₀ : axisBox a N.radius)
  (hβb : β ≤ capAttachmentWidth x d)

include N q₀ in
private theorem outgoingD5_beta_pos : 0<β :=
  ((N.L q₀).val.1.2.property.1).trans (outgoingOriginalWindowClock_lt N q₀)

def outgoingD5ForwardAccepted (v : outgoingD5SourceOpen N q₀) :
    outgoingShiftCapOpen x d n hn β hβb 0 := by
  let z := outgoingD5ProductForward N q₀ v
  have hz : z.2.val∈Ioo 0 β := ⟨z.2.property.1,outgoingD5ProductForward_below_beta N q₀ v⟩
  let q : OutgoingBoundary x d n × outgoingShiftTimeOpen β 0 :=
    (z.1,⟨z.2.val,hz,by simpa only [mem_preimage,add_zero] using hz⟩)
  refine ⟨outgoingD5NativeForward N q₀ v.val,⟨q,?_⟩⟩
  change (outgoingFullCapHomeomorph x d n hn (outgoingShiftParameter x d n β hβb 0 q)).val = _
  have he : outgoingShiftParameter x d n β hβb 0 q = z := Prod.ext rfl (Subtype.ext rfl)
  rw [he]
  exact outgoingD5ProductForward_cap N q₀ v

/-- The selected original source map has genuine native product smoothness on
its whole original D5 source, including every axis point and the same β. -/
theorem outgoingD5ProductForwardOn_smooth_of_rawTranslations :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    ContMDiff 𝓘(ℝ,Model 4) OutgoingNativeProductModel ∞ (outgoingD5ProductForwardOn N q₀) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT
  have hf : ContMDiff 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingD5ForwardAccepted N q₀ hβb) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftCapOpen x d n hn β hβb 0) _).mp
    exact (contMDiff_subtype_val (U := outgoingD5TargetOpen N q₀)).comp
      (outgoingD5ForwardOn_smooth N q₀)
  apply (ContMDiff.subtypeVal_comp_iff (outgoingD5ProductOpen N q₀) _).mp
  exact (outgoingAcceptedProductInverse_smooth_of_rawTranslations x d n hn β hβb
    (outgoingD5_beta_pos N q₀) hT).comp hf

/-- The inverse is the literal full cap product map followed by the same
original native inverse chart, with both maps smooth on the actual open image. -/
theorem outgoingD5ProductInverseOn_smooth_of_rawTranslations :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ,Model 4) ∞ (outgoingD5ProductInverseOn N q₀) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT
  let q : outgoingD5ProductOpen N q₀ → OutgoingBoundary x d n × outgoingSmallTime β := fun v =>
    (v.val.1,⟨v.val.2.val,v.val.2.property.1,outgoingD5ProductOpen_below_beta N q₀ v⟩)
  have hq : ContMDiff OutgoingNativeProductModel OutgoingNativeProductModel ∞ q := by
    have hy : ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
        (fun v : outgoingD5ProductOpen N q₀ => (q v).1) :=
      by
        change ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
          (fun v : outgoingD5ProductOpen N q₀ => v.val.1)
        exact contMDiff_fst.comp (contMDiff_subtype_val (U := outgoingD5ProductOpen N q₀))
    have ht : ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ ℝ) ∞
        (fun v : outgoingD5ProductOpen N q₀ => (q v).2) := by
      apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime β) _).mp
      change ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ ℝ) ∞
        (fun v : outgoingD5ProductOpen N q₀ => v.val.2.val)
      exact (contMDiff_subtype_val (U := capAttachmentTimeOpen x d)).comp
        (contMDiff_snd.comp (contMDiff_subtype_val (U := outgoingD5ProductOpen N q₀)))
    exact hy.prodMk ht
  have hc : ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingD5ProductCap N q₀) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingD5TargetOpen N q₀) _).mp
    exact (outgoingAcceptedProductCap_smooth_of_rawTranslations x d n hn β
      (outgoingD5_beta_pos N q₀) hβb hT).comp hq
  exact (outgoingD5InverseOn_smooth N q₀).comp hc

/-- This is the same original D5 homeomorphism, now with both genuine native
smooth maps. No independently selected window or clock enters the definition. -/
def outgoingD5ProductDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    Diffeomorph 𝓘(ℝ,Model 4) OutgoingNativeProductModel
      (outgoingD5SourceOpen N q₀) (outgoingD5ProductOpen N q₀) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT
  exact {
    toEquiv := (outgoingD5ProductHomeomorph N q₀).toEquiv
    contMDiff_toFun := outgoingD5ProductForwardOn_smooth_of_rawTranslations N q₀ hβb hT
    contMDiff_invFun := outgoingD5ProductInverseOn_smooth_of_rawTranslations N q₀ hβb hT }

/-- Actual tangent inverse identities in both native spaces. -/
theorem outgoingD5Product_tangent_inverse_of_rawTranslations :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    ∀ v : outgoingD5SourceOpen N q₀,
      (mfderiv OutgoingNativeProductModel 𝓘(ℝ,Model 4) (outgoingD5ProductInverseOn N q₀)
          (outgoingD5ProductForwardOn N q₀ v)).comp
        (mfderiv 𝓘(ℝ,Model 4) OutgoingNativeProductModel (outgoingD5ProductForwardOn N q₀) v) =
          ContinuousLinearMap.id ℝ (Model 4) ∧
      (mfderiv 𝓘(ℝ,Model 4) OutgoingNativeProductModel (outgoingD5ProductForwardOn N q₀) v).comp
        (mfderiv OutgoingNativeProductModel 𝓘(ℝ,Model 4) (outgoingD5ProductInverseOn N q₀)
          (outgoingD5ProductForwardOn N q₀ v)) =
          ContinuousLinearMap.id ℝ GG41Product.Model := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT v
  let e := (outgoingD5ProductHomeomorph N q₀).toOpenPartialHomeomorph
  have he : e.MDifferentiable 𝓘(ℝ,Model 4) OutgoingNativeProductModel :=
    ⟨((outgoingD5ProductForwardOn_smooth_of_rawTranslations N q₀ hβb hT).mdifferentiable (by simp)).mdifferentiableOn,
      ((outgoingD5ProductInverseOn_smooth_of_rawTranslations N q₀ hβb hT).mdifferentiable (by simp)).mdifferentiableOn⟩
  refine ⟨he.symm_comp_deriv (x := v) (by trivial),?_⟩
  have h := he.comp_symm_deriv (x := e v) (by trivial)
  rw [e.left_inv (by trivial)] at h
  exact h

#print axioms outgoingD5ProductDiffeomorph
#print axioms outgoingD5Product_tangent_inverse_of_rawTranslations

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
