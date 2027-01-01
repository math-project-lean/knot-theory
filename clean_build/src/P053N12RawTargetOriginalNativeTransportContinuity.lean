import P053N12RawTargetOriginalNativeArrowInverse

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeLaws
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)

private theorem tensor_precomp_continuous :
    Continuous (fun p :
      (NativeAlternating 4 2 ASDAdjoint.AdjointModel) × (Model 4 →L[ℝ] Model 4) =>
      p.1.compContinuousLinearMap p.2) :=
  continuous_iff_continuousAt.mpr (fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap p).continuousAt)

private theorem tensor_postcomp_continuous :
    Continuous (fun p : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ×
      (NativeAlternating 4 2 ASDAdjoint.AdjointModel) =>
      p.1.compContinuousAlternatingMap p.2) := by
  let post : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) →L[ℝ]
      (NativeAlternating 4 2 ASDAdjoint.AdjointModel) →L[ℝ]
        (NativeAlternating 4 2 ASDAdjoint.AdjointModel) :=
    (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ (Model 4)
      ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel (ι := Fin 2)).mkContinuous₂ 1
      (by
        intro L T
        have he :
            (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ (Model 4)
              ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel (ι := Fin 2)) L T =
              L.compContinuousAlternatingMap T := by
          apply ContinuousAlternatingMap.ext
          intro v
          rfl
        rw [he]
        simpa only [one_mul] using L.norm_compContinuousAlternatingMap_le T)
  have hc : Continuous (fun p : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ×
      (NativeAlternating 4 2 ASDAdjoint.AdjointModel) => post p.1) :=
    post.continuous.comp continuous_fst
  exact hc.clm_apply continuous_snd

theorem overlap_action_continuous (a : OriginalNativeArrow S)
    (f : Model 4 → NativeAlternating 4 2 ASDAdjoint.AdjointModel)
    (hf : ContinuousOn f a.change.source) :
    ContinuousOn (fun x => R.overlap a x (f x)) a.change.source := by
  have hpre : ContinuousOn
      (fun x => (f x).compContinuousLinearMap
        (originalNativeArrowDerivative S a x).symm.toContinuousLinearMap)
      a.change.source :=
    tensor_precomp_continuous.comp_continuousOn
      (hf.prodMk (arrowInverse_continuous S a))
  have hl : ContinuousOn
      (fun x => (a.linear x).toContinuousLinearEquiv.toContinuousLinearMap) a.change.source :=
    a.linear_smooth.continuousOn
  have hpost : ContinuousOn (fun x =>
      (a.linear x).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        ((f x).compContinuousLinearMap
          (originalNativeArrowDerivative S a x).symm.toContinuousLinearMap)) a.change.source :=
    tensor_postcomp_continuous.comp_continuousOn (hl.prodMk hpre)
  apply hpost.congr
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  change (R.overlap a x (f x)) v =
    a.linear x ((f x) (fun j => (originalNativeArrowDerivative S a x).symm (v j)))
  have hr := R.overlap_apply a x hx (f x) v
  simpa only [originalNativeAtlas, originalNativeAdjoint,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hr

#print axioms overlap_action_continuous
end KnotHolonomy.P036OriginalNativeHodgeLaws
