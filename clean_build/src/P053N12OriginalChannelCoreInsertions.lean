import P053N12OriginalChannelSource
import Mathlib.Analysis.Normed.Operator.Extend

/-! Linear dense insertions in the unchanged I13 native source and genuine
target graphs, at every finite order. This is completion infrastructure;
the actual cut-and-paste rotations and their bounds are proved separately. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeChannelCores
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing I13OriginalGlobalTransport
open P036OriginalTargetDensity P039OriginalChannelDensity

universe u v w z
variable (D : OriginalNativeAnalyticChannel.{u,v}) (m : ℕ)

def sourceInsertionLinear : D.SourceCore →ₗ[ℝ] D.SourceSpace m :=
  (sourceCompletionTransport D m).toLinearEquiv.toLinearMap.comp
    (coreInsertion (globalFiniteJetPreInner (R := D.ordered 1)
      D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant m D.measure))

@[simp] theorem sourceInsertionLinear_apply (s : D.SourceCore) :
    sourceInsertionLinear D m s = D.sourceInsertion m s := rfl

def targetCompletionTransport :
    completedCore (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge) ≃ₗᵢ[ℝ] D.TargetSpace m :=
  targetTransport D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 0) D.alternating2 (D.ordered 2)
    D.hodge D.weight m

def targetInsertionLinear : D.TargetCore →ₗ[ℝ] D.TargetSpace m :=
  (targetCompletionTransport D m).toLinearEquiv.toLinearMap.comp
    (coreInsertion (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge))

@[simp] theorem targetInsertionLinear_apply (s : D.TargetCore) :
    targetInsertionLinear D m s = D.targetInsertion m s := rfl

theorem targetInsertion_norm_sq (s : D.TargetCore) :
    ‖D.targetInsertion m s‖ ^ 2 =
      (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
        D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
        (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge).inner s s := by
  change ‖targetCompletionTransport D m (coreInsertion _ s)‖ ^ 2 = _
  rw [(targetCompletionTransport D m).norm_map]
  exact coreInsertion_norm_sq _ s

theorem targetInsertion_denseRange : DenseRange (D.targetInsertion m) := by
  exact (targetCompletionTransport D m).surjective.denseRange.comp
    (coreInsertion_denseRange (globalExteriorFiniteJetPreInner D.atlasLaws
      D.connection D.metric D.reference_smooth D.lc_smooth D.actual_first_covariant
      m D.measure (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge))
    (targetCompletionTransport D m).continuous

variable (C : OriginalNativeAnalyticChannel.{w,z})
  (Ds : Bool → OriginalNativeAnalyticChannel.{u,v})

abbrev PlusSourceCore := C.SourceCore × (∀ side, (Ds side).SourceCore)
abbrev PlusTargetCore := C.TargetCore × (∀ side, (Ds side).TargetCore)

def plusSourceInsertion : PlusSourceCore C Ds →ₗ[ℝ] originalN11PlusSource C Ds m where
  toFun s := WithLp.toLp 2 (C.sourceInsertion m s.1,
    WithLp.toLp 2 (fun side => (Ds side).sourceInsertion m (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (sourceInsertionLinear C m).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Ds side) m).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (sourceInsertionLinear C m).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Ds side) m).map_smul c (s.2 side)

def plusTargetInsertion : PlusTargetCore C Ds →ₗ[ℝ] originalN11PlusTarget C Ds m where
  toFun s := WithLp.toLp 2 (C.targetInsertion m s.1,
    WithLp.toLp 2 (fun side => (Ds side).targetInsertion m (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (targetInsertionLinear C m).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Ds side) m).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (targetInsertionLinear C m).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Ds side) m).map_smul c (s.2 side)

theorem plusSourceInsertion_norm_sq (s : PlusSourceCore C Ds) :
    ‖plusSourceInsertion m C Ds s‖ ^ 2 =
      ‖C.sourceInsertion m s.1‖ ^ 2 +
      ∑ side, ‖(Ds side).sourceInsertion m (s.2 side)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

theorem plusTargetInsertion_norm_sq (s : PlusTargetCore C Ds) :
    ‖plusTargetInsertion m C Ds s‖ ^ 2 =
      ‖C.targetInsertion m s.1‖ ^ 2 +
      ∑ side, ‖(Ds side).targetInsertion m (s.2 side)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

theorem plusSourceInsertion_denseRange : DenseRange (plusSourceInsertion m C Ds) := by
  let eD := PiLp.continuousLinearEquiv 2 ℝ (fun side => (Ds side).SourceSpace m)
  have hD : DenseRange (fun s : ∀ side, (Ds side).SourceCore =>
      WithLp.toLp 2 (fun side => (Ds side).sourceInsertion m (s side))) :=
    eD.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun side => sourceInsertion_denseRange (Ds side) m))
      eD.symm.continuous
  let eP := WithLp.prodContinuousLinearEquiv 2 ℝ (C.SourceSpace m)
    (PiLp 2 (fun side => (Ds side).SourceSpace m))
  exact eP.symm.surjective.denseRange.comp
    ((sourceInsertion_denseRange C m).prodMap hD) eP.symm.continuous

theorem plusTargetInsertion_denseRange : DenseRange (plusTargetInsertion m C Ds) := by
  let eD := PiLp.continuousLinearEquiv 2 ℝ (fun side => (Ds side).TargetSpace m)
  have hD : DenseRange (fun s : ∀ side, (Ds side).TargetCore =>
      WithLp.toLp 2 (fun side => (Ds side).targetInsertion m (s side))) :=
    eD.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun side => targetInsertion_denseRange (Ds side) m))
      eD.symm.continuous
  let eP := WithLp.prodContinuousLinearEquiv 2 ℝ (C.TargetSpace m)
    (PiLp 2 (fun side => (Ds side).TargetSpace m))
  exact eP.symm.surjective.denseRange.comp
    ((targetInsertion_denseRange C m).prodMap hD) eP.symm.continuous

#print axioms targetCompletionTransport
#print axioms targetInsertion_denseRange
#print axioms plusSourceInsertion_norm_sq
#print axioms plusTargetInsertion_norm_sq
#print axioms plusSourceInsertion_denseRange
#print axioms plusTargetInsertion_denseRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeChannelCores
