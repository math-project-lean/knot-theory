import P053N12OriginalMinusProducts

import P053N12OriginalChannelCoreInsertions
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A02
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A11

set_option linter.unusedSectionVars false

/-! Dense core insertions into the literal original minus products. The
retained factor is the existing original physical graph, and each cap
factor is its existing I13 physical graph. All three components retain
their original norm and finite-jet normalization. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
open Set Function
open scoped Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity

universe u v w
private theorem product_norm_sq {E : Type v} {F : Bool → Type w}
    [NormedAddCommGroup E] [∀ i, NormedAddCommGroup (F i)]
    (a : E) (b : ∀ i, F i) :
    ‖WithLp.toLp 2 (a, WithLp.toLp 2 b)‖ ^ 2 = ‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (fun z : ℝ => ‖a‖ ^ 2 + z) (PiLp.norm_sq_eq_of_L2 F (WithLp.toLp 2 b))

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Cap : Bool → OriginalNativeAnalyticChannel.{v,w})

abbrev MinusSourceCore := OriginalCore S 1 R1 × (∀ side, (Cap side).SourceCore)
abbrev MinusTargetCore := Analytic.A07.targetCore S hS R0 Ra ×
  (∀ side, (Cap side).TargetCore)
def sourceInsertion : MinusSourceCore S R1 Cap →ₗ[ℝ] MinusSource S Cap where
  toFun s := WithLp.toLp 2 (retainedSourceCoreMap S hS R1 s.1,
    WithLp.toLp 2 (fun side => (Cap side).sourceInsertion S.order (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (retainedSourceCoreMap S hS R1).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Cap side) S.order).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (retainedSourceCoreMap S hS R1).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Cap side) S.order).map_smul c (s.2 side)

def targetInsertion : MinusTargetCore S hS R0 Ra Cap →ₗ[ℝ] MinusTarget S Cap where
  toFun s := WithLp.toLp 2 (Analytic.A07.coreMap S hS R0 Ra R2 s.1,
    WithLp.toLp 2 (fun side => (Cap side).targetInsertion (S.order-1) (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (Analytic.A07.coreMap S hS R0 Ra R2).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Cap side) (S.order-1)).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (Analytic.A07.coreMap S hS R0 Ra R2).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Cap side) (S.order-1)).map_smul c (s.2 side)

theorem sourceInsertion_norm_sq (s : MinusSourceCore S R1 Cap) :
    ‖sourceInsertion S hS R1 Cap s‖ ^ 2 =
      ‖retainedSourceCoreMap S hS R1 s.1‖ ^ 2 +
      ∑ side, ‖(Cap side).sourceInsertion S.order (s.2 side)‖ ^ 2 := by
  exact product_norm_sq _ _

theorem targetInsertion_norm_sq (s : MinusTargetCore S hS R0 Ra Cap) :
    ‖targetInsertion S hS R0 Ra R2 Cap s‖ ^ 2 =
      ‖Analytic.A07.coreMap S hS R0 Ra R2 s.1‖ ^ 2 +
      ∑ side, ‖(Cap side).targetInsertion (S.order-1) (s.2 side)‖ ^ 2 := by
  exact product_norm_sq _ _

theorem sourceInsertion_denseRange : DenseRange (sourceInsertion S hS R1 Cap) := by
  let eD := PiLp.continuousLinearEquiv 2 ℝ (fun side => (Cap side).SourceSpace S.order)
  have hD : DenseRange (fun s : ∀ side, (Cap side).SourceCore =>
      WithLp.toLp 2 (fun side => (Cap side).sourceInsertion S.order (s side))) :=
    eD.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun side => P039OriginalChannelDensity.sourceInsertion_denseRange (Cap side) S.order))
      eD.symm.continuous
  let eP := WithLp.prodContinuousLinearEquiv 2 ℝ (actualGraphSource S)
    (PiLp 2 (fun side => (Cap side).SourceSpace S.order))
  exact eP.symm.surjective.denseRange.comp
    ((retainedSourceCoreMap_denseRange S hS R1).prodMap hD) eP.symm.continuous

theorem targetInsertion_denseRange : DenseRange (targetInsertion S hS R0 Ra R2 Cap) := by
  let eD := PiLp.continuousLinearEquiv 2 ℝ (fun side => (Cap side).TargetSpace (S.order-1))
  have hD : DenseRange (fun s : ∀ side, (Cap side).TargetCore =>
      WithLp.toLp 2 (fun side => (Cap side).targetInsertion (S.order-1) (s side))) :=
    eD.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun side => P043NativeChannelCores.targetInsertion_denseRange
        (Cap side) (S.order-1))) eD.symm.continuous
  let eP := WithLp.prodContinuousLinearEquiv 2 ℝ (actualGraphTarget S)
    (PiLp 2 (fun side => (Cap side).TargetSpace (S.order-1)))
  exact eP.symm.surjective.denseRange.comp
    ((Analytic.A11.coreMap_denseRange S hS R0 Ra R2).prodMap hD) eP.symm.continuous

@[simp] theorem retained_source_column (s : OriginalCore S 1 R1) :
    sourceInsertion S hS R1 Cap (s,0)=
      WithLp.toLp 2 (retainedSourceCoreMap S hS R1 s,0) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext rfl
  apply (WithLp.equiv 2 _).injective
  funext side
  exact (sourceInsertionLinear (Cap side) S.order).map_zero

#print axioms sourceInsertion
#print axioms targetInsertion
#print axioms sourceInsertion_denseRange
#print axioms targetInsertion_denseRange
#print axioms retained_source_column
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores
