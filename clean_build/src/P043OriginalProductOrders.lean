import P043OriginalProductCores
import P043OriginalEnergyReadback

set_option linter.unusedSectionVars false

/-! The literal original minus source product at every finite order.
The ambient physical jet norm is exactly the inherited original Sobolev
norm; only the order index varies. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Set Function
open scoped Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductOrders
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open P036OriginalTargetDensity P043OriginalProductCores P043NativeChannelCores
universe u v w
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (Cap : Bool→OriginalNativeAnalyticChannel.{v,w}) (m : ℕ)

abbrev MinusSourceAt := WithLp 2 (OriginalTensorSobolevModule S 1 m × PiLp 2 (fun side=>(Cap side).SourceSpace m))

def sourceInsertionAt : MinusSourceCore S R1 Cap→ₗ[ℝ]MinusSourceAt S Cap m where
  toFun s := WithLp.toLp 2 (originalOrderedCoreMap S hS 1 m R1 s.1,
    WithLp.toLp 2 (fun side=>(Cap side).sourceInsertion m (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (originalOrderedCoreMap S hS 1 m R1).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Cap side) m).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (originalOrderedCoreMap S hS 1 m R1).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (sourceInsertionLinear (Cap side) m).map_smul c (s.2 side)

theorem sourceInsertionAt_order (s : MinusSourceCore S R1 Cap) :
    sourceInsertionAt S hS R1 Cap S.order s=P043OriginalProductCores.sourceInsertion S hS R1 Cap s := rfl

theorem original_norm (a : OriginalCore S 1 R1) :
    ‖originalOrderedCoreMap S hS 1 m R1 a‖=
      ‖KnotHolonomy.P036OriginalPhysicalFiniteCore.physicalJetMapLinear S hS R1 m a‖ := rfl

theorem sourceInsertionAt_denseRange : DenseRange (sourceInsertionAt S hS R1 Cap m) := by
  let eD := PiLp.continuousLinearEquiv 2 ℝ (fun side=>(Cap side).SourceSpace m)
  have hD : DenseRange (fun s : ∀side,(Cap side).SourceCore=>
      WithLp.toLp 2 (fun side=>(Cap side).sourceInsertion m (s side))) :=
    eD.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun side=>P039OriginalChannelDensity.sourceInsertion_denseRange (Cap side) m))
      eD.symm.continuous
  let eP := WithLp.prodContinuousLinearEquiv 2 ℝ (OriginalTensorSobolevModule S 1 m)
    (PiLp 2 (fun side=>(Cap side).SourceSpace m))
  exact eP.symm.surjective.denseRange.comp
    ((originalOrderedCoreMap_denseRange S hS 1 m R1).prodMap hD) eP.symm.continuous



/-- The preserved all-order compact-core density makes the original
physical ordered completion onto, so its original normed carrier is complete. -/
def orderedEquivalence :
    NativeSobolevCompletion.completedCore (KnotHolonomy.P036OriginalTargetSpace.orderedForm S hS m 1 R1)≃ₗᵢ[ℝ]
      OriginalTensorSobolevModule S 1 m := by
  let G := KnotHolonomy.P036OriginalTargetSpace.orderedForm S hS m 1 R1
  let C := KnotHolonomy.P036OrderedPhysicalCompletion.orderedPhysicalCompletionMap S hS 1 m R1
  have hcore (a : OriginalCore S 1 R1) : C (NativeSobolevCompletion.coreInsertion G a)=
      originalOrderedCoreMap S hS 1 m R1 a :=
    Subtype.ext (KnotHolonomy.P036OrderedPhysicalCompletion.orderedPhysicalCompletionMap_core S hS 1 m R1 a)
  have hs : range (originalOrderedCoreMap S hS 1 m R1)⊆range C := by
    rintro _ ⟨a,rfl⟩
    exact ⟨NativeSobolevCompletion.coreInsertion G a,hcore a⟩
  have honto : Surjective C := by
    intro y
    exact closure_minimal hs C.isometry.isClosedEmbedding.isClosed_range
      (originalOrderedCoreMap_denseRange S hS 1 m R1 y)
  exact LinearIsometryEquiv.ofSurjective C honto

def sourceComplete : CompleteSpace (OriginalTensorSobolevModule S 1 m) :=
  (orderedEquivalence S hS R1 m).symm.toIsometryEquiv.completeSpace

section Target
-- Match the already checked literal target-product instance budget.
set_option synthInstance.maxHeartbeats 300000
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "TA" => KnotHolonomy.P036OriginalTargetSpace.targetSobolev S hS m R0 Ra R2 H
local notation "insert" => KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2 H

/-- The already preserved original target form completion is used here
only to state all finite-order core norms. Actual V uses the literal
physical target carrier and its proved A07 insertion. -/
def targetInsertionAt : MinusTargetCore S hS R0 Ra Cap→ₗ[ℝ]
    WithLp 2 (TA×PiLp 2 (fun side=>(Cap side).TargetSpace m)) where
  toFun s := WithLp.toLp 2 (insert s.1,WithLp.toLp 2 (fun side=>(Cap side).targetInsertion m (s.2 side)))
  map_add' s t := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (insert).map_add s.1 t.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Cap side) m).map_add (s.2 side) (t.2 side)
  map_smul' c s := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact (insert).map_smul c s.1
    · apply (WithLp.equiv 2 _).injective
      funext side
      exact (targetInsertionLinear (Cap side) m).map_smul c (s.2 side)

private theorem product_norm_congr {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (a : E) (b : F) (c : G) (h : ‖a‖=‖b‖) :
    ‖WithLp.toLp 2 (a,c)‖=‖WithLp.toLp 2 (b,c)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖^2+‖c‖^2=‖b‖^2+‖c‖^2
  rw [h]

theorem targetInsertionAt_order_norm (s : MinusTargetCore S hS R0 Ra Cap) :
    ‖targetInsertionAt S hS Cap (S.order-1) R0 Ra R2 s‖=
      ‖P043OriginalProductCores.targetInsertion S hS R0 Ra R2 Cap s‖ := by
  have hnorm := P043OriginalEnergyReadback.target_completion_norm S hS R0 Ra R2 s.1
  exact product_norm_congr
    (KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS (S.order-1) R0 Ra R2 H s.1)
    (Analytic.A07.coreMap S hS R0 Ra R2 s.1)
    (WithLp.toLp 2 (fun side=>(Cap side).targetInsertion (S.order-1) (s.2 side))) hnorm

end Target

#print axioms sourceInsertionAt
#print axioms sourceInsertionAt_order
#print axioms sourceInsertionAt_denseRange
#print axioms targetInsertionAt
#print axioms targetInsertionAt_order_norm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductOrders
