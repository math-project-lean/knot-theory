import KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketCompact
import KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE ONLY, not elaborated or kernel checked in this session.

The one required whole-graph direction: for the SAME S and approved weight,
the original native graph with background u differs compactly from the
original graph with background zero. The actual core difference is the
trace and self-dual exterior output of the SAME completed bracket LB(u).
The genuine closed target and its original norm are retained throughout.

Only a norm comparison to the actual compact LB map is used. No generic
compact-perturbation/Fredholm/index theorem is introduced, and no first
reference Fredholm or numerical index conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261021.ScalarTarget
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarAction
open KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketCompact
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev actualGraphSource :=
  revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order

abbrev actualGraphTarget :=
  revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order

abbrev actualGraphRealizes (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (L : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order S.weight a
    (actualGraphSource S) (actualGraphTarget S) L

/-- The literal two components, in the genuine target, of one actual
rank-two physical tensor. This is a relation, not an independent output. -/
def actualTargetReadout (y : actualGraphTarget S)
    (T : ASDAdjoint.CovariantTensor S.bundle 2) : Prop :=
  ∃ (v0 : OriginalTensorSobolevModule S 0 (S.order-1))
    (v2 : OriginalTensorSobolevModule S 2 (S.order-1)),
    y.val = WithLp.toLp 2 (v0.val,v2.val) ∧
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 (S.order-1) (fun _ => 1) v0
      (nativeTensorTraceLast S.metricData.metric T) ∧
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) v2
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)

private theorem nativeExterior_add
    (A B : ASDAdjoint.CovariantTensor S.bundle 2) :
    nativeTensorExteriorOutput S.bundle (A+B) =
      nativeTensorExteriorOutput S.bundle A + nativeTensorExteriorOutput S.bundle B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  change (A q (fun i => v i)+B q (fun i => v i)) -
      (A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)) +
        B q (fun i => v (Equiv.swap (0 : Fin 2) 1 i))) = _
  change _ = (A q (fun i => v i)-A q (fun i => v (Equiv.swap (0 : Fin 2) 1 i))) +
    (B q (fun i => v i)-B q (fun i => v (Equiv.swap (0 : Fin 2) 1 i)))
  abel

private theorem nativeSelfDualOutput_add
    (A B : ASDAdjoint.CovariantTensor S.bundle 2) :
    nativeTensorSelfDualOutput S.bundle S.metricData.metric (A+B) =
      nativeTensorSelfDualOutput S.bundle S.metricData.metric A +
        nativeTensorSelfDualOutput S.bundle S.metricData.metric B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (nativeTensorExteriorOutput S.bundle (A+B)) q).toContinuousMultilinearMap =
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle A) q).toContinuousMultilinearMap +
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle B) q).toContinuousMultilinearMap
  rw [nativeExterior_add]
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun r => nativeTensorExteriorOutput S.bundle A r +
      nativeTensorExteriorOutput S.bundle B r) q).toContinuousMultilinearMap = _
  rw [nativeSelfDualPart_add]
  exact ContinuousAlternatingMap.toContinuousMultilinearMap_add _ _

theorem actualTargetReadout_add
    (y z : actualGraphTarget S) (A B : ASDAdjoint.CovariantTensor S.bundle 2)
    (hy : actualTargetReadout S y A) (hz : actualTargetReadout S z B) :
    actualTargetReadout S (y+z) (A+B) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨a0,a2,hya,ha0,ha2⟩ := hy
  obtain ⟨b0,b2,hzb,hb0,hb2⟩ := hz
  refine ⟨a0+b0,a2+b2,?_,?_,?_⟩
  · change y.val+z.val = _
    rw [hya,hzb]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk]
    rfl
  · rw [nativeTensorTraceLast_add]
    exact revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 (S.order-1) (fun _ => 1)
      a0 b0 _ _ ha0 hb0
  · rw [nativeSelfDualOutput_add]
    exact revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1)
      a2 b2 _ _ ha2 hb2

include hS in
/-- Fixed geometry and order select D before every rough input tensor and
its representative. This reuses the existing genuine alternating closure
and self-dual target membership, not an unconstrained rank-two codomain. -/
theorem actualTargetReadout_exists_bound :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (w : OriginalTensorSobolevModule S 2 (S.order-1))
        (T : ASDAdjoint.CovariantTensor S.bundle 2),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-1) (fun _ => 1) w T →
        ∃ y : actualGraphTarget S, actualTargetReadout S y T ∧ ‖y‖ ≤ D*‖w‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let CE : ℝ := 1+(((S.order-1)+1 : ℕ) : ℝ)
  let CH : ℝ := CE/2
  let CT : ℝ := (((S.order-1)+1 : ℕ) : ℝ)*2
  let D : ℝ := CT+CH*CE
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  have hCH : 0 ≤ CH := by dsimp [CH]; positivity
  have hCT : 0 ≤ CT := by dsimp [CT]; positivity
  refine ⟨D,add_nonneg hCT (mul_nonneg hCH hCE),?_⟩
  intro w T hT
  let v0 := originalSobolevTraceMap S hS 0 (S.order-1) w
  have h0 := originalSobolevTraceMap_physical S hS 0 (S.order-1) w T hT
  obtain ⟨e,he,henorm⟩ := actualSobolevExterior_exists_twoForm_bound S (S.order-1) w T hT
  let p := actualSelfDualCompletion S hS (S.order-1) e
  let v2 := twoFormSobolevOriginal S (S.order-1) p
  have h2 := actualSelfDualCompletion_physical S hS (S.order-1) e
    (nativeTensorExteriorOutput S.bundle T) he
  let y := WithLp.toLp 2 (v0.val,v2.val)
  have hydec : y =
      WithLp.toLp 2 (v0.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
        S.measure 2 (S.order-1))) +
      WithLp.toLp 2 ((0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
        S.measure 0 (S.order-1)),v2.val) := by
    apply WithLp.ofLp_injective 2
    simp only [y,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk,add_zero,zero_add]
  have htarget : y ∈ actualGraphTarget S := by
    rw [hydec]
    exact (actualGraphTarget S).add_mem
      (originalScalar_in_target S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order v0)
      (actualSelfDualCompletion_in_target S hS S.order e)
  refine ⟨⟨y,htarget⟩,⟨v0,v2,rfl,h0,h2⟩,?_⟩
  have hnE : ‖e‖ ≤ CE*‖w‖ := by
    have hr := ENNReal.toReal_mono (by finiteness) henorm
    change ‖e.val‖ ≤ CE*‖w.val‖
    have hrCE : (1+(((S.order-1)+1 : ℕ) : ℝ≥0∞)).toReal = CE := by
      rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_one,ENNReal.toReal_natCast]
    simpa only [ENNReal.toReal_mul,hrCE,toReal_enorm] using hr
  have hn2 : ‖v2.val‖ ≤ (CH*CE)*‖w‖ := by
    calc
      _ ≤ CH*‖e‖ := actualSelfDualCompletion_norm_bound S hS (S.order-1) e
      _ ≤ CH*(CE*‖w‖) := mul_le_mul_of_nonneg_left hnE hCH
      _ = _ := by ring
  have hn0 : ‖v0.val‖ ≤ CT*‖w‖ := originalSobolevTraceMap_norm_bound S hS 0 (S.order-1) w
  change ‖y‖ ≤ D*‖w‖
  calc
    _ ≤ ‖v0.val‖+‖v2.val‖ := by
      rw [hydec]
      exact (norm_add_le _ _).trans_eq (by rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd])
    _ ≤ CT*‖w‖+(CH*CE)*‖w‖ := add_le_add hn0 hn2
    _ = D*‖w‖ := by dsimp [D]; ring

/-- The derivative and logarithmic-weight terms cancel at the same weight.
This identity precedes trace, alternation, completion and any compactness. -/
theorem actualConjugatedFirstTensor_zero_background_add
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) :
    nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b hb S.weight =
      nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint (fun _ => 0) b hb S.weight +
      nativeMixedCommutatorTensor S.bundle a b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hz : nativeMixedCommutatorTensor S.bundle (fun _ => 0) b = 0 := by
    rw [←originalTensorCommutator_one_eq_mixed]
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change actualBilinearTensorProduct (commutatorContinuous (S.bundle.Fiber q)) 0 (b q) v = 0
    rw [actualBilinearTensorProduct_apply,ContinuousMultilinearMap.zero_apply,
      map_zero,ContinuousLinearMap.zero_apply]
  funext q
  change nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val b hb q + nativeMixedCommutatorTensor S.bundle a b q +
      nativeLogTensor S.bundle S.weight b q =
    (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val b hb q + nativeMixedCommutatorTensor S.bundle (fun _ => 0) b q +
      nativeLogTensor S.bundle S.weight b q) + nativeMixedCommutatorTensor S.bundle a b q
  rw [congrFun hz q]
  change _ = (_+0+_)+_
  abel

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem actualTargetReadout_nativeCoreGraph
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (y : actualGraphTarget S)
    (hy : actualTargetReadout S y
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight)) :
    ((actualBracketCoreElement S 1 S.order b).val,y.val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight a := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨v0,v2,hy,h0,h2⟩ := hy
  let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
  let R0 := nativeTensorTraceLast S.metricData.metric T
  let R2 := nativeTensorSelfDualOutput S.bundle S.metricData.metric T
  let F0 := nativeTensorExteriorOutput S.bundle T
  refine ⟨b,v0,v2,(fun q => S.weight q • R0 q),(fun q => S.weight q • R2 q),
    (fun q => S.weight q • F0 q),rfl,hy,y.property,
    originalPhysical_rescale S 0 (S.order-1) S.weight v0 R0 h0,
    originalPhysical_rescale S 2 (S.order-1) S.weight v2 R2 h2,
    actualConjugatedExterior_represents S hphi a b.val.val b.val.property.1,?_,?_⟩
  · exact Eventually.of_forall (fun q s =>
      actualConjugatedScalar_rescaled_action S hphi a b.val.val b.val.property.1 q s)
  · apply Eventually.of_forall
    intro q
    rw [nativeSelfDualPart_scalar]
    exact (ContinuousAlternatingMap.toContinuousMultilinearMap_smul _ _).symm

/-- The exact entire-graph equality in Realizes identifies this core value.
No enlargement to a maximal weak domain is used. -/
theorem actualGraphRealizes_core_value
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (L : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hL : actualGraphRealizes S a L)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (y : actualGraphTarget S)
    (hy : ((actualBracketCoreElement S 1 S.order b).val,y.val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order S.weight a) :
    L (actualBracketCoreElement S 1 S.order b) = y := by
  have hm : ((actualBracketCoreElement S 1 S.order b).val,y.val) ∈
      range (fun x : actualGraphSource S => (x.val,(L x).val)) := by
    rw [hL.2.2.2.2]
    exact subset_closure hy
  obtain ⟨x,hx⟩ := hm
  have hxb : x = actualBracketCoreElement S 1 S.order b := Subtype.ext (congrArg Prod.fst hx)
  exact Subtype.ext (by simpa only [hxb] using congrArg Prod.snd hx)

include hS in
private theorem actualZeroBackground_represents :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order
      (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0) :=
  revisedPhysicalRealization_zero S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1)

include hS hphi in
/-- Compact difference in the actual genuine closed target. The norm
comparison uses only the SAME original LB and the fixed trace/SD readout. -/
theorem actualRegularWholeGraph_background_difference_isCompact
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u a)
    (Du D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hu : actualGraphRealizes S a Du)
    (h0 : actualGraphRealizes S (fun _ => 0) D0) :
    IsCompactOperator (Du-D0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : CompleteSpace (actualGraphTarget S) :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  obtain ⟨CB,hCB,hbackground⟩ := originalBackgroundBracket_nativeTerm S hS
  obtain ⟨LB,hLB,hLBnorm⟩ := hbackground u a ha
  have hcompact := actualOriginalBackgroundBracket_isCompact_of_core_physical S hS u a ha LB
    (fun b => (hLB b).1)
  obtain ⟨C0,C1,hC0,hC1,hfirst⟩ := actualConjugatedFirstTensor_boundedMap S hS hphi
  obtain ⟨Lref,hLref,hLrefnorm⟩ := hfirst
    (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0)
    (actualZeroBackground_represents S hS)
  obtain ⟨D,hD,hreadout⟩ := actualTargetReadout_exists_bound S hS
  have hcore (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
      ‖(Du-D0) (actualBracketCoreElement S 1 S.order b)‖ ≤
        D*‖LB (actualBracketCoreElement S 1 S.order b)‖ := by
    let x := actualBracketCoreElement S 1 S.order b
    let T0 := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight
    let TB := nativeMixedCommutatorTensor S.bundle a b.val.val
    obtain ⟨y0,hy0,_hy0norm⟩ := hreadout (Lref x) T0 (hLref b).1
    obtain ⟨yB,hyB,hyBnorm⟩ := hreadout (LB x) TB (hLB b).1
    have href := actualGraphRealizes_core_value S (fun _ => 0) D0 h0 b y0
      (actualTargetReadout_nativeCoreGraph S hphi (fun _ => 0) b y0 hy0)
    have hsum : actualTargetReadout S (y0+yB)
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) := by
      rw [actualConjugatedFirstTensor_zero_background_add]
      exact actualTargetReadout_add S y0 yB T0 TB hy0 hyB
    have hactual := actualGraphRealizes_core_value S a Du hu b (y0+yB)
      (actualTargetReadout_nativeCoreGraph S hphi a b (y0+yB) hsum)
    change ‖Du x-D0 x‖ ≤ D*‖LB x‖
    rw [hactual,href,add_sub_cancel_left]
    exact hyBnorm
  have hbound (x : actualGraphSource S) : ‖(Du-D0) x‖ ≤ D*‖LB x‖ := by
    obtain ⟨b,hb⟩ := sobolev_core_sequence S 1 S.order x
    have hx : Tendsto (fun n => actualBracketCoreElement S 1 S.order (b n)) atTop (𝓝 x) :=
      tendsto_subtype_rng.mpr hb
    exact le_of_tendsto_of_tendsto
      ((((Du-D0).continuous.tendsto x).comp hx).norm)
      ((((LB.continuous.tendsto x).comp hx).norm).const_mul D)
      (Eventually.of_forall fun n => hcore (b n))
  exact isCompactOperator_of_norm_le_compact LB (Du-D0) hcompact D hD hbound

include hS hphi in
/-- The reference realization is selected before the original background
and EVERY representative. Only the background changes; S and weight stay
literal. This is a compact-difference theorem, not a Fredholm theorem. -/
theorem actualRegularWholeGraph_exists_reference_compact_difference :
    ∃ D0 : actualGraphSource S →L[ℝ] actualGraphTarget S,
      actualGraphRealizes S (fun _ => 0) D0 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∃ Du : actualGraphSource S →L[ℝ] actualGraphTarget S,
          actualGraphRealizes S a Du ∧ IsCompactOperator (Du-D0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C0,C1,hC0,hC1,hgraph⟩ := actualRegular_wholeGraph_realizes S hS hphi
  obtain ⟨D0,h0,_h0norm⟩ := hgraph
    (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0)
    (actualZeroBackground_represents S hS)
  refine ⟨D0,h0,?_⟩
  intro u a ha
  obtain ⟨Du,hu,_hunorm⟩ := hgraph u a ha
  exact ⟨Du,hu,actualRegularWholeGraph_background_difference_isCompact S hS hphi u a ha Du D0 hu h0⟩

#print axioms actualTargetReadout_add
#print axioms actualTargetReadout_exists_bound
#print axioms actualConjugatedFirstTensor_zero_background_add
#print axioms actualTargetReadout_nativeCoreGraph
#print axioms actualGraphRealizes_core_value
#print axioms actualRegularWholeGraph_background_difference_isCompact
#print axioms actualRegularWholeGraph_exists_reference_compact_difference
end KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
end
