import KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
import KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
import KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarMap
import KnotHolonomy.ContractRevision20261021.ActualNativeClosedGraphUniqueness
import KnotHolonomy.ContractRevision20261021.BoundedGraphRealization

/-!
Actual full-domain realization of the ORIGINAL Regular-weight deformation
graph. The same first-tensor output supplies its metric trace and its genuine
self-dual exterior component. Whole-jet bounds and exact target membership
are constructed here, rather than assumed. The original rough background,
physical variation, and graph closure are retained.

This theorem does NOT assert Fredholmness, its first index formula, or the
uniform N/epsilon contract. Those remain subsequent analytic obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261021.ScalarTarget
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.ContractRevision20261021.ActualConjugatedScalarAction
open KnotHolonomy.ContractRevision20261021.ActualNativeClosedGraphUniqueness
open KnotHolonomy.ContractRevision20261021.BoundedGraphRealization
open KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

local instance actualRegularGraphMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hphi in
theorem actualConjugatedExterior_represents
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.ExteriorDerivativeRepresents
      S.bundle S.adjoint S.metricData.metric S.measure S.reference S.nativeAdjoint a
      (fun q => S.weight q • b q)
      (fun q => S.weight q • nativeTensorExteriorOutput S.bundle
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b hb S.weight) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  apply Eventually.of_forall
  intro q X Y s
  change ASDAdjoint.AdjointFiber.toEnd _
    (S.weight q • antisymmetricDerivative (S.bundle.Fiber q)
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b hb S.weight q) ![X,Y]) s = _
  rw [nativeAdjointToEnd_smul_apply,
    nativeConjugatedFirstTensor_exterior_represents S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint S.atlas a b hb hphi,
    smul_smul, mul_inv_cancel₀ (hphi.1.2.1 q).1.ne', one_smul]

include hS hphi in
/-- Actual outputs and a bound in the ORIGINAL scalar-plus-self-dual norm.
The constants are selected before the rough background and its representative. -/
theorem actualRegular_core_outputs_bound :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
            S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint S.order,
          ∃ y : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace
              S.measure S.order,
            (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
              S.atlas S.metricData.metric S.measure S.reference.val.val
              S.nativeAdjoint 1 S.order b, y) ∈
              KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
                S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                S.reference S.nativeAdjoint S.order S.weight a ∧
            ‖y‖ ≤ (C0 + C1 * ‖u.val‖) *
              ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
                S.atlas S.metricData.metric S.measure S.reference.val.val
                S.nativeAdjoint 1 S.order b‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C0, C1, hC0, hC1, hL⟩ := actualConjugatedFirstTensor_boundedMap S hS hphi
  let CE : ℝ := 1 + (((S.order - 1) + 1 : ℕ) : ℝ)
  let CH : ℝ := CE / 2
  let CT : ℝ := (((S.order - 1) + 1 : ℕ) : ℝ) * 2
  let D : ℝ := CT + CH * CE
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  have hCH : 0 ≤ CH := by dsimp [CH]; positivity
  have hCT : 0 ≤ CT := by dsimp [CT]; positivity
  have hD : 0 ≤ D := add_nonneg hCT (mul_nonneg hCH hCE)
  refine ⟨D * C0, D * C1, mul_nonneg hD hC0, mul_nonneg hD hC1, ?_⟩
  intro u a ha
  obtain ⟨L, hphysical, hnorm⟩ := hL u a ha
  intro b
  let v : OriginalTensorSobolevModule S 1 S.order :=
    KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 S.order b
  let T := nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight
  let F0 := nativeTensorExteriorOutput S.bundle T
  let u0 := originalSobolevTraceMap S hS 0 (S.order - 1) (L v)
  let R0 := nativeTensorTraceLast S.metricData.metric T
  have hu0 := originalSobolevTraceMap_physical S hS 0 (S.order - 1)
    (L v) T ((hphysical b).1)
  obtain ⟨e, he, henorm⟩ := actualSobolevExterior_exists_twoForm_bound
    S (S.order - 1) (L v) T ((hphysical b).1)
  let p := actualSelfDualCompletion S hS (S.order - 1) e
  let u2 := twoFormSobolevOriginal S (S.order - 1) p
  let R2 : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (KnotHolonomy.FullContracts20261013.ASDClosedGraph.selfDualPart
      S.bundle S.metricData.metric F0 q).toContinuousMultilinearMap
  have hu2 := actualSelfDualCompletion_physical S hS (S.order - 1) e F0 he
  let y := WithLp.toLp 2 (u0.val, u2.val)
  have hydec : y =
      WithLp.toLp 2 (u0.val, (0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
        S.measure 2 (S.order - 1))) +
      WithLp.toLp 2 ((0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
        S.measure 0 (S.order - 1)), u2.val) := by
    apply WithLp.ofLp_injective 2
    simp only [y, WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
  have htarget : y ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order := by
    rw [hydec]
    exact (revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).add_mem
        (originalScalar_in_target S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint S.order u0)
        (actualSelfDualCompletion_in_target S hS S.order e)
  refine ⟨y, ?_, ?_⟩
  · refine ⟨b, u0, u2, (fun q => S.weight q • R0 q),
      (fun q => S.weight q • R2 q), (fun q => S.weight q • F0 q),
      rfl, rfl, htarget,
      originalPhysical_rescale S 0 (S.order - 1) S.weight u0 R0 hu0,
      originalPhysical_rescale S 2 (S.order - 1) S.weight u2 R2 hu2,
      actualConjugatedExterior_represents S hphi a b.val.val b.val.property.1, ?_, ?_⟩
    · exact Eventually.of_forall (fun q s =>
        actualConjugatedScalar_rescaled_action S hphi a b.val.val b.val.property.1 q s)
    · apply Eventually.of_forall
      intro q
      rw [nativeSelfDualPart_scalar]
      exact (ContinuousAlternatingMap.toContinuousMultilinearMap_smul _ _).symm
  · have henorm' : ‖e‖ ≤ CE * ‖L v‖ := by
      have ht := ENNReal.toReal_mono (by finiteness) henorm
      change ‖e.val‖ ≤ CE * ‖(L v).val‖
      have hCEreal : (1 + (((S.order - 1) + 1 : ℕ) : ℝ≥0∞)).toReal = CE := by
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one,
          ENNReal.toReal_natCast]
      simpa only [ENNReal.toReal_mul, hCEreal, toReal_enorm] using ht
    have hp : ‖u2.val‖ ≤ (CH * CE) * ‖L v‖ := by
      calc
        _ ≤ CH * ‖e‖ := actualSelfDualCompletion_norm_bound S hS (S.order - 1) e
        _ ≤ CH * (CE * ‖L v‖) := mul_le_mul_of_nonneg_left henorm' hCH
        _ = _ := by ring
    have htrace : ‖u0.val‖ ≤ CT * ‖L v‖ :=
      originalSobolevTraceMap_norm_bound S hS 0 (S.order - 1) (L v)
    calc
      ‖y‖ ≤ ‖u0.val‖ + ‖u2.val‖ := by
        rw [hydec]
        exact (norm_add_le _ _).trans_eq (by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd])
      _ ≤ CT * ‖L v‖ + (CH * CE) * ‖L v‖ := add_le_add htrace hp
      _ = D * ‖L v‖ := by dsimp [D]; ring
      _ ≤ D * ((C0 + C1 * ‖u.val‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hnorm v) hD
      _ = (D * C0 + D * C1 * ‖u.val‖) *
          ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
            S.atlas S.metricData.metric S.measure S.reference.val.val
            S.nativeAdjoint 1 S.order b‖ := by change _ = _ * ‖v‖; ring

include hS hphi in
/-- Full-domain bounded realization is now a conclusion of the original
geometry, admitted Regular weight, and original background membership.
The quantified output is the ENTIRE canonical graph closure. -/
theorem actualRegular_wholeGraph_realizes :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∃ L : revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint S.order →L[ℝ]
            revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order,
          KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes
            S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint S.order S.weight a
            (revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order)
            (revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order) L ∧
          ∀ x, ‖L x‖ ≤ (C0 + C1 * ‖u.val‖) * ‖x‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C0, C1, hC0, hC1, hout⟩ := actualRegular_core_outputs_bound S hS hphi
  refine ⟨C0, C1, hC0, hC1, ?_⟩
  intro u a ha
  have hB : 0 ≤ C0 + C1 * ‖u.val‖ := add_nonneg hC0 (mul_nonneg hC1 (norm_nonneg _))
  apply revisedNativeRealizes_of_actual_core_outputs_and_bound
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
    S.order S.weight hphi.1.1 a (C0 + C1 * ‖u.val‖) hB
  · intro z hz
    have hz' := hz
    obtain ⟨b, _, _, _, _, _, hinput, _⟩ := hz
    obtain ⟨y, hy, hybound⟩ := hout u a ha b
    have hy_eq : z.2 = y := originalNativeClosedGraph_output_unique
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
      hS.volume S.order (by have hm := hS.order_admissible; omega) hphi a
      (subset_closure hz') (subset_closure hy) hinput
    rw [hy_eq, hinput]
    exact hybound
  · intro b
    obtain ⟨y, hy, _⟩ := hout u a ha b
    exact ⟨y, hy⟩

#print axioms actualConjugatedExterior_represents
#print axioms actualRegular_core_outputs_bound
#print axioms actualRegular_wholeGraph_realizes

end KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
