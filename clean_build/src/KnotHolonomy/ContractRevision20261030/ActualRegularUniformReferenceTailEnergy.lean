import KnotHolonomy.ContractRevision20261030.ActualRegularUniformTailAbsorption

set_option synthInstance.maxHeartbeats 1000000

/-! The first reference end estimate on the SAME original InputCore.
The background is literally zero; no assertion that zero is an original
nonlinear Solution is needed. The previously selected geometry epsilon
and the delta-dependent positive energy constants precede every admitted
Regular profile. The original physical scalar/selfdual output is retained.

SOURCE_ONLY pending kernel verification. This is an L2 end estimate;
the original-order global Peetre estimate and the physical cokernel link
remain separate. The derivative error is still explicit and is supported
in a compact time sublevel, not in a single moving unit slab.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualRegularUniformReferenceTailEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRows ActualOriginalCorePhysicalOutput
open ActualRegularUniformPhysicalTailEnergy ActualRegularUniformTailAbsorption
open TimeTailCutoffGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualReference_mixedCommutator_eq_zero (b : CovariantTensor S.bundle 1) :
    nativeMixedCommutatorTensor S.bundle (fun _ => 0) b = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,nativeMixedCommutatorTensor_apply]
  change commutatorContinuous (S.bundle.Fiber q) 0 (b q ![v 1]) = 0
  rw [map_zero,ContinuousLinearMap.zero_apply]

include hS in
theorem actualReference_physicalRows_zero_tail (z0 : Circle) (side : Bool)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S (0 : CovariantTensor S.bundle 2) z0 side p = 0 := by
  let v := actualEndTensorPhysicalRows S (0 : CovariantTensor S.bundle 2) z0 side p
  have h : v = v+v := by
    simpa only [add_zero] using actualEndTensorPhysicalRows_add S hS
      (0 : CovariantTensor S.bundle 2) 0 z0 side p ht
  exact add_left_cancel (h.symm.trans (add_zero v).symm)

include hS in
theorem actualReference_forcingHilbert_eq_output_tail
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val) :
    actualOriginalCorePhysicalForcingHilbert S b (fun _ => 0) z0 side t =
      actualOriginalCorePhysicalOutputHilbert S b (fun _ => 0) z0 side t := by
  classical
  have he : (fun x => actualOriginalCorePhysicalForcing S b (fun _ => 0) z0 side (x,t)) =
      (fun x => actualOriginalCorePhysicalRows S b (fun _ => 0) z0 side (x,t)) := by
    funext x
    change actualOriginalCorePhysicalRows S b (fun _ => 0) z0 side (x,t) -
      actualEndTensorPhysicalRows S
        (nativeMixedCommutatorTensor S.bundle (fun _ => 0) b.val.val) z0 side (x,t) = _
    rw [actualReference_mixedCommutator_eq_zero S,
      actualReference_physicalRows_zero_tail S hS z0 side (x,t) ht,sub_zero]
  unfold actualOriginalCorePhysicalForcingHilbert actualOriginalCorePhysicalOutputHilbert
    productL2Slice
  rw [he]

include hS in
theorem actualReference_tailForcing_eq_tailOutput
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) (R : ℕ) :
    (fun t : Completion.PositiveTime => timeTailCutoff R t.val •
      actualOriginalCorePhysicalForcingHilbert S b (fun _ => 0) z0 side t) =
    (fun t : Completion.PositiveTime => timeTailCutoff R t.val •
      actualOriginalCorePhysicalOutputHilbert S b (fun _ => 0) z0 side t) := by
  funext t
  by_cases ht : 1 < t.val
  · rw [actualReference_forcingHilbert_eq_output_tail S hS b z0 side t ht]
  · have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
    have hcut : timeTailCutoff R t.val = 0 :=
      timeTailCutoff_eq_zero R t.val (by have h := le_of_not_gt ht; linarith)
    rw [hcut,zero_smul,zero_smul]

include hS in
/-- One epsilon for the first reference, before delta and all Regular
profiles. R remains arbitrary; R=0 already suffices for a fixed compact
middle error. No Solution or background-representative premise occurs. -/
theorem exists_actualRegularUniformReferenceTailEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference S.nativeAdjoint S.order)
            (side : Bool) (anchor : physicalEndOpen S.completion side) (R : ℕ),
            c side * (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationHilbert S S.order b z0 side t)
              2 nativeEndTailTimeMeasure).toReal ≤
            (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualOriginalCorePhysicalOutputHilbert
                (withWeight S delta phi) b (fun _ => 0) z0 side t)
              2 nativeEndTailTimeMeasure).toReal +
            (eLpNorm (fun t : Completion.PositiveTime =>
              deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S S.order b z0 side t)
              2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨epsilon,hepsilon,hbase⟩ := exists_actualRegularUniformOriginalCoreTailEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,henergy⟩ := hbase delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi b side anchor R
  have h := henergy phi hphi b (fun _ => 0) side anchor R
  have he := actualReference_tailForcing_eq_tailOutput (withWeight S delta phi)
    (actualGeometryConditions_withWeight S hS delta phi) b z0 side R
  have hn := congrArg (fun f => (eLpNorm f 2 nativeEndTailTimeMeasure).toReal) he
  exact h.trans (add_le_add (le_of_eq hn) le_rfl)

#print axioms actualReference_mixedCommutator_eq_zero
#print axioms actualReference_physicalRows_zero_tail
#print axioms actualReference_forcingHilbert_eq_output_tail
#print axioms actualReference_tailForcing_eq_tailOutput
#print axioms exists_actualRegularUniformReferenceTailEnergy
end KnotHolonomy.ContractRevision20261030.ActualRegularUniformReferenceTailEnergy
end
