import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap
import KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
import KnotHolonomy.ContractRevision20261021.BracketGraphTerm

/-! SOURCE ONLY. Identify the actual lower-order multiplier with the
original nativeLogTensor, then restrict the same input's actual jets to
the required output order. One bounded map supplies the same unweighted
and rescaled physical output. This supplies the logarithmic term only;
the derivative, rough-background bracket, trace, self-dual projection,
actual closed graph, Fredholmness and index comparison remain separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogGraphTerm
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualWeightLogTensorRegularity ActualWeightLogTensorCoreAlgebra
open ActualWeightLogTensorLinearMap SobolevOrderRestriction
open SobolevOrderRestrictionLinearMap FaithfulCompletion BracketGraphTerm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeightLogTensorProduct_eq_nativeLogTensor
    (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogTensorProduct S hphi b = nativeLogTensor S.bundle phi b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,actualWeightLogTensorProduct_apply,nativeLogTensor_apply,
    regularEndRescaling_logarithmicDerivative S.bundle S.atlas hphi]
  congr 1
  apply congrArg (b q)
  funext i
  fin_cases i
  rfl

variable (hS : S.GeometryConditions)

theorem actualWeightLog_nativeTerm (low high : ℕ) (h : low ≤ high) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ L : FaithfulCompletion.OriginalTensorSobolevModule S 1 high →L[ℝ]
        FaithfulCompletion.OriginalTensorSobolevModule S 2 low,
      (∀ (v : FaithfulCompletion.OriginalTensorSobolevModule S 1 high)
        (b : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 high (fun _ => 1) v b →
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 low (fun _ => 1) (L v)
          (nativeLogTensor S.bundle phi b) ∧
        KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 low phi (L v)
          (fun q => phi q • nativeLogTensor S.bundle phi b q)) ∧
      ∀ v, ‖L v‖ ≤
        ((actualWeightLogTensorBound S hphi hS low).toReal * (low+1 : ℝ)) * ‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let R := sobolevOrderRestrictionLinearMap S 1 low high h
  let L := (actualWeightLogTensorMap S hphi hS low).comp R
  refine ⟨L,?_,?_⟩
  · intro v b hb
    have hr := (sobolevOrderRestrictionLinearMap_physical_iff S 1 low high h
      v (fun _ => 1) b).mpr hb
    have hp := actualWeightLogTensorMap_physical S hphi hS low (R v) b hr
    rw [actualWeightLogTensorProduct_eq_nativeLogTensor] at hp
    exact ⟨hp,originalPhysical_rescale S 2 low phi (L v)
      (nativeLogTensor S.bundle phi b) hp⟩
  · intro v
    calc
      ‖L v‖ ≤ (actualWeightLogTensorBound S hphi hS low).toReal * ‖R v‖ :=
        actualWeightLogTensorMap_bound S hphi hS low (R v)
      _ ≤ (actualWeightLogTensorBound S hphi hS low).toReal * ((low+1 : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (sobolevOrderRestriction_norm_bound S 1 low high h v)
          ENNReal.toReal_nonneg
      _ = _ := by rw [mul_assoc]

#print axioms actualWeightLogTensorProduct_eq_nativeLogTensor
#print axioms actualWeightLog_nativeTerm
end KnotHolonomy.ContractRevision20261021.ActualWeightLogGraphTerm
