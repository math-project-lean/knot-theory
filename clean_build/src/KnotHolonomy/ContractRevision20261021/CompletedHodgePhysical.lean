import KnotHolonomy.ContractRevision20261021.CompletedHodge
import KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientLimit

/-!
SOURCE ONLY. The completed map on the literal alternating-core closure
has the Hodge image of the SAME physical form as its NEW zeroth-jet
representative. One whole-core sequence is used for both input and output.

The given physical realization is an identification of this particular
form with the input class, not a new Raw input or a reverse-density
assumption. The Hodge-image coefficient's MemLp is derived from the output
Lp class after the almost-everywhere identity. Arbitrary rank-two tensors,
existence of an alternating representative for every class, self-dual
target identification and the complete operator contract are separate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedHodgePhysical
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.ContractRevision20261021.CompletedHodge
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientLimit
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance completedHodgePhysicalMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The physical form in each actual core pair has exactly the same NEW
zeroth coefficients as that core's tensor. The full sequence is retained. -/
theorem twoFormCore_coefficient_tendsto (k : ℕ) (a : ℕ → TwoFormCore S k)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 v)) :
    Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => ((a n).form q).toContinuousMultilinearMap) -
        (show ASDGeometry.Complement S.completion → EuclideanSpace ℝ
          ((Fin 2 → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
          from v 0)) 2 S.measure)
      atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 2 k
    (fun n => (a n).core) v ha 0
  apply h.congr
  intro n
  have hc := nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (a n).core.val.val
  have he := congrArg
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric) (a n).tensor_eq
  exact congrArg (fun w : ASDGeometry.Complement S.completion → EuclideanSpace ℝ
      ((Fin 2 → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) =>
        eLpNorm (w - (show ASDGeometry.Complement S.completion → EuclideanSpace ℝ
          ((Fin 2 → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
          from v 0)) 2 S.measure) (hc.trans he)

/-- The SAME physical F supplies the representative of the completed
Hodge output. No independent representative is selected for the output. -/
theorem completedHodge_physicalRealization (k : ℕ) (u : TwoFormSobolev S k)
    (F : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm S.bundle)
    (hF : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1) (twoFormSobolevOriginal S k u)
      (fun q => (F q).toContinuousMultilinearMap)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1)
      (twoFormSobolevOriginal S k (completedHodge S hS k u))
      (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let a := chosenTwoFormCoreSequence S k u
  have ha := chosenTwoFormCoreSequence_tendsto S k u
  have hinput := twoFormCore_coefficient_tendsto S k a u.val ha
  have hFcoeff : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (F q).toContinuousMultilinearMap) =ᵐ[S.measure]
      (fun q => (u.val 0) q) := by
    simpa only [KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization,
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet,
      twoFormSobolevOriginal, nativeTensorCoefficient, one_smul] using hF
  have haPhysical : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun q => ((a n).form q).toContinuousMultilinearMap) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun q => (F q).toContinuousMultilinearMap)) 2 S.measure)
      atTop (𝓝 0) := by
    apply hinput.congr
    intro n
    apply eLpNorm_congr_ae
    exact Filter.EventuallyEq.rfl.sub hFcoeff.symm
  have houtput := twoFormCore_coefficient_tendsto S k
    (fun n => hodgeTwoFormCore S hS k (a n)) (completedHodge S hS k u).val
    (completedHodge_of_core_sequence S hS k u a ha)
  have hphysical := actualHodge_coefficients_ae_of_L2_limits
    S.bundle S.adjoint S.metricData.metric S.measure (fun n => (a n).form) F
    (fun q => ((completedHodge S hS k u).val 0) q) haPhysical
    (by simpa only [hodgeTwoFormCore_form] using houtput)
  simpa only [KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization,
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet,
    twoFormSobolevOriginal, nativeTensorCoefficient, one_smul] using hphysical

include hS in
/-- Output measurability and finite L2 norm are obtained from the actual
NEW output Lp class, after its equality with the literal Hodge image. -/
theorem completedHodge_physical_coefficients_memLp (k : ℕ) (u : TwoFormSobolev S k)
    (F : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm S.bundle)
    (hF : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1) (twoFormSobolevOriginal S k u)
      (fun q => (F q).toContinuousMultilinearMap)) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)).toContinuousMultilinearMap)) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := completedHodge_physicalRealization S hS k u F hF
  have heq : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)).toContinuousMultilinearMap) =ᵐ[S.measure]
      (fun q => ((completedHodge S hS k u).val 0) q) := by
    simpa only [KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization,
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet,
      twoFormSobolevOriginal, nativeTensorCoefficient, one_smul] using h
  exact (memLp_congr_ae heq).2 (Lp.memLp ((completedHodge S hS k u).val 0))

#print axioms twoFormCore_coefficient_tendsto
#print axioms completedHodge_physicalRealization
#print axioms completedHodge_physical_coefficients_memLp
end KnotHolonomy.ContractRevision20261021.CompletedHodgePhysical
