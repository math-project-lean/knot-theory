import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet
import KnotHolonomy.ContractRevision20261029.ActualAlternationClosure
import KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
import KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows

/-! The SAME original H2 curvature array belongs to the original
alternating core closure. Actual ASD then supplies one sequence of
genuine ASD cores in the full original H2 norm, chosen before any end,
frame, test or slice parameter. No smoothness of the rough curvature is
assumed and no maximal-domain density theorem is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureASDCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualTwoFormJetAlternation
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.ContractRevision20261021.CompletedHodge
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open ActualWeakCurvatureFirstJet ActualAlternationClosure ActualSelfDualTarget

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualTwoForm_halfExterior
    (F : ASDClosedGraph.TwoForm S.bundle) :
    (fun q => (1 / 2 : ℝ) •
      (nativeTensorExteriorOutput S.bundle (fun x => (F x).toContinuousMultilinearMap) q).toContinuousMultilinearMap) =
        fun q => (F q).toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hswap := actualTwoFormTensor_swap S.bundle F
  funext q
  change (1 / 2 : ℝ) • ((F q).toContinuousMultilinearMap -
    nativeTensorReindex (Equiv.swap (0 : Fin 2) 1)
      (fun x => (F x).toContinuousMultilinearMap) q) = (F q).toContinuousMultilinearMap
  rw [hswap]
  change (1 / 2 : ℝ) • ((F q).toContinuousMultilinearMap -
    (-1 : ℝ) • (F q).toContinuousMultilinearMap) = (F q).toContinuousMultilinearMap
  module

/-- Membership is proved for the exact original curvature jet array,
using its actual alternating physical representative and faithfulness. -/
theorem actualCurvatureSobolevTwo_alternating
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (actualCurvatureSobolevTwo S hS hAbelian u).val ∈ twoFormSobolevSubmodule S 2 := by
  let F := actualRegularCurvature S hS u
  let T := fun q => (F q).toContinuousMultilinearMap
  let v := actualCurvatureSobolevTwo S hS hAbelian u
  have hv := actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u
  obtain ⟨w,hw,_⟩ := actualSobolevExterior_exists_twoForm_bound S 2 v T hv
  let w' : TwoFormSobolev S 2 := (1 / 2 : ℝ) • w
  have hhalf := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1) (1 / 2 : ℝ)
    (twoFormSobolevOriginal S 2 w) _ hw
  have hhalf' : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1)
      (twoFormSobolevOriginal S 2 w') T := by
    rw [actualTwoForm_halfExterior S F] at hhalf
    exact hhalf
  have he := originalUnweightedPhysical_injective S hS 2 2
    (twoFormSobolevOriginal S 2 w') v T hhalf' hv
  rw [← congrArg Subtype.val he]
  exact w'.property

/-- The underlying whole array is definitionally the already fixed H2
curvature array, not a new representative or a replacement completion. -/
def actualCurvatureTwoFormSobolev
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) : TwoFormSobolev S 2 :=
  ⟨(actualCurvatureSobolevTwo S hS hAbelian u).val,
    actualCurvatureSobolevTwo_alternating S hS hAbelian u⟩

theorem actualCurvatureTwoFormSobolev_selfDual_zero
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    actualSelfDualCompletion S hS 2 (actualCurvatureTwoFormSobolev S hS hAbelian u) = 0 := by
  let F := actualRegularCurvature S hS u
  let v := actualCurvatureTwoFormSobolev S hS hAbelian u
  have hproj := actualSelfDualCompletion_physical S hS 2 v F
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u)
  have hzero : ∀ᵐ q ∂S.measure,
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap =
        (0 : CovariantTensor S.bundle 2) q := by
    filter_upwards [actualRegularCurvature_asd S hS u] with q hq
    rw [hq]
    rfl
  have hphys := originalPhysical_congr S 2 2 (fun _ => 1)
    (twoFormSobolevOriginal S 2 (actualSelfDualCompletion S hS 2 v)) _ 0 hproj hzero
  have he := originalUnweightedPhysical_injective S hS 2 2
    (twoFormSobolevOriginal S 2 (actualSelfDualCompletion S hS 2 v))
    (revisedSobolevZero S.bundle S.atlas S.adjoint S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2) 0 hphys
    (revisedPhysicalRealization_zero S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 2 (fun _ => 1))
  apply Subtype.ext
  have heval := congrArg (fun x : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 2 => x.val) he
  exact heval

def actualAntiSelfDualCore (k : ℕ) (a : TwoFormCore S k) : TwoFormCore S k :=
  twoFormCoreSub S k a (actualSelfDualCore S hS k a)

theorem actualAntiSelfDualCore_isAntiSelfDual (k : ℕ) (a : TwoFormCore S k)
    (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      ((actualAntiSelfDualCore S hS k a).form q) =
        -((actualAntiSelfDualCore S hS k a).form q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q
    (a.form q + (-1 : ℝ) • ((1 / 2 : ℝ) •
      (a.form q + ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q)))) =
    -(a.form q + (-1 : ℝ) • ((1 / 2 : ℝ) •
      (a.form q + ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q))))
  rw [nativeHodgeAt_add,nativeHodgeAt_smul,nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice]
  module

/-- One full original H2 sequence consists of genuine ASD tensors and
converges to the SAME previously fixed actual curvature element. -/
theorem actualWeakCurvature_exists_same_ASD_core
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ b : ℕ → TwoFormCore S 2,
      (∀ N q, ASDGeometry.hodgeAt S.completion S.metricData.metric q ((b N).form q) =
        -((b N).form q)) ∧
      Tendsto (fun N => twoFormCoreJet S 2 (b N)) atTop
        (𝓝 (actualCurvatureSobolevTwo S hS hAbelian u).val) := by
  let v := actualCurvatureTwoFormSobolev S hS hAbelian u
  obtain ⟨a,ha⟩ := twoFormSobolev_core_sequence S 2 v
  have hh := completedHodge_of_core_sequence S hS 2 v a ha
  have hproj : Tendsto (fun N => twoFormCoreJet S 2 (actualSelfDualCore S hS 2 (a N)))
      atTop (𝓝 (actualSelfDualCompletion S hS 2 v).val) := by
    simp only [actualSelfDualCore_jet]
    exact (ha.add hh).const_smul (1 / 2 : ℝ)
  have hzero : actualSelfDualCompletion S hS 2 v = 0 :=
    actualCurvatureTwoFormSobolev_selfDual_zero S hS hAbelian u
  rw [hzero] at hproj
  refine ⟨fun N => actualAntiSelfDualCore S hS 2 (a N),
    fun N q => actualAntiSelfDualCore_isAntiSelfDual S hS 2 (a N) q,?_⟩
  simpa only [actualAntiSelfDualCore,twoFormCoreJet_sub,Submodule.coe_zero,sub_zero,
    v,actualCurvatureTwoFormSobolev] using ha.sub hproj

#print axioms actualCurvatureSobolevTwo_alternating
#print axioms actualCurvatureTwoFormSobolev_selfDual_zero
#print axioms actualAntiSelfDualCore_isAntiSelfDual
#print axioms actualWeakCurvature_exists_same_ASD_core
end KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureASDCore
end
