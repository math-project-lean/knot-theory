import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetNorm
import KnotHolonomy.ContractRevision20261021.ActualHodgeOrbifoldTensor
import KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
import KnotHolonomy.ContractRevision20261021.ASDDomains

/-!
SOURCE ONLY. The SAME actual alternating two-form is sent by the original
Hodge operator to the genuine NEW finite-order orbifold core. Smoothness of
the physical image and of its actual full-source lifts are derived first.
Both NEW jet coefficient functions are independently measurable. Only then
is their pointwise norm equality used to compare their NEW eLpNorm values.

The final constructor starts with one existing core element and an exact
identification of its tensor with the given actual two-form. It returns the
literal Hodge image of that form, with the same metric, reference connection,
order, measure, atlas and unit core weight. No old-vector MemLp, reverse
density, output-smoothness assumption, or arbitrary two-tensor extension is
introduced. All preceding new Hodge modules still require native validation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetNorm
open KnotHolonomy.ContractRevision20261021.ActualHodgeOrbifoldTensor
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The output NEW vector is measurable because the SAME physical Hodge
image is smooth. No scalar norm comparison is used to obtain measurability. -/
theorem actualHodge_unweightedJet_measurable (F : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hF : CovariantSobolev.SmoothTensor AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ),
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric
          x (F x)).toContinuousMultilinearMap) j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hF j
  exact rawAdjoint_unweightedJet_measurable S 2 _
    (actualHodge_smoothTensor S.bundle S.adjoint ASDDomains.coefficientBasis
      S.metricData.metric F hF) j

/-- Both sides are the NEW coefficient functions with their own derived
AE measurability. This does not compare either one with an old vector. -/
theorem actualHodge_unweightedJet_eLpNorm (F : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hF : CovariantSobolev.SmoothTensor AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ) (p : ℝ≥0∞),
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric
          x (F x)).toContinuousMultilinearMap) j) p S.measure =
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (F x).toContinuousMultilinearMap) j) p S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hF j p
  exact eLpNorm_congr_norm_ae
    (actualHodge_unweightedJet_measurable S F hF j).aestronglyMeasurable
    (rawAdjoint_unweightedJet_measurable S 2
      (fun x => (F x).toContinuousMultilinearMap) hF j).aestronglyMeasurable
    (Filter.Eventually.of_forall
      (actualHodge_weightedJet_norm S.bundle S.adjoint ASDDomains.coefficientBasis
        S.metricData.metric S.reference S.nativeAdjoint F hF (fun _ => 1) j))

theorem actualHodge_unweightedJet_memLp_iff (F : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hF : CovariantSobolev.SmoothTensor AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ) (p : ℝ≥0∞),
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric
          x (F x)).toContinuousMultilinearMap) j) p S.measure ↔
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (F x).toContinuousMultilinearMap) j) p S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hF j p
  unfold MemLp
  rw [actualHodge_unweightedJet_eLpNorm S F hF j p]

/-- The literal Hodge image of an actual alternating two-form represented
by one given NEW core element. Only the original Raw geometry is used for
the full-source coefficient formula and its deck law. -/
def actualHodgeCore (hS : S.GeometryConditions) (F : ASDClosedGraph.TwoForm S.bundle)
    (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k)
    (ha : a.val.val = fun x => (F x).toContinuousMultilinearMap) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hF : CovariantSobolev.SmoothTensor AdjointModel
      (fun x => (F x).toContinuousMultilinearMap) := by
    rw [← ha]
    exact a.val.property.1
  have hOrb : OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun x => (F x).toContinuousMultilinearMap) := by
    rw [← ha]
    exact a.property
  refine ⟨⟨(fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric
    x (F x)).toContinuousMultilinearMap),
    actualHodge_smoothTensor S.bundle S.adjoint ASDDomains.coefficientBasis
      S.metricData.metric F hF, ?_⟩, actualHodge_orbifoldTensor S hS F hOrb⟩
  intro j
  apply (actualHodge_unweightedJet_memLp_iff S F hF j.val 2).mpr
  rw [← ha]
  exact a.val.property.2 j

/-- The constructor retains the exact physical Hodge image as its tensor. -/
theorem actualHodgeCore_value (hS : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k)
    (ha : a.val.val = fun x => (F x).toContinuousMultilinearMap) :
    (actualHodgeCore S hS F k a ha).val.val =
      (fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric
        x (F x)).toContinuousMultilinearMap) := rfl

#print axioms actualHodge_unweightedJet_measurable
#print axioms actualHodge_unweightedJet_eLpNorm
#print axioms actualHodge_unweightedJet_memLp_iff
#print axioms actualHodgeCore
#print axioms actualHodgeCore_value
end KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAdmission
