import KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
import KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality

/-!
Every SAME original smooth orbifold tensor supported in an actual ambient
compact set has all finite original jet norms and gives a genuine original
OrbifoldCore element. The deleted compact complement is not asserted compact.
Vector measurability is supplied independently by the actual original metric.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable {p : ℕ} (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
      CovariantSobolev.SmoothTensor AdjointModel T)

def compactTensorJet (j : ℕ) : CovariantTensor S.bundle (CovariantSobolev.tensorRank p j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val

theorem compactTensorJet_smooth (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    CovariantSobolev.SmoothTensor AdjointModel (compactTensorJet S T hT j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property

include hS in
theorem compactTensorJet_orbifold (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T) (j : ℕ) :
    OrbifoldSmoothTensor S.bundle S.atlas (CovariantSobolev.tensorRank p j)
      (compactTensorJet S T hT j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSmoothTensorJet_orbifold S hS p T hT hOrb j

theorem compactTensorJet_zero_outside (L : Set (Completion.Ambient d)) (hL : IsClosed L)
    (hzero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ L → T q = 0)
    (j : ℕ) (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ L) :
    compactTensorJet S T hT j q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeSmoothTensorJet_zero_on_open AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis S.nativeAdjoint.property.1 T hT
    {x : ASDGeometry.Complement S.completion | x.val ∉ L}
    (hL.isOpen_compl.preimage continuous_subtype_val) hzero j q hq

include hS in
theorem compactTensorJet_scalarEnergy_integrable
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (L : Set (Completion.Ambient d)) (hL : IsCompact L)
    (hzero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ L → T q = 0)
    (j : ℕ) :
    Integrable (actualOrbifoldTensorScalarEnergy S (compactTensorJet S T hT j)) S.measure := by
  letI := S.completion.ambientT2
  have hi := actualOrbifoldTensorScalarEnergy_integrableOn_ambient_compact S hS
    (compactTensorJet S T hT j) (compactTensorJet_orbifold S hS T hT hOrb j)
    L hL (compactTensorJet_smooth S T hT j)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro q hq
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hz := compactTensorJet_zero_outside S T hT L hL.isClosed hzero j q hq
  change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (compactTensorJet S T hT j) q‖^2 = 0
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
  rw [KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq]
  simp [hz]

include hS hT in
theorem compactTensor_weightedJet_memLp
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (L : Set (Completion.Ambient d)) (hL : IsCompact L)
    (hzero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ L → T q = 0)
    (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T j) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := rawAdjoint_unweightedJet_measurable S p T hT j
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have heq : KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T j =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (compactTensorJet S T hT j) :=
    (nativeSmoothTensorJet_weighted_eq AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT (fun _ => 1) j).symm
  rw [heq]
  exact compactTensorJet_scalarEnergy_integrable S hS T hT hOrb L hL hzero j

def compactOriginalOrbifoldCore
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (L : Set (Completion.Ambient d)) (hL : IsCompact L)
    (hzero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ L → T q = 0) (k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ⟨⟨T,hT,fun j => compactTensor_weightedJet_memLp S hS T hT hOrb L hL hzero j.val⟩,hOrb⟩

#print axioms compactTensorJet_zero_outside
#print axioms compactTensor_weightedJet_memLp
#print axioms compactOriginalOrbifoldCore
end KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldCore
