import KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldCore

/-!
Uniform bounds for the SAME original intrinsic tensor norm follow from
actual compact ambient support and original full-cover regularity. A finite
subcover is used; the deleted complement is never asserted compact, and no
global bound or alternate coefficient frame is imposed as a hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- A finite actual ambient cover bounds a locally bounded scalar on the
preimage of an ambient compact set, including approach to the deleted axis. -/
theorem locallyBoundedAlongComplement_compact_bound
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : LocallyBoundedAlongComplement S.completion f)
    (L : Set (Completion.Ambient d)) (hL : IsCompact L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion, q.val ∈ L → f q ≤ B := by
  classical
  choose V b hV hp hbound using hf
  obtain ⟨I,hI⟩ := hL.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  refine ⟨∑ i ∈ I, max (b i) 0,Finset.sum_nonneg (fun i _ => le_max_right _ _),?_⟩
  intro q hq
  obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp (hI hq)
  calc
    f q ≤ b i := hbound i q hqi
    _ ≤ max (b i) 0 := le_max_left _ _
    _ ≤ ∑ i ∈ I, max (b i) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right (b j) 0) hi

variable {p : ℕ} (T : CovariantTensor S.bundle p)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
      CovariantSobolev.SmoothTensor AdjointModel T)

include hS hT in
theorem compactOrbifoldTensor_coefficient_sq_bound
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (L : Set (Completion.Ambient d)) (hL : IsCompact L)
    (hzero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ L → T q = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q‖^2 ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := locallyBoundedAlongComplement_compact_bound S
    (actualOrbifoldTensorScalarEnergy S T)
    (actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement S hS T hOrb hT) L hL
  refine ⟨B,hB,?_⟩
  intro q
  by_cases hq : q.val ∈ L
  · exact hbound q hq
  · have hz := hzero q hq
    change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q‖^2 ≤ B
    rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
    rw [KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq]
    simpa [hz] using hB

#print axioms locallyBoundedAlongComplement_compact_bound
#print axioms compactOrbifoldTensor_coefficient_sq_bound
end KnotHolonomy.ContractRevision20261029.ActualCompactOrbifoldBound
