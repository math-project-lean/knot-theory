import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import Mathlib.Topology.Algebra.InfiniteSum.Module

section
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Pro002V004.OriginalEndNativeHigherLinearPatchSum
universe u

/-- Genuine native returns on translated end strips sum inside the same
original completed Sobolev domain. Their original linear strip partition gives
exactly the retained end cutoff squared on the unchanged solution's zero
slot. The coefficients may be the literal original χ² bₙ partition; no square-root cutoff is selected. The bounded-overlap native closure is the fixed parent theorem. -/
theorem same_actual_linear_strip_partition_returns_the_original_retained_solution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k ell : ℕ)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 ell)
      (chi : P → ℝ) (theta : ℕ → P → ℝ),
      (∀ q, HasSum (fun n => theta n q) (chi q ^ 2)) →
    ∀ (patch : ℕ → Set P), (∀ n, MeasurableSet (patch n)) →
    ∀ (overlap : ℕ),
      (∀ (q : P) (indices : Finset ℕ), (∀ n ∈ indices, q ∈ patch n) →
        indices.card ≤ overlap) →
    ∀ pieces : ℕ → ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      (∀ (n : ℕ) (j : Fin (k+1)), ∀ᵐ q ∂S.measure, q ∉ patch n →
        (pieces n : ASDDomains.JetSpace S.measure 1 k) j q = 0) →
      (Summable fun n => ‖(pieces n : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2) →
      (∀ n, (fun q => (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => theta n q • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      ‖(high : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2 ≤ (overlap : ℝ) * ∑' n, ‖(pieces n : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2 ∧
      (fun q => (high : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k ell old chi theta hSquare patch hMeas overlap hOverlap
    pieces hSupport hSummable hZero
  let Z := originalNativeSobolevSubmodule S 1 k
  have hZ : (Z : Set (ASDDomains.JetSpace S.measure 1 k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let nativePieces : ℕ → Z := fun n => ⟨(pieces n).val,by
    change (pieces n).val ∈ (Z : Set (ASDDomains.JetSpace S.measure 1 k))
    rw [hZ]
    exact (pieces n).property⟩
  obtain ⟨_hFinite,total,_hSum,hBound,hReads⟩ :=
    OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor
        S hGeom 1 k Z hZ patch hMeas overlap hOverlap nativePieces hSupport hSummable
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨total.val,by
    have ht : total.val ∈ (Z : Set (ASDDomains.JetSpace S.measure 1 k)) := total.property
    rw [hZ] at ht
    exact ht⟩
  refine ⟨high,hBound,?_⟩
  have hAll : ∀ᵐ q ∂S.measure, ∀ n,
      (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q =
        theta n q • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
    ae_all_iff.mpr hZero
  filter_upwards [hReads (0 : Fin (k+1)),hAll] with q hRead hAll
  calc
    (high : ASDDomains.JetSpace S.measure 1 k) 0 q =
        ∑' n, (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q := hRead
    _ = ∑' n, theta n q • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
      tsum_congr hAll
    _ = chi q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
      ((hSquare q).smul_const ((old : ASDDomains.JetSpace S.measure 1 ell) 0 q)).tsum_eq

end Pro002V004.OriginalEndNativeHigherLinearPatchSum
end

end -- isolated original source unit
