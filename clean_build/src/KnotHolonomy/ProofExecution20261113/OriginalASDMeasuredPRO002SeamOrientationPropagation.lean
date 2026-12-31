import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SeamOrientationPropagation

/-- A nonzero continuous physical orientation evaluation cannot change sign
on a connected time domain. The initial sign is retained exactly. -/
theorem positive_nonzero_continuous_evaluation_stays_positive
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (hne : ∀ x, f x ≠ 0)
    (x₀ : X) (h₀ : 0 < f x₀) : ∀ x, 0 < f x := by
  intro x
  by_contra h
  have hx : f x ≤ 0 := le_of_not_gt h
  have hz : (0 : ℝ) ∈ Set.range f :=
    (isPreconnected_range hf).ordConnected.out ⟨x,rfl⟩ ⟨x₀,rfl⟩ ⟨hx,h₀.le⟩
  obtain ⟨z,hz⟩ := hz
  exact hne z hz

/-- The original seam time includes all positive end time and a negative
core interval. Its actual underlying set is one connected open half-line. -/
theorem original_seam_time_is_one_connected_interval
    {K : Representative} (disk : ImmersedDisk K) :
    IsPreconnected (Completion.SeamTime disk : Set ℝ) := by
  change IsPreconnected (Set.Ioi (-ImmersedCobordism.globalCollarWidth disk))
  exact isPreconnected_Ioi

/-- This propagates a supplied actual core evaluation along the same seam.
The geometric nonvanishing and the signed core evaluation must still be
proved for the actual seam derivative before this lemma fixes endTimeSign. -/
theorem same_actual_seam_keeps_its_given_core_orientation_sign
    {K : Representative} (disk : ImmersedDisk K)
    (f : ↥(Completion.SeamTime disk) → ℝ) (hf : Continuous f)
    (hne : ∀ t, f t ≠ 0)
    (t₀ : ↥(Completion.SeamTime disk)) (sigma : ℝ)
    (hSigma : sigma = 1 ∨ sigma = -1) (hSeed : 0 < sigma * f t₀) :
    ∀ t, (if 0 < f t then (1 : ℝ) else -1) = sigma := by
  letI : PreconnectedSpace ↥(Completion.SeamTime disk) :=
    isPreconnected_iff_preconnectedSpace.mp (original_seam_time_is_one_connected_interval disk)
  rcases hSigma with rfl | rfl
  · have h₀ : 0 < f t₀ := by simpa only [one_mul] using hSeed
    have hPos := positive_nonzero_continuous_evaluation_stays_positive f hf hne t₀ h₀
    intro t
    simp only [ite_eq_left (hPos t)]
  · have h₀ : 0 < -f t₀ := by simpa only [neg_one_mul] using hSeed
    have hPos := positive_nonzero_continuous_evaluation_stays_positive
      (fun t => -f t) hf.neg (fun t => neg_ne_zero.mpr (hne t)) t₀ h₀
    intro t
    have hNeg : f t < 0 := neg_pos.mp (hPos t)
    simp only [ite_eq_right (not_lt.mpr hNeg.le)]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SeamOrientationPropagation
