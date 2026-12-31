import KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothMetricBoundsEveryNativeTensorByTheSameFourCoordinateDirections
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

open OriginalACompactSmoothMetricBoundsEveryNativeTensorByTheSameFourCoordinateDirections PhysicalTensorReadout
open private frameEnd frameEnd_norm frameEnd_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
set_option maxHeartbeats 1520000000
set_option maxRecDepth 154000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences

universe u

theorem one_actual_uniform_tensor_bound_in_the_regular_and_axis_frames_keeps_the_native_difference_in_all_ranks :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g₀ := S.metricData.metric
    let R := fun (p : ℕ) (t : T p) => globalReadout E H g₀ standardEndBasis t
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∀ (p : ℕ) (K : Set X) (g : X → X →L[ℝ] X →L[ℝ] ℝ),
      IsCompact K → (∀ i j, ContinuousOn (fun z => g z (d i) (d j)) K) →
      (∀ z ∈ K, ∀ v, v ≠ 0 → 0 < g z v v) →
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ (q : P)
        (L : X →L[ℝ] TangentSpace (𝓡 4) q)
        (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, g z v v = g₀.tensor q (L v) (L v)) →
        let frame := fun x : V q => ofOp (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp
            A.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        let read := fun (t : T p) (w : Fin p → Fin 4) =>
          frame (t q (fun i => L (d (w i))))
        ∀ t : T p,
          ‖R p t q‖ ≤ C * ∑ w, ‖read t w‖ ∧
          ∀ u : T p, ‖R p t q - R p u q‖ ≤ C * ∑ w, ‖read t w - read u w‖ := by
  classical
  intro Knot disk ν omega S G E H
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  intro P X V T g₀ R ofOp d p K g hK hg hp
  obtain ⟨C, hC, hbound⟩ :=
    the_actual_positive_gram_coefficients_control_simultaneously_every_tensor_and_frame_even_at_a_regularized_axis.{u}
      p K g hK hg hp
  refine ⟨C, hC, ?_⟩
  intro z hz q L A hmetric frame read t
  have hi : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    have h := hp z hz (x - y) hne
    rw [hmetric, map_sub, hxy, sub_self, map_zero] at h
    simp at h
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hi
  let a : Fin 4 → X := fun i => (hs (physicalONB g₀ q i).val).choose
  have ha (i : Fin 4) : L (a i) = (physicalONB g₀ q i).val :=
    (hs (physicalONB g₀ q i).val).choose_spec
  have hu (i : Fin 4) : g z (a i) (a i) = 1 := by
    rw [hmetric, ha, physicalONB_g, ite_eq_left rfl]
  have hf (x : V q) : frame x = frameEnd A x := (frameEnd_value A x).symm
  have hsingle (s : T p) : ‖R p s q‖ ≤ C * ∑ w, ‖read s w‖ := by
    let U : ContinuousMultilinearMap ℝ (fun _ : Fin p => X) (V q) :=
      (s q).compContinuousLinearMap (fun _ => L)
    have hsq : ‖R p s q‖ ^ 2 = ∑ w : Fin p → Fin 4, ‖U (fun i => a (w i))‖ ^ 2 := by
      have hn := EndTensorBorelReadout.globalReadout_norm_oldCFC E H g₀ standardEndBasis
        standardEndBasis.toBasis s q
      refine (congrArg (fun r : ℝ => r ^ 2) hn).trans ?_
      refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDWeightedGauge.EndFiber E)
        ASDWeightedGauge.EndModel g₀ q standardEndBasis.toBasis (physicalONB g₀ q) (s q)).trans ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      change ‖s q (fun i => (physicalONB g₀ q (w i)).val)‖ ^ 2 =
        ‖s q (fun i => L (a (w i)))‖ ^ 2
      simp only [ha]
    refine (hbound z hz a hu U ‖R p s q‖ hsq).trans_eq ?_
    apply congrArg (fun b : ℝ => C * b)
    refine Finset.sum_congr rfl fun w _ => ?_
    change ‖s q (fun i => L (d (w i)))‖ = ‖frame (s q (fun i => L (d (w i))))‖
    rw [hf, frameEnd_norm]
  refine ⟨hsingle t, ?_⟩
  intro u
  have hR : R p (t - u) q = R p t q - R p u q :=
    congrFun ((EndTensorBorelReadout.globalReadout E H g₀ standardEndBasis).map_sub t u) q
  have hread (w : Fin p → Fin 4) : read (t - u) w = read t w - read u w := by
    let v := fun i => L (d (w i))
    change frame (t q v - u q v) = frame (t q v) - frame (u q v)
    rw [hf, hf, hf, map_sub]
  rw [← hR]
  simpa only [hread] using hsingle (t - u)

end KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences
