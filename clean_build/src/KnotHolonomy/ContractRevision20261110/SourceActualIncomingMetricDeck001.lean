import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialMetric001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeckIsotropy001

/-!
The actual positive incoming deck rotations as diffeomorphisms of the
whole SAME ball, including its fixed plane. The rotation algebra and norm
are the existing literal incomingNormalRotation statements. These maps
are used in the metric average, not a substitute deck representation.

NEW_UNBUILT: same-source kernel build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeck001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingNativeDeck001 SourceActualIncomingNativeDeckIsotropy001

def incomingMetricRotationLinear (c : Circle) : E4 →L[ℝ] E4 where
  toFun := incomingNormalRotation c
  map_add' := by
    intro u v
    simp only [incomingNormalRotation, map_add, mul_add]
    abel
  map_smul' := actualIncomingNormalRotation_smul c
  cont := actualIncomingNormalRotation_continuous c

def incomingMetricRotationIsometry (c : Circle) : E4 ≃ₗᵢ[ℝ] E4 :=
  { toLinearEquiv :=
      { toLinearMap := (incomingMetricRotationLinear c).toLinearMap
        invFun := incomingNormalRotation c⁻¹
        left_inv := fun y => by
          change incomingNormalRotation c⁻¹ (incomingNormalRotation c y) = y
          rw [←actualIncomingNormalRotation_mul, inv_mul_cancel, actualIncomingNormalRotation_one]
        right_inv := fun y => by
          change incomingNormalRotation c (incomingNormalRotation c⁻¹ y) = y
          rw [←actualIncomingNormalRotation_mul, mul_inv_cancel, actualIncomingNormalRotation_one] }
    norm_map' := actualIncomingNormalRotation_norm c }

def incomingMetricBallRotation (c : Circle) :
    Diffeomorph (𝓡 4) (𝓡 4) incomingCapBall incomingCapBall ∞ where
  toEquiv :=
    { toFun y := ⟨incomingMetricRotationIsometry c y.val, by
        change dist (incomingMetricRotationIsometry c y.val) 0 < 1
        rw [dist_zero_right, (incomingMetricRotationIsometry c).norm_map]
        have hy : dist y.val 0 < 1 := y.property
        simpa only [dist_zero_right] using hy⟩
      invFun y := ⟨(incomingMetricRotationIsometry c).symm y.val, by
        change dist ((incomingMetricRotationIsometry c).symm y.val) 0 < 1
        rw [dist_zero_right, (incomingMetricRotationIsometry c).symm.norm_map]
        have hy : dist y.val 0 < 1 := y.property
        simpa only [dist_zero_right] using hy⟩
      left_inv y := Subtype.ext ((incomingMetricRotationIsometry c).symm_apply_apply y.val)
      right_inv y := Subtype.ext ((incomingMetricRotationIsometry c).apply_symm_apply y.val) }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
    exact (incomingMetricRotationIsometry c).toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
    exact (incomingMetricRotationIsometry c).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_subtype_val

theorem incomingMetricBallRotation_value (c : Circle) (y : incomingCapBall) :
    (incomingMetricBallRotation c y).val = incomingNormalRotation c y.val := rfl

theorem incomingMetricBallRotation_norm (c : Circle) (y : incomingCapBall) :
    ‖(incomingMetricBallRotation c y).val‖ = ‖y.val‖ :=
  actualIncomingNormalRotation_norm c y.val

theorem incomingMetricBallRotation_divisor_iff (c : Circle) (y : incomingCapBall) :
    incomingMetricBallRotation c y ∈ incomingCapDivisor ↔ y ∈ incomingCapDivisor := by
  have hc : (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  constructor
  · intro hy
    have h := (incomingNormalCoordinate_zero_iff (incomingMetricBallRotation c y).val).mpr hy
    rw [incomingMetricBallRotation_value, incomingNormalRotation_normal] at h
    exact (incomingNormalCoordinate_zero_iff y.val).mp ((mul_eq_zero.mp h).resolve_left hc)
  · intro hy
    apply (incomingNormalCoordinate_zero_iff (incomingMetricBallRotation c y).val).mp
    rw [incomingMetricBallRotation_value, incomingNormalRotation_normal,
      (incomingNormalCoordinate_zero_iff y.val).mpr hy, mul_zero]

theorem incomingMetricBallRotation_one :
    (incomingMetricBallRotation 1 : incomingCapBall → incomingCapBall) = id := by
  funext y
  apply Subtype.ext
  exact actualIncomingNormalRotation_one y.val

theorem incomingMetricBallRotation_mul (c d : Circle) :
    (incomingMetricBallRotation (c * d) : incomingCapBall → incomingCapBall) =
      incomingMetricBallRotation c ∘ incomingMetricBallRotation d := by
  funext y
  apply Subtype.ext
  exact actualIncomingNormalRotation_mul c d y.val

def incomingMetricDeck (n : ℕ) (k : ℤ) :
    Diffeomorph (𝓡 4) (𝓡 4) incomingCapBall incomingCapBall ∞ :=
  incomingMetricBallRotation (deckCircle n k)

theorem incomingMetricDeck_zero (n : ℕ) :
    (incomingMetricDeck n 0 : incomingCapBall → incomingCapBall) = id := by
  rw [incomingMetricDeck, deckCircle_zero, incomingMetricBallRotation_one]

theorem incomingMetricDeck_add (n : ℕ) (k l : ℤ) :
    (incomingMetricDeck n (k + l) : incomingCapBall → incomingCapBall) =
      incomingMetricDeck n k ∘ incomingMetricDeck n l := by
  rw [incomingMetricDeck, deckCircle_add, incomingMetricBallRotation_mul]
  rfl

theorem incomingMetricDeck_order (n : ℕ) (hn : 0 < n) :
    (incomingMetricDeck n (n : ℤ) : incomingCapBall → incomingCapBall) = id := by
  rw [incomingMetricDeck, deckCircle_order n hn, incomingMetricBallRotation_one]

theorem incomingMetricDeck_iterate (n j : ℕ) :
    (incomingMetricDeck n 1 : incomingCapBall → incomingCapBall)^[j] =
      incomingMetricDeck n (j : ℤ) := by
  induction j with
  | zero => rw [Function.iterate_zero, Nat.cast_zero, incomingMetricDeck_zero]
  | succ j ih =>
    funext y
    rw [Function.iterate_succ_apply, ih]
    simpa only [Nat.cast_succ, Function.comp_apply] using
      (congrFun (incomingMetricDeck_add n (j : ℤ) 1) y).symm

theorem incomingMetricDeck_period (n : ℕ) (hn : 0 < n) (y : incomingCapBall) :
    (incomingMetricDeck n 1 : incomingCapBall → incomingCapBall)^[n] y = y := by
  rw [incomingMetricDeck_iterate, incomingMetricDeck_order n hn]
  rfl

theorem incomingMetricDeck_cover (n : ℕ) (hn : 0 < n) (k : ℤ) (y : incomingCapBall) :
    incomingNativeBallMap n (incomingMetricDeck n k y) = incomingNativeBallMap n y := by
  apply Subtype.ext
  exact incomingNativeCover_original_deck n hn k y.val

theorem incomingMetricDeck_derivative_bijective (n : ℕ) (k : ℤ) (y : incomingCapBall) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck n k) y) := by
  rw [←Diffeomorph.mfderivToContinuousLinearEquiv_coe (incomingMetricDeck n k) (by simp)]
  exact ((incomingMetricDeck n k).mfderivToContinuousLinearEquiv (by simp) y).bijective

def incomingMetricDeckPull (n : ℕ) (k : ℤ)
    (g : ∀ y : incomingCapBall, TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) :=
  smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricDeck n k) g

theorem incomingMetricDeckPull_zero (n : ℕ)
    (g : ∀ y : incomingCapBall, TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) :
    incomingMetricDeckPull n 0 g = g := by
  rw [incomingMetricDeckPull, incomingMetricDeck_zero, smoothTensorPullback_id]

theorem incomingMetricDeckPull_order (n : ℕ) (hn : 0 < n)
    (g : ∀ y : incomingCapBall, TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) :
    incomingMetricDeckPull n (n : ℤ) g = g := by
  rw [incomingMetricDeckPull, incomingMetricDeck_order n hn, smoothTensorPullback_id]

theorem incomingMetricDeckPull_add (n : ℕ) (k l : ℤ)
    (g : ∀ y : incomingCapBall, TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ) :
    incomingMetricDeckPull n k (incomingMetricDeckPull n l g) =
      incomingMetricDeckPull n (k + l) g := by
  unfold incomingMetricDeckPull
  rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricDeck n k) (incomingMetricDeck n l) g
    ((incomingMetricDeck n k).contMDiff.mdifferentiable (by simp))
    ((incomingMetricDeck n l).contMDiff.mdifferentiable (by simp))]
  rw [←incomingMetricDeck_add, add_comm l k]

#print axioms incomingMetricBallRotation
#print axioms incomingMetricDeck_cover
#print axioms incomingMetricDeckPull_add
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeck001
