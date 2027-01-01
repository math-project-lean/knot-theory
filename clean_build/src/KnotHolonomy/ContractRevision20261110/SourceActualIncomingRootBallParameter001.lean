import KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameRoot001
import KnotHolonomy.ContractRevision20261110.SourceNativeComplexTubeParameter

/-!
The literal incoming root-ball parameter uses the fixed original frame at
longitude one, the actual local root of the moving original frame, and
the unchanged positive original exponential time. Its projection is the
same actual inward radial collar. All formulas include the normal axis.
Smoothness of this parameter does not assert smoothness of the branched
physical projection, nor a completed original-atlas transition.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingFrameCircle001 SourceActualIncomingFrameRoot001
open SourceNativeComplexCover SourceNativeComplexTubeParameter
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

@[simp] theorem incomingNormalCoordinate_position (s : Circle) :
    incomingNormalCoordinate (ambientPosition unknotRepresentative s) = 0 := by
  apply (incomingNormalCoordinate_zero_iff _).mpr
  simp [unknot_position]

@[simp] theorem incomingPlaneProjection_position (s : Circle) :
    incomingPlaneProjection (ambientPosition unknotRepresentative s) =
      ambientPosition unknotRepresentative s := by
  rw [incomingPlaneProjection_apply, incomingNormalCoordinate_position, map_zero, sub_zero]

def incomingRootSphereVector (n : ℕ) (hn : 0 < n) (s₀ s : Circle) (w : ℂ) : V4 :=
  scale (Complex.orthonormalBasisOneI.repr w) •
    (ambientPosition unknotRepresentative s +
      incomingNormalEmbedding (incomingCircleFrameRoot n hn s₀ s * w))

theorem incomingRootSphereVector_normal (n : ℕ) (hn : 0 < n) (s₀ s : Circle) (w : ℂ) :
    incomingNormalCoordinate (incomingRootSphereVector n hn s₀ s w) =
      scale (Complex.orthonormalBasisOneI.repr w) • (incomingCircleFrameRoot n hn s₀ s * w) := by
  simp [incomingRootSphereVector]

theorem incomingRootSphereVector_plane (n : ℕ) (hn : 0 < n) (s₀ s : Circle) (w : ℂ) :
    incomingPlaneProjection (incomingRootSphereVector n hn s₀ s w) =
      scale (Complex.orthonormalBasisOneI.repr w) • ambientPosition unknotRepresentative s := by
  simp [incomingRootSphereVector]

theorem incomingRootSphereVector_cover (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) (w : ℂ) :
    incomingNativeCover n (incomingRootSphereVector n hn s₀ s w) =
      ambientTube unknotRepresentative (s, Complex.orthonormalBasisOneI.repr (nativeComplexCover n w)) := by
  have hscale : scale (Complex.orthonormalBasisOneI.repr (nativeComplexCover n w)) =
      scale (Complex.orthonormalBasisOneI.repr w) := by
    simp only [scale, denominator, Complex.orthonormalBasisOneI.repr.norm_map, nativeComplexCover_norm]
  rw [incomingRootSphereVector,
    incomingNativeCover_nonneg_smul n _ (scale_pos _).le,
    incomingNativeCover, map_add, incomingPlaneProjection_position,
    incomingPlaneProjection_embedding, add_zero, map_add,
    incomingNormalCoordinate_position, incomingNormalCoordinate_embedding, zero_add,
    nativeComplexCover_mul, incomingCircleFrameRoot_cover n hn s₀ s hs]
  rw [← incoming_original_frame_embedding, ambientTube, hscale]

theorem incomingRootSphereVector_norm (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) (w : ℂ) :
    ‖incomingRootSphereVector n hn s₀ s w‖ = 1 := by
  rw [← incomingNativeCover_norm n, incomingRootSphereVector_cover n hn s₀ s hs,
    ambientTube_norm]

theorem incomingRootSphereVector_axis (n : ℕ) (hn : 0 < n) (s₀ s : Circle) :
    incomingRootSphereVector n hn s₀ s 0 = ambientPosition unknotRepresentative s := by
  simp [incomingRootSphereVector, scale, denominator]

theorem incomingRootSphereVector_smoothAt (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : NativeComplexVariables) (hq : Circle.exp (q.1 0) ∈ incomingCircleRootDomain s₀) :
    ContDiffAt ℝ ∞
      (fun p : NativeComplexVariables => incomingRootSphereVector n hn s₀ (Circle.exp (p.1 0)) p.2) q := by
  have hs : ContMDiff 𝓘(ℝ, NativeComplexVariables) (𝓡 1) ∞
      (fun p : NativeComplexVariables => Circle.exp (p.1 0)) :=
    contMDiff_circleExp.comp nativeComplexPhase.contMDiff
  have hp : ContDiff ℝ ∞
      (fun p : NativeComplexVariables => ambientPosition unknotRepresentative (Circle.exp (p.1 0))) :=
    ((ambientPosition_contMDiff unknotRepresentative).comp hs).contDiff
  have hβ : ContDiffAt ℝ ∞
      (fun p : NativeComplexVariables => incomingCircleFrameRoot n hn s₀ (Circle.exp (p.1 0))) q :=
    (ContMDiffAt.comp q
      (g := incomingCircleFrameRoot n hn s₀)
      (f := fun p : NativeComplexVariables => Circle.exp (p.1 0))
      (incomingCircleFrameRoot_smoothAt n hn s₀ _ hq) hs.contMDiffAt).contDiffAt
  have hN : ContDiffAt ℝ ∞
      (fun p : NativeComplexVariables => incomingNormalEmbedding
        (incomingCircleFrameRoot n hn s₀ (Circle.exp (p.1 0)) * p.2)) q :=
    incomingNormalEmbedding.toContinuousLinearMap.contDiff.contDiffAt.comp q
      (hβ.mul contDiffAt_snd)
  have hsc : ContDiffAt ℝ ∞
      (fun p : NativeComplexVariables => scale (Complex.orthonormalBasisOneI.repr p.2)) q :=
    scale_contDiff.contDiffAt.comp q
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp q
        contDiffAt_snd)
  exact hsc.smul (hp.contDiffAt.add hN)

def incomingRootClock (b : ℝ) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1)
    (q : NativeComplexVariables) : ℝ :=
  1 - ((complexNativeTime z hz q).val - 2) / (2 * b)

theorem incomingRootClock_smooth (b : ℝ) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1) :
    ContDiff ℝ ∞ (incomingRootClock b z hz) := by
  have ht : ContDiff ℝ ∞ (fun q : NativeComplexVariables => (complexNativeTime z hz q).val) :=
    ((contMDiff_subtype_val (U := KnotHolonomy.FullContracts20261013.Completion.positiveTimeOpen)).comp
      (complexNativeTime_smooth z hz)).contDiff
  exact contDiff_const.sub ((ht.sub contDiff_const).div_const _)

def incomingRootBallVector (n : ℕ) (hn : 0 < n) (b : ℝ)
    (s₀ : Circle) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1)
    (q : NativeComplexVariables) : V4 :=
  incomingRootClock b z hz q • incomingRootSphereVector n hn s₀ (Circle.exp (q.1 0)) q.2

theorem incomingRootBallVector_smoothAt (n : ℕ) (hn : 0 < n) (b : ℝ)
    (s₀ : Circle) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1)
    (q : NativeComplexVariables) (hq : Circle.exp (q.1 0) ∈ incomingCircleRootDomain s₀) :
    ContDiffAt ℝ ∞ (incomingRootBallVector n hn b s₀ z hz) q :=
  (incomingRootClock_smooth b z hz).contDiffAt.smul
    (incomingRootSphereVector_smoothAt n hn s₀ q hq)

theorem incomingRootBallVector_cover (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b)
    (s₀ : Circle) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1)
    (q : NativeComplexVariables) (hq : Circle.exp (q.1 0) ∈ incomingCircleRootDomain s₀)
    (ht : (complexNativeTime z hz q).val - 2 ∈ incomingTimeOpen b) :
    incomingNativeCover n (incomingRootBallVector n hn b s₀ z hz q) =
      (incomingCapPoint b hb
        (tubeMap unknotRepresentative
          (Circle.exp (q.1 0), Complex.orthonormalBasisOneI.repr (nativeComplexCover n q.2)),
          ⟨(complexNativeTime z hz q).val - 2, ht⟩)).val := by
  have hρ : 0 < incomingRootClock b z hz q :=
    lt_trans (by norm_num)
      (incomingRadiusClock b hb ⟨(complexNativeTime z hz q).val - 2, ht⟩).property.1
  rw [incomingRootBallVector, incomingNativeCover_nonneg_smul n _ hρ.le,
    incomingRootSphereVector_cover n hn s₀ _ hq, incomingCapPoint_value]
  rfl

theorem incomingRootBallVector_mem_ball (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b)
    (s₀ : Circle) (z : KnotHolonomy.Dots.SharedGeometry.E2) (hz : 0 < z 1)
    (q : NativeComplexVariables) (hq : Circle.exp (q.1 0) ∈ incomingCircleRootDomain s₀)
    (ht : (complexNativeTime z hz q).val - 2 ∈ incomingTimeOpen b) :
    incomingRootBallVector n hn b s₀ z hz q ∈ ball (0 : V4) 1 := by
  have h := (incomingCapPoint b hb
    (tubeMap unknotRepresentative
      (Circle.exp (q.1 0), Complex.orthonormalBasisOneI.repr (nativeComplexCover n q.2)),
      ⟨(complexNativeTime z hz q).val - 2, ht⟩)).property
  change _ ∈ ball (0 : V4) 1 at h
  rw [← incomingRootBallVector_cover n hn b hb s₀ z hz q hq ht] at h
  simpa only [mem_ball, dist_zero_right, incomingNativeCover_norm] using h

/-- Exact change of local frame branch, before any punctured restriction. -/
theorem incomingRootSphereVector_branch (n : ℕ) (hn : 0 < n)
    (s₀ s₁ s : Circle) (c : Circle)
    (hc : incomingCircleFrameRoot n hn s₀ s = (c : ℂ) * incomingCircleFrameRoot n hn s₁ s)
    (w : ℂ) :
    incomingRootSphereVector n hn s₀ s w =
      incomingNormalRotation c (incomingRootSphereVector n hn s₁ s w) := by
  rw [incomingNormalRotation, incomingRootSphereVector_plane, incomingRootSphereVector_normal]
  rw [incomingRootSphereVector, hc]
  simp only [map_smul, smul_add, Complex.real_smul]
  congr 1
  rw [← map_smul]
  congr 1
  simp only [Complex.real_smul]
  ring

theorem incomingRootSphereVector_overlap (n : ℕ) (hn : 0 < n)
    (s₀ s₁ : Circle) (U : Set Circle) (hU : IsPreconnected U)
    (h₀ : U ⊆ incomingCircleRootDomain s₀) (h₁ : U ⊆ incomingCircleRootDomain s₁)
    (s₂ : Circle) (h₂ : s₂ ∈ U) :
    ∃ k : ℤ, ∀ s ∈ U, ∀ w : ℂ,
      incomingRootSphereVector n hn s₀ s w =
        incomingNormalRotation (deckCircle n k) (incomingRootSphereVector n hn s₁ s w) := by
  obtain ⟨k, hk⟩ := incomingCircleFrameRoot_overlap_deck n hn s₀ s₁ U hU h₀ h₁ s₂ h₂
  exact ⟨k, fun s hs w => incomingRootSphereVector_branch n hn s₀ s₁ s _ (hk s hs) w⟩

#print axioms incomingRootBallVector_cover
#print axioms incomingRootBallVector_smoothAt
#print axioms incomingRootSphereVector_overlap

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001
end
