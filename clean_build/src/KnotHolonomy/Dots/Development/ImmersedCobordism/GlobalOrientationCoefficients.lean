import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLocalOrientationTransitions
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExteriorOrientationTransitions

/-! # Constructed coherent orientation coefficients for the actual global atlas

The actual old exterior keeps its actual ambient orientation coefficient. Every
canonical local chart keeps complex orientation. Continuity, nonvanishing and
positive weighted actual transition determinants are all proved, including the
old boundary and the exceptional fibers.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def globalOrientationCoefficient (d : ImmersedDisk K) : GlobalBlowupPieces d → E4 → ℝ
  | .inl a => orientationDensity (oldShellAmbientChartAt d a.val)
  | .inr _ => fun _ => 1

def globalOrientationTransition (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (v : E4) : E4 :=
  (𝓡∂ 4) (((globalPieceChart d a).symm.trans (globalPieceChart d b)) ((𝓡∂ 4).symm v))

def globalOrientationTransitionDomain (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((globalPieceChart d a).symm.trans (globalPieceChart d b)).source ∩ range (𝓡∂ 4)

@[simp] theorem globalOrientationCoefficient_exterior (d : ImmersedDisk K) (a : globalExteriorOpen d) (v : E4) :
    globalOrientationCoefficient d (.inl a) v = orientationDensity (oldShellAmbientChartAt d a.val) v := rfl

@[simp] theorem globalOrientationCoefficient_local (d : ImmersedDisk K) (a : GlobalLocalPieces d) (v : E4) :
    globalOrientationCoefficient d (.inr a) v = 1 := rfl

theorem globalExteriorChart_extended_target_subset (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    ((globalExteriorChart d a).extend (𝓡∂ 4)).target ⊆ (oldShellAmbientChartAt d a.val).ambient.target := by
  intro v hv
  rw [OpenPartialHomeomorph.extend_target] at hv
  have ht : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) a).target := hv.1
  have hfull : (𝓡∂ 4).symm v ∈ (chartAt (EuclideanHalfSpace 4) a.val).target :=
    (chartAt (EuclideanHalfSpace 4) a.val).subtypeRestr_target_subset ⟨a⟩ ht
  have hh : ((𝓡∂ 4).symm v).val ∈ (oldShellAmbientChartAt d a.val).ambient.target := hfull
  have hcoord : ((𝓡∂ 4).symm v).val = v := (𝓡∂ 4).right_inv hv.2
  rwa [hcoord] at hh

theorem globalOrientationCoefficient_continuousOn (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    ContinuousOn (globalOrientationCoefficient d a) ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
  cases a with
  | inl a => exact (orientationDensity_continuousOn _).mono (globalExteriorChart_extended_target_subset d a)
  | inr a => exact continuous_const.continuousOn

theorem globalOrientationCoefficient_ne_zero (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    {v : E4} (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    globalOrientationCoefficient d a v ≠ 0 := by
  cases a with
  | inl a => exact orientationDensity_ne_zero _ (globalExteriorChart_extended_target_subset d a hv)
  | inr a => exact one_ne_zero

/-- Every actual global overlap preserves the constructed orientation, with actual model within-derivatives. -/
theorem globalOrientation_transition_positive (d : ImmersedDisk K) (a b : GlobalBlowupPieces d)
    {v : E4} (hv : v ∈ globalOrientationTransitionDomain d a b) :
    0 < globalOrientationCoefficient d a v *
      globalOrientationCoefficient d b (globalOrientationTransition d a b v) *
      LinearMap.det (fderivWithin ℝ (globalOrientationTransition d a b) (range (𝓡∂ 4)) v).toLinearMap := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact globalExteriorToExterior_orientation_positive d a b hv
    | inr b =>
      obtain ⟨y, x⟩ := b
      change 0 < orientationDensity (oldShellAmbientChartAt d a.val) v * 1 *
        LinearMap.det (fderivWithin ℝ (globalExteriorToLocalCoordinates d a y x) (range (𝓡∂ 4)) v).toLinearMap
      rw [mul_one]
      exact globalExteriorToLocal_orientation_positive d a y x hv
  | inr a =>
    obtain ⟨i, x⟩ := a
    cases b with
    | inl b =>
      change 0 < 1 * orientationDensity (oldShellAmbientChartAt d b.val) (globalLocalToExteriorCoordinates d i x b v) *
        LinearMap.det (fderivWithin ℝ (globalLocalToExteriorCoordinates d i x b) (range (𝓡∂ 4)) v).toLinearMap
      rw [one_mul]
      exact globalLocalToExterior_orientation_positive d i x b hv
    | inr b =>
      obtain ⟨j, z⟩ := b
      by_cases hij : i = j
      · subst j
        change 0 < 1 * 1 * LinearMap.det
          (fderivWithin ℝ (globalLocalToLocalCoordinates d i x z) (range (𝓡∂ 4)) v).toLinearMap
        rw [one_mul, one_mul]
        exact globalLocalToLocal_jacobian_pos d i x z hv
      · have h := hv.1
        change (𝓡∂ 4).symm v ∈ ((globalLocalChart d i x).symm.trans (globalLocalChart d j z)).source at h
        rw [globalLocal_distinct_transition_source d i j hij x z] at h
        exact h.elim

/-- Actual covering orientation data on the complete fixed global half-space atlas; no compatibility premise is supplied. -/
theorem actual_global_oriented_atlas (d : ImmersedDisk K) :
    (∀ p : GlobalBlowup d, ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source) ∧
      (∀ a : GlobalBlowupPieces d, ContinuousOn (globalOrientationCoefficient d a)
        ((globalPieceChart d a).extend (𝓡∂ 4)).target) ∧
      (∀ a : GlobalBlowupPieces d, ∀ v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target,
        globalOrientationCoefficient d a v ≠ 0) ∧
      (∀ a b : GlobalBlowupPieces d, ∀ v ∈ globalOrientationTransitionDomain d a b,
        0 < globalOrientationCoefficient d a v *
          globalOrientationCoefficient d b (globalOrientationTransition d a b v) *
          LinearMap.det (fderivWithin ℝ (globalOrientationTransition d a b) (range (𝓡∂ 4)) v).toLinearMap) := by
  refine ⟨?_, globalOrientationCoefficient_continuousOn d, ?_, ?_⟩
  · intro p
    obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d p
    exact ⟨a, globalPieceChart_mem_source d a⟩
  · intro a v hv
    exact globalOrientationCoefficient_ne_zero d a hv
  · intro a b v hv
    exact globalOrientation_transition_positive d a b hv

end KnotHolonomy.Dots.Development.ImmersedCobordism
