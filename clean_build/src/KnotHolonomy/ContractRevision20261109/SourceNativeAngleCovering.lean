import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverDeck
import Mathlib.Topology.Covering.Basic

/-!
The ORIGINAL radius-preserving normal cover is a closed map on the whole
normal plane and a genuine covering map off its axis. Its finite fibers
and local inverse germs are supplied for every positive n. No cap
character, global cocycle, or smoothness at the axis is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceActualCapNativeLocalRoot SourceNativeAngleCoverTopology SourceNativeAngleCoverDeck

/-- The closed-map assertion uses the actual norm identity on the full
plane, including the axis. It does not require differentiability there. -/
theorem actualAngleCover_isClosedMap (n : ℕ) : IsClosedMap (coverMap n) := by
  intro C hC
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let K : Set E2 := Metric.closedBall 0 (‖y‖+1) ∩ C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hC
  have hImage : IsClosed (coverMap n '' K) :=
    (hK.image (actualAngleCover_continuous n)).isClosed
  have hyK : y∈closure (coverMap n '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp hy (min ε 1) (lt_min hε zero_lt_one)
    obtain ⟨v,hv,rfl⟩ := hz
    refine ⟨coverMap n v,⟨v,⟨?_,hv⟩,rfl⟩,lt_of_lt_of_le hzy (min_le_left _ _)⟩
    change dist v 0≤‖y‖+1
    rw [dist_zero_right,←coverMap_norm n v]
    have h1 : dist (coverMap n v) y<1 := by
      rw [dist_comm]
      exact lt_of_lt_of_le hzy (min_le_right _ _)
    have h2 := dist_triangle (coverMap n v) y 0
    rw [dist_zero_right,dist_zero_right] at h2
    linarith
  rw [hImage.closure_eq] at hyK
  exact image_mono (inter_subset_right : K⊆C) hyK

theorem actualAngleCover_finite_fiber (n : ℕ) (hn : 0<n) (y : E2) (hy : y≠0) :
    (coverMap n ⁻¹' {y}).Finite := by
  obtain ⟨v,hv⟩ := coverMap_surjective (n := n) hn.ne' y
  have hv0 : v≠0 := by
    intro h
    subst v
    exact hy ((actualAngleCover_zero n).symm.trans hv).symm
  rw [←hv]
  apply (Set.finite_range (fun k : Fin n => nativeDeckPower n k v)).subset
  intro u hu
  change coverMap n u=coverMap n v at hu
  obtain ⟨k,hk⟩ := (actualAngleCover_fiber_iff_deck n hn u v hv0).mp hu
  exact ⟨k,hk.symm⟩

theorem actualAngleCover_isLocalDiffeomorphOn (n : ℕ) (hn : 0<n) :
    IsLocalDiffeomorphOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (coverMap n)
      (coverMap n ⁻¹' {v : E2 | v≠0}) := by
  intro v
  have hv : v.val≠0 := by
    intro h
    have hq := v.property
    change coverMap n v.val≠0 at hq
    rw [h,actualAngleCover_zero] at hq
    exact hq rfl
  exact actualAngleCover_exists_local_inverse n hn.ne' v.val hv

theorem actualAngleCover_isCoveringMapOn (n : ℕ) (hn : 0<n) :
    IsCoveringMapOn (coverMap n) {v : E2 | v≠0} :=
  (actualAngleCover_isClosedMap n).isCoveringMapOn_of_isLocalHomeomorphOn
    (actualAngleCover_finite_fiber n hn)
    (actualAngleCover_isLocalDiffeomorphOn n hn).isLocalHomeomorphOn

abbrev PuncturedNativeNormal := {v : E2 // v≠0}

def actualPuncturedNormalCover (n : ℕ) (v : PuncturedNativeNormal) :
    PuncturedNativeNormal := ⟨coverMap n v.val,coverMap_ne_zero n v.property⟩

def actualPuncturedNormalPreimageHomeomorph (n : ℕ) :
    PuncturedNativeNormal ≃ₜ (coverMap n ⁻¹' {v : E2 | v≠0}) :=
  Homeomorph.setCongr (by
    ext v
    exact (not_congr (actualAngleCover_eq_zero_iff n v)).symm)

theorem actualPuncturedNormalCover_isCoveringMap (n : ℕ) (hn : 0<n) :
    IsCoveringMap (actualPuncturedNormalCover n) := by
  have h := (actualAngleCover_isCoveringMapOn n hn).isCoveringMap_restrictPreimage
  exact h.comp_homeomorph (actualPuncturedNormalPreimageHomeomorph n)

theorem actualPuncturedNormalCover_surjective (n : ℕ) (hn : 0<n) :
    Surjective (actualPuncturedNormalCover n) := by
  intro y
  obtain ⟨v,hv⟩ := coverMap_surjective (n := n) hn.ne' y.val
  have hv0 : v≠0 := by
    intro h
    subst v
    exact y.property ((actualAngleCover_zero n).symm.trans hv).symm
  exact ⟨⟨v,hv0⟩,Subtype.ext hv⟩

theorem actualPuncturedNormalCover_continuous (n : ℕ) :
    Continuous (actualPuncturedNormalCover n) :=
  ((actualAngleCover_continuous n).comp continuous_subtype_val).subtype_mk _

#print axioms actualAngleCover_isClosedMap
#print axioms actualAngleCover_isCoveringMapOn
#print axioms actualPuncturedNormalCover_isCoveringMap
end KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering
