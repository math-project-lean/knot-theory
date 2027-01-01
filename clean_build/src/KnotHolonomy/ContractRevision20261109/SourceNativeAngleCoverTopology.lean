import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition

/-!
Topology of the ORIGINAL radius-preserving normal angle cover, including
its axis. Exact fibers are the unit-root rotation orbits, with uniqueness
off the axis. This is local normal-cover data, not a global cap cover or an
assumed character/cocycle.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverTopology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceActualCapNativeCoverTransition

@[simp] theorem actualAngleCover_zero (n : ℕ) : coverMap n (0 : E2)=0 := by
  simp [coverMap]

theorem actualAngleCover_eq_zero_iff (n : ℕ) (v : E2) : coverMap n v=0 ↔ v=0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [←coverMap_norm n v,h,norm_zero]
  · rintro rfl
    exact actualAngleCover_zero n

/-- Norm preservation supplies continuity at the axis; the off-axis germ
is the original smooth map. No smoothness of q_n at zero is asserted. -/
theorem actualAngleCover_continuous (n : ℕ) : Continuous (coverMap n) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z=0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    simpa only [actualAngleCover_zero,dist_zero_right,coverMap_norm] using hy
  · exact (coverMap_contDiffAt n hz).continuousAt

theorem actualAngleCover_preimage_closedBall (n : ℕ) (r : ℝ) :
    coverMap n ⁻¹' Metric.closedBall (0 : E2) r=Metric.closedBall (0 : E2) r := by
  ext v
  simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,coverMap_norm]

theorem actualAngleCover_preimage_closedBall_compact (n : ℕ) (r : ℝ) :
    IsCompact (coverMap n ⁻¹' Metric.closedBall (0 : E2) r) := by
  rw [actualAngleCover_preimage_closedBall]
  exact isCompact_closedBall _ _

theorem actualNormalComplex_ne_zero {v : E2} (hv : v≠0) : normalComplexCLM v≠0 := by
  intro h
  apply hv
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM v=normalComplexCLM 0
  rw [map_zero]
  exact h

theorem nativeNormalRotation_free {v : E2} (hv : v≠0) (a b : ℂ)
    (h : nativeNormalRotation a v=nativeNormalRotation b v) : a=b := by
  apply mul_right_cancel₀ (actualNormalComplex_ne_zero hv)
  have he := congrArg normalComplexCLM h
  rwa [nativeNormalRotation_complex,nativeNormalRotation_complex] at he

/-- The actual fiber relation, not just invariance of a proposed action. -/
theorem actualAngleCover_fiber_iff (n : ℕ) (u v : E2) (hv : v≠0) :
    coverMap n u=coverMap n v ↔
      ∃ a : ℂ, ‖a‖=1 ∧ a^n=1 ∧ u=nativeNormalRotation a v := by
  constructor
  · intro h
    have hnorm : ‖u‖=‖v‖ := by
      rw [←coverMap_norm n u,←coverMap_norm n v,h]
    let a := normalComplexCLM u/normalComplexCLM v
    have hnz := actualNormalComplex_ne_zero hv
    have ha : ‖a‖=1 := by
      change ‖normalComplexCLM u/normalComplexCLM v‖=1
      rw [norm_div]
      change ‖Complex.orthonormalBasisOneI.repr.symm u‖/
        ‖Complex.orthonormalBasisOneI.repr.symm v‖=1
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,
        Complex.orthonormalBasisOneI.repr.symm.norm_map,hnorm]
      exact div_self (norm_ne_zero_iff.mpr hv)
    have hu : u=nativeNormalRotation a v := by
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      change normalComplexCLM u=normalComplexCLM (nativeNormalRotation a v)
      rw [nativeNormalRotation_complex]
      exact (div_mul_cancel₀ _ hnz).symm
    have hp : a^n=1 := by
      have he := actualAngleCover_native_rotation n a ha v
      rw [←hu,h] at he
      have hc := congrArg normalComplexCLM he
      rw [nativeNormalRotation_complex] at hc
      apply mul_right_cancel₀ (actualNormalComplex_ne_zero (coverMap_ne_zero n hv))
      rw [one_mul]
      exact hc.symm
    exact ⟨a,ha,hp,hu⟩
  · rintro ⟨a,ha,hp,rfl⟩
    rw [actualAngleCover_native_rotation n a ha,hp,nativeNormalRotation_one]

theorem actualAngleCover_fiber_unique (n : ℕ) (u v : E2) (hv : v≠0)
    (h : coverMap n u=coverMap n v) :
    ∃! a : ℂ, ‖a‖=1 ∧ a^n=1 ∧ u=nativeNormalRotation a v := by
  obtain ⟨a,ha,hp,he⟩ := (actualAngleCover_fiber_iff n u v hv).mp h
  refine ⟨a,⟨ha,hp,he⟩,?_⟩
  intro b hb
  exact nativeNormalRotation_free hv b a (hb.2.2.symm.trans he)

#print axioms actualAngleCover_continuous
#print axioms actualAngleCover_fiber_iff
#print axioms actualAngleCover_fiber_unique
end KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverTopology
