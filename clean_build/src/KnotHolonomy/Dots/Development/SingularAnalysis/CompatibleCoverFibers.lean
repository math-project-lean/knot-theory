import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations

/-! Literal orbit description of every punctured fiber of the actual normal
angle map. No topological covering or extension across the axis is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open ReferenceConnection NormalCone

/-- The existing normal phase and true radius reconstruct the literal normal complex coordinate. -/
theorem radius_smul_normalPhase {z : E2} (hz : z ≠ 0) :
    ‖z‖ • (normalPhase z : ℂ) = normalComplexCLM z := by
  rw [normalPhase_coe hz, radialUnit, map_smul, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- The existing global angle map raises the exact normal unit phase to its integer power. -/
theorem normalPhase_cover (n : ℕ) {z : E2} (hz : z ≠ 0) :
    normalPhase (coverMap n z) = normalPhase z ^ n := by
  apply Circle.ext
  rw [normalPhase_coe (coverMap_ne_zero n hz), radialUnit, map_smul, coverMap_norm,
    coverMap_complex, ← normalPhase_coe hz, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul, Circle.coe_pow]

/-- Equal nonzero-radius points differ by their actual unit-phase quotient rotation. -/
theorem normalRotation_phase_quotient {z w : E2} (hz : z ≠ 0) (hw : w ≠ 0)
    (hn : ‖w‖ = ‖z‖) : normalRotation (normalPhase w / normalPhase z) z = w := by
  apply normalComplexCLM_injective
  rw [normalRotation_complex, ← radius_smul_normalPhase hz, ← radius_smul_normalPhase hw, hn]
  simp only [Circle.coe_div, Complex.real_smul]
  field_simp

/-- Exact punctured fiber-orbit equivalence for the actual map and actual Euclidean rotations. -/
theorem coverMap_fiber_iff (n : ℕ) {z : E2} (hz : z ≠ 0) (w : E2) :
    coverMap n w = coverMap n z ↔
      ∃ c : Circle, c^n = 1 ∧ w = normalRotation c z := by
  constructor
  · intro he
    have hn : ‖w‖ = ‖z‖ := by simpa only [coverMap_norm] using congrArg norm he
    have hw : w ≠ 0 := by
      intro hw
      rw [hw, norm_zero] at hn
      exact (norm_ne_zero_iff.mpr hz) hn.symm
    have hp : normalPhase w ^ n = normalPhase z ^ n := by
      simpa only [normalPhase_cover n hw, normalPhase_cover n hz] using congrArg normalPhase he
    refine ⟨normalPhase w / normalPhase z, ?_, (normalRotation_phase_quotient hz hw hn).symm⟩
    rw [div_pow, hp]
    simp
  · rintro ⟨c, hc, rfl⟩
    exact coverMap_deck n c hc z

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
