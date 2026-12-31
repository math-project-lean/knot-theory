import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalFrameFlatness

/-! # Actual unitary fiber coordinates and flat-section derivative law -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupPhysicalFiberCoordinate (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    BlowupLineFiber x ≃L[ℂ] ℂ :=
  tautologicalUnitCoordinate (localBlowupSphere x) (blowupPhysicalUnitSection x)
    (blowupPhysicalUnitSection_unit x hx)

theorem blowupPhysicalFiberCoordinate_apply (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : BlowupLineFiber x) :
    blowupPhysicalFiberCoordinate x hx v = physicalHermitian (blowupPhysicalUnitSection x).val v.val := rfl

theorem blowupPhysicalFiberCoordinate_symm_apply (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (c : ℂ) : (blowupPhysicalFiberCoordinate x hx).symm c = c • blowupPhysicalUnitSection x := rfl

theorem blowupPhysicalFiberCoordinate_hermitian (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v w : BlowupLineFiber x) :
    physicalHermitian v.val w.val =
      star (blowupPhysicalFiberCoordinate x hx v) * blowupPhysicalFiberCoordinate x hx w := by
  have hv := (blowupPhysicalFiberCoordinate x hx).symm_apply_apply v
  have hw := (blowupPhysicalFiberCoordinate x hx).symm_apply_apply w
  change blowupPhysicalFiberCoordinate x hx v • blowupPhysicalUnitSection x = v at hv
  change blowupPhysicalFiberCoordinate x hx w • blowupPhysicalUnitSection x = w at hw
  conv_lhs => rw [← hv, ← hw]
  change physicalHermitian (blowupPhysicalFiberCoordinate x hx v • (blowupPhysicalUnitSection x).val)
    (blowupPhysicalFiberCoordinate x hx w • (blowupPhysicalUnitSection x).val) = _
  rw [physicalHermitian_smul_left, physicalHermitian_smul_right,
    blowupPhysicalUnitSection_unit x hx, mul_one]

theorem blowupPhysicalFrame_scalar_derivative (b : ℝ) (g : LocalBlowup → ℂ)
    (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupModifiedLineConnection b (g • blowupPhysicalUnitSection) x v =
      ((mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) -
        Complex.I * (2 * Real.pi * localBlowupCutoff b x * localBlowupAngularForm x v : ℝ) * g x) •
          blowupPhysicalUnitSection x := by
  rw [show blowupModifiedLineConnection b (g • blowupPhysicalUnitSection) x v =
      blowupModifiedLineDerivative b (g • blowupPhysicalUnitSection) x v from rfl,
    blowupModifiedLineDerivative_complex_leibniz b _ g x
      ((blowupPhysicalUnitSection_value_smoothAt x hx).mdifferentiableAt (by simp)) hg]
  change g x • blowupModifiedLineConnection b blowupPhysicalUnitSection x v + _ = _
  rw [blowupPhysicalUnitSection_modified b x hx, smul_smul, ← add_smul]
  congr 1
  ring

theorem blowupPhysicalFrame_flat_scalar_derivative (b : ℝ) (hb : 0 < b)
    (g : LocalBlowup → ℂ) (x : LocalBlowup) (hx : b ≤ blowupPhysicalRadiusSq x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupModifiedLineConnection b (g • blowupPhysicalUnitSection) x v =
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • blowupPhysicalUnitSection x := by
  rw [show blowupModifiedLineConnection b (g • blowupPhysicalUnitSection) x v =
      blowupModifiedLineDerivative b (g • blowupPhysicalUnitSection) x v from rfl,
    blowupModifiedLineDerivative_complex_leibniz b _ g x]
  · change g x • blowupModifiedLineConnection b blowupPhysicalUnitSection x v + _ = _
    rw [blowupPhysicalUnitSection_parallel_outside b hb x hx]
    simp
  · apply (blowupPhysicalUnitSection_value_smoothAt x _).mdifferentiableAt (by simp)
    intro hz
    have ht : blowupPhysicalRadiusSq x = 0 := by simp [blowupPhysicalRadiusSq, hz]
    linarith
  · exact hg

end KnotHolonomy.Dots.Development.ImmersedCobordism
