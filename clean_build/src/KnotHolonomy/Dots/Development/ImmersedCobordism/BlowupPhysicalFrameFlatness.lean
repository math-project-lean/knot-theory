import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalUnitDerivative

/-! # Actual exterior flatness in the physical unit frame

The sign is derived from the positive projector coefficient and the literal
minus-i correction. This is an operator identity on actual bundle sections.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupPhysicalUnitCoefficient_im (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    (blowupPhysicalUnitCoefficient x v).im = 2 * Real.pi * localBlowupAngularForm x v := by
  rw [blowupPhysicalUnitCoefficient_formula x hx, physicalHermitian_self]
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_mul, add_zero]
  have hr : blowupPhysicalUnitScale x ^ 2 = 1 / blowupPhysicalRadiusSq x :=
    (eq_div_iff (blowupPhysicalRadiusSq_pos x hx).ne').mpr (blowupPhysicalUnitScale_sq x hx)
  rw [hr]
  change (1 / blowupPhysicalRadiusSq x) *
    (physicalHermitian (localBlowdown x) (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x v)).im =
    2 * Real.pi * physicalAngularCovector (localBlowdown x)
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x v)
  rw [physicalAngularCovector_apply]
  change (1 / blowupPhysicalRadiusSq x) * _ =
    2 * Real.pi * (_ / (2 * Real.pi * blowupPhysicalRadiusSq x))
  field_simp [Real.pi_ne_zero, (blowupPhysicalRadiusSq_pos x hx).ne']

theorem blowupPhysicalUnitCoefficient_unitary (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupPhysicalUnitCoefficient x v =
      Complex.I * (2 * Real.pi * localBlowupAngularForm x v : ℝ) := by
  apply Complex.ext
  · simp [blowupPhysicalUnitCoefficient_re x hx]
  · simp [blowupPhysicalUnitCoefficient_im x hx]

theorem blowupPhysicalUnitSection_projected (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupLineConnection blowupPhysicalUnitSection x v =
      (Complex.I * (2 * Real.pi * localBlowupAngularForm x v : ℝ)) • blowupPhysicalUnitSection x := by
  have h := tautological_unit_reconstruct (localBlowupSphere x) (blowupPhysicalUnitSection x)
    (blowupPhysicalUnitSection_unit x hx) (blowupLineProjectedDerivative blowupPhysicalUnitSection x v)
  change blowupPhysicalUnitCoefficient x v • blowupPhysicalUnitSection x =
    blowupLineProjectedDerivative blowupPhysicalUnitSection x v at h
  rw [blowupPhysicalUnitCoefficient_unitary x hx] at h
  exact h.symm

theorem blowupPhysicalUnitSection_modified (b : ℝ) (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupModifiedLineConnection b blowupPhysicalUnitSection x v =
      (-Complex.I * (2 * Real.pi * localBlowupCutoff b x * localBlowupAngularForm x v : ℝ)) •
        blowupPhysicalUnitSection x := by
  change blowupLineConnection blowupPhysicalUnitSection x v -
    (blowupLineCorrection b x v) • (Complex.I • blowupPhysicalUnitSection x) = _
  rw [blowupPhysicalUnitSection_projected x hx, ← smul_assoc, Complex.real_smul, ← sub_smul]
  congr 1
  change Complex.I * ((2 * Real.pi * localBlowupAngularForm x v : ℝ) : ℂ) -
    (((2 * Real.pi * (localBlowupCutoff b x + 1) * localBlowupAngularForm x v : ℝ) : ℂ) * Complex.I) = _
  push_cast
  ring

theorem blowupPhysicalUnitSection_parallel_outside (b : ℝ) (hb : 0 < b)
    (x : LocalBlowup) (hx : b ≤ blowupPhysicalRadiusSq x) :
    blowupModifiedLineConnection b blowupPhysicalUnitSection x = 0 := by
  have hz : localBlowdown x ≠ 0 := by
    intro h
    have ht : blowupPhysicalRadiusSq x = 0 := by simp [blowupPhysicalRadiusSq, h]
    linarith
  ext v
  rw [blowupPhysicalUnitSection_modified b x hz]
  change (-Complex.I * (2 * Real.pi * blowupRadialCutoff b (blowupPhysicalRadiusSq x) *
    localBlowupAngularForm x v : ℝ)) • blowupPhysicalUnitSection x = 0
  rw [blowupRadialCutoff_outside b _ hb hx]
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
