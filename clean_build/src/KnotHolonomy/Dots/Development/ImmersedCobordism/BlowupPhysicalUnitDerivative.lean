import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalUnitSection

/-! # The actual normalized section differential and its unitary coefficient -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupPhysicalUnitCoefficient (x : LocalBlowup)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) : ℂ :=
  physicalHermitian (blowupPhysicalUnitSection x).val
    (blowupLineProjectedDerivative blowupPhysicalUnitSection x v).val

theorem blowupPhysicalUnitCoefficient_unprojected (x : LocalBlowup)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupPhysicalUnitCoefficient x v =
      physicalHermitian (blowupPhysicalUnitSection x).val
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue blowupPhysicalUnitSection) x v) := by
  unfold blowupPhysicalUnitCoefficient
  rw [blowupLineProjectedDerivative_value,
    tautologicalProjection_pair_with_fiber (localBlowupSphere x) (blowupPhysicalUnitSection x)]

theorem blowupPhysicalUnitSection_derivative (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue blowupPhysicalUnitSection) x =
      blowupPhysicalUnitScale x • mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) blowupPhysicalUnitScale x).smulRight (localBlowdown x) :=
  mvfderiv_smul ((blowupPhysicalUnitScale_smoothAt x hx).mdifferentiableAt (by simp))
    ((localBlowdown_smooth x).mdifferentiableAt (by simp))

theorem blowupPhysicalUnitCoefficient_re (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) : (blowupPhysicalUnitCoefficient x v).re = 0 := by
  have he : (fun q : LocalBlowup => physicalHermitian (blowupPhysicalUnitSection q).val
      (blowupPhysicalUnitSection q).val) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
    filter_upwards [(isOpen_ne.preimage localBlowdown_continuous).mem_nhds hx] with q hq
    exact blowupPhysicalUnitSection_unit q hq
  have hz : mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun q => physicalHermitian
      (blowupPhysicalUnitSection q).val (blowupPhysicalUnitSection q).val) x v = 0 := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    simp
  have hσ := (blowupPhysicalUnitSection_value_smoothAt x hx).mdifferentiableAt (by simp)
  rw [blowupLineProjectedDerivative_hermitian _ _ x hσ hσ] at hz
  have hr := congrArg Complex.re hz
  rw [← physicalHermitian_conjugate] at hr
  change (star (blowupPhysicalUnitCoefficient x v)).re + (blowupPhysicalUnitCoefficient x v).re = 0 at hr
  simp only [Complex.star_def, Complex.conj_re] at hr
  linarith

theorem blowupPhysicalUnitCoefficient_formula (x : LocalBlowup) (hx : localBlowdown x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupPhysicalUnitCoefficient x v =
      (blowupPhysicalUnitScale x ^ 2 : ℝ) •
        physicalHermitian (localBlowdown x) (mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x v) +
      (blowupPhysicalUnitScale x * mvfderiv 𝓘(ℝ, ℂ × ℂ) blowupPhysicalUnitScale x v) •
        physicalHermitian (localBlowdown x) (localBlowdown x) := by
  rw [blowupPhysicalUnitCoefficient_unprojected, blowupPhysicalUnitSection_derivative x hx]
  change physicalHermitianBilinear (blowupPhysicalUnitScale x • localBlowdown x)
      (blowupPhysicalUnitScale x • mvfderiv 𝓘(ℝ, ℂ × ℂ) localBlowdown x v +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) blowupPhysicalUnitScale x v) • localBlowdown x) = _
  simp only [map_smul, smul_apply, map_add, smul_smul,
    physicalHermitianBilinear_apply, pow_two, mul_comm]

end KnotHolonomy.Dots.Development.ImmersedCobordism
