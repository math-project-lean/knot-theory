import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereOrientation

/-! # Actual north-pole orientation of the retained round exceptional sphere -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem northSphere_coordinates (z : ℂ) :
    (northSphere z).val = WithLp.toLp 2 ![2 * z.re / (1 + Complex.normSq z),
      2 * z.im / (1 + Complex.normSq z), (1 - Complex.normSq z) / (1 + Complex.normSq z)] := rfl

def northSphereDifferentialZero : ℂ →L[ℝ] BlowupE3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 : ℝ) • Complex.reCLM, (2 : ℝ) • Complex.imCLM, 0])

theorem northSphereDifferentialZero_apply (z : ℂ) :
    northSphereDifferentialZero z = WithLp.toLp 2 ![2 * z.re, 2 * z.im, 0] := by
  ext i
  fin_cases i <;> simp [northSphereDifferentialZero]

/-- The vectors used in the orientation check are actual derivatives of the actual sphere chart. -/
theorem northSphere_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℂ => (northSphere z).val) northSphereDifferentialZero 0 := by
  have h0 : HasFDerivAt (fun z : ℂ => 2 * z.re / (1 + Complex.normSq z)) ((2 : ℝ) • Complex.reCLM) 0 := by
    have h := (Complex.reCLM.hasFDerivAt.const_smul (2 : ℝ)).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
  have h1 : HasFDerivAt (fun z : ℂ => 2 * z.im / (1 + Complex.normSq z)) ((2 : ℝ) • Complex.imCLM) 0 := by
    have h := (Complex.imCLM.hasFDerivAt.const_smul (2 : ℝ)).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
  have h2 : HasFDerivAt (fun z : ℂ => (1 - Complex.normSq z) / (1 + Complex.normSq z)) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h := ((hasFDerivAt_const (x := (0 : ℂ)) (1 : ℝ)).sub complex_normSq_hasFDerivAt_zero).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
  have hp : HasFDerivAt (fun z : ℂ => ![2 * z.re / (1 + Complex.normSq z),
      2 * z.im / (1 + Complex.normSq z), (1 - Complex.normSq z) / (1 + Complex.normSq z)])
      (ContinuousLinearMap.pi ![(2 : ℝ) • Complex.reCLM, (2 : ℝ) • Complex.imCLM, 0]) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hp
  exact h

/-- Outward-normal-first orientation of the actual round sphere agrees with
north-coordinate (Re μ,Im μ) orientation at the unique section zero. -/
theorem northSphere_outward_frame_det :
    Matrix.det (fun i j : Fin 3 =>
      (![ (northSphere 0).val,
        (fderiv ℝ (fun z : ℂ => (northSphere z).val) 0) 1,
        (fderiv ℝ (fun z : ℂ => (northSphere z).val) 0) Complex.I ] j) i) = 4 := by
  rw [northSphere_hasFDerivAt_zero.fderiv]
  norm_num [Matrix.det_fin_three, northSphere_coordinates, northSphereDifferentialZero_apply]

end KnotHolonomy.Dots.Development.ImmersedCobordism
