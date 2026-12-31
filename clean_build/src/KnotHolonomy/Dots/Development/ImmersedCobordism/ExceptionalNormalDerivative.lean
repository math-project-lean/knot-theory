import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSectionCharts

/-! # The actual negative derivative of the projector section at its unique zero -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem complex_normSq_hasFDerivAt_zero :
    HasFDerivAt Complex.normSq (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hr := Complex.reCLM.hasFDerivAt (x := (0 : ℂ))
  have hi := Complex.imCLM.hasFDerivAt (x := (0 : ℂ))
  convert! (hr.mul hr).add (hi.mul hi) using 1
  simp

theorem section_real_denominator_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℂ => 1 + Complex.normSq z) (0 : ℂ →L[ℝ] ℝ) 0 := by
  convert! (hasFDerivAt_const (x := (0 : ℂ)) (1 : ℝ)).add complex_normSq_hasFDerivAt_zero using 1
  simp

theorem section_inverse_real_denominator_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℂ => (1 + Complex.normSq z)⁻¹) (0 : ℂ →L[ℝ] ℝ) 0 := by
  have h := (hasDerivAt_inv (x := 1 + Complex.normSq (0 : ℂ)) (by norm_num)).hasFDerivAt.comp 0
    section_real_denominator_hasFDerivAt_zero
  convert! h using 1
  simp

/-- The fiber coordinate is literally ε conj(μ)/(1+|μ|²), and its real derivative is ε conj. -/
theorem southSectionFiber_hasFDerivAt_zero (ε : ℝ) :
    HasFDerivAt (southSectionFiber ε) (ε • Complex.conjCLE.toContinuousLinearMap) 0 := by
  have hinv : HasFDerivAt (fun z : ℂ => (((1 + Complex.normSq z)⁻¹ : ℝ) : ℂ))
      (0 : ℂ →L[ℝ] ℂ) 0 := by
    convert! Complex.ofRealCLM.hasFDerivAt.comp 0 section_inverse_real_denominator_hasFDerivAt_zero using 1
  have hn : HasFDerivAt (fun z : ℂ => ε • conj z) (ε • Complex.conjCLE.toContinuousLinearMap) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.const_smul ε
  have h := hn.mul hinv
  convert! h using 1
  · funext z
    simp [southSectionFiber, div_eq_mul_inv, Complex.real_smul]
  · simp

/-- Actual real normal determinant, not a value inserted in a certificate. -/
theorem southSectionFiber_real_jacobian_zero (ε : ℝ) :
    LinearMap.det (fderiv ℝ (southSectionFiber ε) 0).toLinearMap = -(ε ^ 2) := by
  rw [(southSectionFiber_hasFDerivAt_zero ε).fderiv]
  change LinearMap.det (ε • Complex.conjLIE.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_smul, Complex.det_conjLIE]
  norm_num

theorem southSectionFiber_real_jacobian_zero_neg (ε : ℝ) (hε : ε ≠ 0) :
    LinearMap.det (fderiv ℝ (southSectionFiber ε) 0).toLinearMap < 0 := by
  rw [southSectionFiber_real_jacobian_zero]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hε)

/-- Actual chart derivative of the parametrized perturbed sphere at its zero. -/
def exceptionalPerturbationDifferential (ε : ℝ) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.id ℝ ℂ).prod (ε • Complex.conjCLE.toContinuousLinearMap)

theorem exceptionalPerturbation_south_chart_hasFDerivAt (ε : ℝ) :
    HasFDerivAt (fun z => southBlowupChart (exceptionalPerturbation ε (southSphere z)))
      (exceptionalPerturbationDifferential ε) 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).prodMk (southSectionFiber_hasFDerivAt_zero ε)
  convert! h using 1
  · funext z
    exact exceptionalPerturbation_south_coordinates ε z

/-- The actual exceptional tangent in the south chart is exactly the kernel of the fiber projection. -/
theorem exceptional_tangent_eq_fiber_kernel :
    LinearMap.range (fderiv ℝ (fun z => southBlowupChart (southExceptionalPatch z)) 0).toLinearMap =
      LinearMap.ker (ContinuousLinearMap.snd ℝ ℂ ℂ).toLinearMap := by
  rw [southExceptionalPatch_chart_fderiv]
  ext v
  change (∃ z : ℂ, (z, 0) = v) ↔ v.2 = 0
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hv
    exact ⟨v.1, Prod.ext rfl hv.symm⟩

/-- The actual chart-transition derivative preserves exceptional tangent directions. -/
theorem exceptional_overlap_tangent_derivative (slope a : ℂ) (hslope : slope ≠ 0) :
    fderiv ℝ blowupChartSwitch (slope, 0) (a, 0) = (-(slope ^ 2)⁻¹ * a, 0) := by
  rw [((blowupChartSwitch_hasFDerivAt (slope, 0) hslope).restrictScalars ℝ).fderiv]
  simp [blowupSwitchDifferential]

/-- North-to-south normal coordinates transform by w ↦ slope * w, independently of a tangent representative.
This records the coordinate direction explicitly; it is not an Euler winding convention. -/
theorem exceptional_overlap_normal_derivative (slope a w : ℂ) (hslope : slope ≠ 0) :
    (fderiv ℝ blowupChartSwitch (slope, 0) (a, w)).2 = slope * w := by
  rw [((blowupChartSwitch_hasFDerivAt (slope, 0) hslope).restrictScalars ℝ).fderiv]
  simp [blowupSwitchDifferential]

end KnotHolonomy.Dots.Development.ImmersedCobordism
