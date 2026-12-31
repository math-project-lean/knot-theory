import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralDiagonalPhase

/-! Genuine native parameter smoothness of the full diagonal phase and a
rotated local real lift on its actual open slit-plane preimage. The longitudinal
angle and its period are not forced to vanish. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SmoothTorusDescent
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
local instance peripheralComplex_finrank : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  (U : M → SU2) (θ : M → ℝ) (hθ : ∀ x, Real.sin (θ x) ≠ 0)
  (hU : ∀ x, Commute (U x) (SU2Characters.meridian (θ x)))
  (hs : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (U x : Matrix2)))

include hs in
/-- Smoothness follows from the literal upper entry, without differentiating
any argument branch or the pointwise proof of noncentrality. -/
theorem peripheralDiagonalPhase_contMDiff :
    ContMDiff I (𝓡 1) ∞ (fun x => peripheralDiagonalPhase (U x) (θ x) (hθ x) (hU x)) := by
  have hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (U x : Matrix2) 0 0) :=
    contMDiff_pi_space.mp (contMDiff_pi_space.mp hs 0) 0
  exact hc.codRestrict_sphere (fun x => (peripheralDiagonalPhase (U x) (θ x) (hθ x) (hU x)).property)

/-- The existing rotated circle lift is smooth at every point of its actual
slit-plane domain, not merely at the center. -/
theorem circleLocalLift_contMDiffAt_of_slitPlane (a : ℝ) (z : Circle)
    (hz : (((Circle.exp a)⁻¹ * z : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleLocalLift a) z := by
  have hratio : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun y : Circle => (((Circle.exp a)⁻¹ * y : Circle) : ℂ)) := by
    have hm : ContDiff ℝ ∞ (fun y : ℂ => ((Circle.exp a : Circle) : ℂ)⁻¹ * y) :=
      contDiff_const.mul contDiff_id
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun y : Circle => (y : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
    simpa only [Circle.coe_mul, Circle.coe_inv, Function.comp_def] using hm.contMDiff.comp hc
  have hlog : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.log
      (((Circle.exp a)⁻¹ * z : Circle) : ℂ) :=
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ).contMDiffAt
  have him := Complex.imCLM.contMDiff.contMDiffAt.comp z (hlog.comp z (hratio z))
  have ha : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => a) z := contMDiffAt_const
  convert ha.add him using 1
  funext y
  simp [circleLocalLift, Complex.log_im]

/-- The real longitude angle with a chosen actual parameter center. Only its
restriction to the open slit-plane preimage is asserted smooth. -/
def peripheralLongitudeAngle (a : M) (x : M) : ℝ :=
  circleLocalLift (Complex.arg (peripheralDiagonalPhase (U a) (θ a) (hθ a) (hU a) : ℂ))
    (peripheralDiagonalPhase (U x) (θ x) (hθ x) (hU x))

/-- The local real lift reconstructs the entire original SU2 matrix. -/
theorem peripheralLongitudeAngle_recovers (a x : M) :
    SU2Characters.meridian (peripheralLongitudeAngle U θ hθ hU a x) = U x := by
  rw [← circleDiagonal_exp, peripheralLongitudeAngle, circleLocalLift_projects]
  exact peripheralDiagonalPhase_recovers (U x) (θ x) (hθ x) (hU x)

include hs in
/-- A genuine open neighborhood on which the chosen real longitude lift is
smooth. Its value at the center is unrestricted. -/
theorem exists_peripheralLongitudeAngle_smooth_neighborhood (a : M) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (peripheralLongitudeAngle U θ hθ hU a) V := by
  let phase : M → Circle := fun x => peripheralDiagonalPhase (U x) (θ x) (hθ x) (hU x)
  let c : ℝ := Complex.arg (phase a : ℂ)
  have hp : ContMDiff I (𝓡 1) ∞ phase := peripheralDiagonalPhase_contMDiff I U θ hθ hU hs
  have hr : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (((Circle.exp c)⁻¹ * phase x : Circle) : ℂ)) := by
    have hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (phase x : ℂ)) :=
      (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp hp
    have hm : ContDiff ℝ ∞ (fun z : ℂ => (((Circle.exp c) : Circle) : ℂ)⁻¹ * z) :=
      contDiff_const.mul contDiff_id
    simpa only [Circle.coe_mul, Circle.coe_inv, Function.comp_def] using hm.contMDiff.comp hc
  refine ⟨(fun x => (((Circle.exp c)⁻¹ * phase x : Circle) : ℂ)) ⁻¹' Complex.slitPlane,
    Complex.isOpen_slitPlane.preimage hr.continuous, ?_, ?_⟩
  · have hc : Circle.exp c = phase a := Circle.exp_arg (phase a)
    simpa only [Set.mem_preimage, hc, inv_mul_cancel, Circle.coe_one] using Complex.one_mem_slitPlane
  · intro x hx
    exact ((circleLocalLift_contMDiffAt_of_slitPlane c (phase x) hx).comp x (hp x)).contMDiffWithinAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
