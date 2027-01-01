import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonal

/-! Smooth phase and locally constant orientation for genuine families of
orthogonal maps on the original normal plane. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalFamily
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone ReferenceConnection
open BoundaryNormalReflection BoundaryNormalOrthogonal

abbrev linearField {B : Type*} (O : B → E2 ≃ₗᵢ[ℝ] E2) : B → E2 →L[ℝ] E2 :=
  fun b => (O b).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem phase_coe (O : E2 ≃ₗᵢ[ℝ] E2) :
    (phase O : ℂ) = normalComplexCLM (O (Complex.orthonormalBasisOneI.repr 1)) := rfl

theorem inComplex_apply (O : E2 ≃ₗᵢ[ℝ] E2) (z : ℂ) :
    inComplex O z = normalComplexCLM (O (Complex.orthonormalBasisOneI.repr z)) := rfl

/-- This value is exactly +1 on rotations and -1 on reflected rotations. -/
def orientationSign (O : E2 ≃ₗᵢ[ℝ] E2) : ℝ :=
  (((phase O : ℂ)⁻¹) * inComplex O Complex.I).im

theorem decomposition_with_sign (O : E2 ≃ₗᵢ[ℝ] E2) :
    (orientationSign O = 1 ∧ ∀ z, O z = normalRotation (phase O) z) ∨
      (orientationSign O = -1 ∧ ∀ z, O z = normalRotation (phase O) (normalConjugation z)) := by
  rcases complex_decomposition (inComplex O) with h | h
  · left
    constructor
    · change (((complexPhase (inComplex O) : ℂ)⁻¹) * inComplex O Complex.I).im = 1
      rw [h, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
      simp
    · intro z
      apply normalComplexCLM_injective
      rw [normalRotation_complex]
      exact (inComplex_normalComplex O z).symm.trans (h (normalComplexCLM z))
  · right
    constructor
    · change (((complexPhase (inComplex O) : ℂ)⁻¹) * inComplex O Complex.I).im = -1
      rw [h, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
      simp
    · intro z
      apply normalComplexCLM_injective
      rw [normalRotation_complex, normalConjugation_complex]
      exact (inComplex_normalComplex O z).symm.trans (h (normalComplexCLM z))

theorem orientationSign_values (O : E2 ≃ₗᵢ[ℝ] E2) :
    orientationSign O = 1 ∨ orientationSign O = -1 :=
  (decomposition_with_sign O).imp And.left And.left

theorem rotation_of_sign_one (O : E2 ≃ₗᵢ[ℝ] E2) (h : orientationSign O = 1) :
    ∀ z, O z = normalRotation (phase O) z := by
  rcases decomposition_with_sign O with ⟨_,hr⟩ | ⟨hn,_⟩
  · exact hr
  · exfalso
    linarith

theorem reflection_of_sign_neg_one (O : E2 ≃ₗᵢ[ℝ] E2) (h : orientationSign O = -1) :
    ∀ z, O z = normalRotation (phase O) (normalConjugation z) := by
  rcases decomposition_with_sign O with ⟨hp,_⟩ | ⟨_,hr⟩
  · exfalso
    linarith
  · exact hr

section Continuity
variable {B : Type*} [TopologicalSpace B]


theorem inComplex_continuousAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B)
    (hO : ContinuousAt (linearField O) b₀) (z : ℂ) :
    ContinuousAt (fun b => inComplex (O b) z) b₀ := by
  have hv : ContinuousAt (fun _ : B => Complex.orthonormalBasisOneI.repr z) b₀ := continuousAt_const
  have h := normalComplexCLM.continuous.continuousAt.comp (hO.clm_apply hv)
  convert h using 1
  rfl

theorem phase_continuousAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B)
    (hO : ContinuousAt (linearField O) b₀) :
    ContinuousAt (fun b => (phase (O b) : ℂ)) b₀ :=
  inComplex_continuousAt O b₀ hO 1

theorem orientationSign_continuousAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B)
    (hO : ContinuousAt (linearField O) b₀) :
    ContinuousAt (fun b => orientationSign (O b)) b₀ := by
  exact Complex.continuous_im.continuousAt.comp
    (((phase_continuousAt O b₀ hO).inv₀ (Circle.coe_ne_zero (phase (O b₀)))).mul
      (inComplex_continuousAt O b₀ hO Complex.I))

theorem inComplex_continuous (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (hO : Continuous (linearField O)) (z : ℂ) : Continuous (fun b => inComplex (O b) z) := by
  have hv : Continuous (fun _ : B => Complex.orthonormalBasisOneI.repr z) := continuous_const
  have h := normalComplexCLM.continuous.comp (hO.clm_apply hv)
  convert h using 1
  rfl

theorem phase_continuous (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (hO : Continuous (linearField O)) : Continuous (fun b => (phase (O b) : ℂ)) := by
  exact inComplex_continuous O hO 1

theorem orientationSign_continuous (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (hO : Continuous (linearField O)) : Continuous (fun b => orientationSign (O b)) := by
  exact Complex.continuous_im.comp
    (((phase_continuous O hO).inv₀ (fun b => Circle.coe_ne_zero (phase (O b)))).mul
      (inComplex_continuous O hO Complex.I))

/-- A continuous family cannot change between the two components of O(2)
in a neighborhood of an actual base point. -/
theorem orientationSign_eventually_eq (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (b₀ : B) (hO : ContinuousAt (linearField O) b₀) :
    ∀ᶠ b in 𝓝 b₀, orientationSign (O b) = orientationSign (O b₀) := by
  have hc := orientationSign_continuousAt O b₀ hO
  rcases orientationSign_values (O b₀) with hp | hn
  · have he : ∀ᶠ b in 𝓝 b₀, 0 < orientationSign (O b) :=
      hc (isOpen_Ioi.mem_nhds (by change 0 < orientationSign (O b₀); rw [hp]; norm_num))
    filter_upwards [he] with b hb
    rcases orientationSign_values (O b) with hp' | hn'
    · rw [hp',hp]
    · rw [hn'] at hb
      norm_num at hb
  · have he : ∀ᶠ b in 𝓝 b₀, orientationSign (O b) < 0 :=
      hc (isOpen_Iio.mem_nhds (by change orientationSign (O b₀) < 0; rw [hn]; norm_num))
    filter_upwards [he] with b hb
    rcases orientationSign_values (O b) with hp' | hn'
    · rw [hp'] at hb
      norm_num at hb
    · rw [hn',hn]

theorem orientationSign_locally_constant (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (hO : Continuous (linearField O)) (b₀ : B) :
    ∀ᶠ b in 𝓝 b₀, orientationSign (O b) = orientationSign (O b₀) :=
  orientationSign_eventually_eq O b₀ hO.continuousAt

theorem locally_rotation_or_reflection (O : B → E2 ≃ₗᵢ[ℝ] E2)
    (hO : Continuous (linearField O)) (b₀ : B) :
    (∀ᶠ b in 𝓝 b₀, ∀ z, O b z = normalRotation (phase (O b)) z) ∨
      (∀ᶠ b in 𝓝 b₀, ∀ z, O b z = normalRotation (phase (O b)) (normalConjugation z)) := by
  rcases orientationSign_values (O b₀) with hp | hn
  · left
    filter_upwards [orientationSign_locally_constant O hO b₀] with b hb
    exact rotation_of_sign_one (O b) (hb.trans hp)
  · right
    filter_upwards [orientationSign_locally_constant O hO b₀] with b hb
    exact reflection_of_sign_neg_one (O b) (hb.trans hn)


theorem locally_rotation_or_reflectionAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B)
    (hO : ContinuousAt (linearField O) b₀) :
    (∀ᶠ b in 𝓝 b₀, ∀ z, O b z = normalRotation (phase (O b)) z) ∨
      (∀ᶠ b in 𝓝 b₀, ∀ z, O b z = normalRotation (phase (O b)) (normalConjugation z)) := by
  rcases orientationSign_values (O b₀) with hp | hn
  · left
    filter_upwards [orientationSign_eventually_eq O b₀ hO] with b hb
    exact rotation_of_sign_one (O b) (hb.trans hp)
  · right
    filter_upwards [orientationSign_eventually_eq O b₀ hO] with b hb
    exact reflection_of_sign_neg_one (O b) (hb.trans hn)

end Continuity

section Smoothness
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem phase_contDiff (O : B → E2 ≃ₗᵢ[ℝ] E2) {m : WithTop ℕ∞}
    (hO : ContDiff ℝ m (linearField O)) : ContDiff ℝ m (fun b => (phase (O b) : ℂ)) := by
  have hv : ContDiff ℝ m (fun _ : B => Complex.orthonormalBasisOneI.repr 1) := contDiff_const
  have h := normalComplexCLM.contDiff.comp (hO.clm_apply hv)
  convert h using 1
  rfl


theorem phase_contDiffAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B) {m : WithTop ℕ∞}
    (hO : ContDiffAt ℝ m (linearField O) b₀) :
    ContDiffAt ℝ m (fun b => (phase (O b) : ℂ)) b₀ := by
  have hv : ContDiffAt ℝ m (fun _ : B => Complex.orthonormalBasisOneI.repr 1) b₀ := contDiffAt_const
  have h := normalComplexCLM.contDiff.contDiffAt.comp b₀ (hO.clm_apply hv)
  convert h using 1
  rfl

end Smoothness

#print axioms locally_rotation_or_reflection
#print axioms phase_contDiff

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalFamily
