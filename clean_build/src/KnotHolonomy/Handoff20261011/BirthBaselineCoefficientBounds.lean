import KnotHolonomy.Handoff20261011.BirthAbelianReference
import KnotHolonomy.Handoff20261011.NativeCollarFromSource
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeDifferenceMultiplier
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain

/-!
# Native comparison for the same constructed abelian baseline

The reference here is R_omega = (omega / a) • D.form, where D may be the
literal P.toBaseline already produced from the actual period construction.
Its complete longitude covector is (omega / a) • D.beta.  The analytical
cutoff form Theta_omega is used only to derive a physical comparison bound
and equality of the existing minimal domains.  No equality D.form = Theta_a
is asserted.  In particular the comparison coefficient at birth need not
vanish.  The coefficient bounds and modulus below are outputs, not fields
or assumptions.  This file does not construct a whole-target nonabelian
normalized family, a Hodge correspondence, or a CS/absolute-grading lift.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthBaselineCoefficientBounds

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The same explicit positive collar for every scaled baseline reference. -/
def radius (K : Representative) : ℝ :=
  nativeCollarCommonRadius K (collarExtensionInnerRadius K)

theorem radius_pos (K : Representative) : 0 < radius K :=
  nativeCollarCommonRadius_pos K _ (collarExtensionInnerRadius_pos K)

theorem radius_le_inner (K : Representative) : radius K ≤ innerRadius K :=
  nativeCollarCommonRadius_le_inner K _

variable {K : Representative} {b : Complement K} {m : ℕ} {hm : 2 ≤ m}
  {e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m}
  (D : BirthAbelianBaseline K b m hm e)

/-- Literal scalar multiple of the retained physical form. -/
def reference (omega : ℝ) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  flatAbelianReference K D.form (birthReferenceFrequency m) omega

theorem reference_mem_su2 (omega : ℝ) (x : Complement K)
    (v : TangentSpace (𝓡 3) x) : reference D omega x v ∈ su2 :=
  flatAbelianReference_mem_su2 K D.form D.mem_su2 _ omega x v

theorem reference_smooth (omega : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => reference D omega z.proj z.2) :=
  flatAbelianReference_contMDiff K D.form D.smooth _ omega

/-- Every full longitude mode is retained, including its real period. -/
def referenceBeta (omega : ℝ) : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  flatAbelianReferenceBeta D.beta (birthReferenceFrequency m) omega

theorem referenceBeta_smooth (omega : ℝ) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => referenceBeta D omega z.proj z.2) := by
  have hc : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 1) Circle => omega / birthReferenceFrequency m) :=
    contMDiff_const
  exact hc.smul D.beta_smooth

@[simp] theorem reference_birth : reference D (birthReferenceFrequency m) = D.form :=
  D.reference_birth

@[simp] theorem referenceBeta_birth : referenceBeta D (birthReferenceFrequency m) = D.beta :=
  flatAbelianReferenceBeta_birth D.beta _ (birthReferenceFrequency_pos m hm).ne'

/-- The original source pullback identity supplies a native collar for D itself. -/
theorem baseline_collar :
    NativeCollarNormalForm K D.form (birthReferenceFrequency m) D.beta (radius K) :=
  nativeCollarNormalForm_of_sourcePullback K D.form _ D.beta
    (collarExtensionInnerRadius K) (radius K) (radius_le_inner K)
    (nativeCollarCommonRadius_le_source K _) D.collar

/-- The native collar is derived for every real residue without deleting beta. -/
theorem reference_collar (omega : ℝ) :
    NativeCollarNormalForm K (reference D omega) omega (referenceBeta D omega) (radius K) :=
  nativeCollarNormalForm_of_sourcePullback K (reference D omega) omega (referenceBeta D omega)
    (collarExtensionInnerRadius K) (radius K) (radius_le_inner K)
    (nativeCollarCommonRadius_le_source K _) (D.reference_smaller_collar omega)

/-- The actual R_omega - Theta_omega coefficient in the unchanged patched cone. -/
def coefficient (nu : ℝ) (z₀ : Circle) (omega : ℝ) : Complement K → RealForm :=
  nativeDifferenceCoefficient K (referenceConnection K omega) (reference D omega)
    (referenceConnection_mem_su2 K omega) (reference_mem_su2 D omega)
    (referenceConnection_contMDiff K omega) (reference_smooth D omega) nu z₀

theorem coefficient_continuous {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) :
    Continuous (coefficient D nu z₀ omega) :=
  nativeDifferenceCoefficient_continuous K _ _ _ _ _ _ hnu.ne' z₀

/-- Smooth same-residue collars produce the global physical bound themselves. -/
theorem coefficient_global_bound {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Complement K, ‖coefficient D nu z₀ omega x‖ ≤ C := by
  exact native_sameHolonomy_difference_global_bound K hnu z₀
    (reference D omega) (referenceConnection K omega)
    (reference_mem_su2 D omega) (referenceConnection_mem_su2 K omega)
    (reference_smooth D omega) (referenceConnection_contMDiff K omega)
    omega (referenceBeta D omega) 0 (referenceBeta_smooth D omega) contMDiff_const
    (radius K) (radius_pos K) (reference_collar D omega)
    (fun x hx v => native_reference_normalForm K omega x (hx.trans_le (radius_le_inner K)) v)

/-- The complete form difference scales exactly; it is generally nonzero at birth. -/
theorem reference_difference_scale (omega : ℝ) :
    reference D omega - referenceConnection K omega =
      (omega / birthReferenceFrequency m) •
        (D.form - referenceConnection K (birthReferenceFrequency m)) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change (omega / birthReferenceFrequency m) • D.form x v - referenceConnection K omega x v =
    (omega / birthReferenceFrequency m) •
      (D.form x v - referenceConnection K (birthReferenceFrequency m) x v)
  rw [native_referenceConnection_scale K omega, native_referenceConnection_scale K (birthReferenceFrequency m),
    smul_sub, smul_smul, div_mul_cancel₀ omega (birthReferenceFrequency_pos m hm).ne']

private theorem matrix_difference_scale (omega : ℝ) (x : Complement K)
    (v : TangentSpace (𝓡 3) x) :
    nativeMatrixOneForm K (reference D omega) (reference_mem_su2 D omega) x v -
        nativeMatrixOneForm K (referenceConnection K omega) (referenceConnection_mem_su2 K omega) x v =
      (omega / birthReferenceFrequency m) •
        (nativeMatrixOneForm K (reference D (birthReferenceFrequency m))
            (reference_mem_su2 D (birthReferenceFrequency m)) x v -
          nativeMatrixOneForm K (referenceConnection K (birthReferenceFrequency m))
            (referenceConnection_mem_su2 K (birthReferenceFrequency m)) x v) := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix _ = toMatrix _
  simp only [map_sub, map_smul, nativeMatrixOneForm_toMatrix]
  change (omega / birthReferenceFrequency m) • D.form x v - referenceConnection K omega x v =
    (omega / birthReferenceFrequency m) •
      ((birthReferenceFrequency m / birthReferenceFrequency m) • D.form x v -
        referenceConnection K (birthReferenceFrequency m) x v)
  rw [div_self (birthReferenceFrequency_pos m hm).ne', one_smul,
    native_referenceConnection_scale K omega, native_referenceConnection_scale K (birthReferenceFrequency m),
    smul_sub, smul_smul, div_mul_cancel₀ omega (birthReferenceFrequency_pos m hm).ne']

/-- Keep finite row extensionality abstract, so native-specific proof terms
are not duplicated under four dependent finite case eliminators. -/
private theorem realForm_ext_four_rows (f g : RealForm)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) :
    f = g := by
  apply PiLp.ext
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- All four physical coefficient rows retain the exact scalar identity. -/
theorem coefficient_scale (nu : ℝ) (z₀ : Circle) (omega : ℝ) (x : Complement K) :
    coefficient D nu z₀ omega x =
      (omega / birthReferenceFrequency m) • coefficient D nu z₀ (birthReferenceFrequency m) x := by
  unfold coefficient nativeDifferenceCoefficient
  rw [nativeDifferenceExtended_coordinates, nativeDifferenceExtended_coordinates]
  apply realForm_ext_four_rows
  · change (0 : HilbertSU2) = (omega / birthReferenceFrequency m) • 0
    rw [smul_zero]
  all_goals exact matrix_difference_scale D omega x _

/-- One derived birth bound controls every real residue and every difference. -/
theorem exists_coefficient_control {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ omega : ℝ, ∀ x : Complement K,
        ‖coefficient D nu z₀ omega x‖ ≤ |omega / birthReferenceFrequency m| * C) ∧
      (∀ omega omega' : ℝ, ∀ x : Complement K,
        ‖coefficient D nu z₀ omega' x - coefficient D nu z₀ omega x‖ ≤
          |(omega' - omega) / birthReferenceFrequency m| * C) := by
  obtain ⟨C, hC, hbound⟩ := coefficient_global_bound D hnu z₀ (birthReferenceFrequency m)
  refine ⟨C, hC, ?_, ?_⟩
  · intro omega x
    rw [coefficient_scale D nu z₀ omega x, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)
  · intro omega omega' x
    rw [coefficient_scale D nu z₀ omega' x, coefficient_scale D nu z₀ omega x,
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hs : omega' / birthReferenceFrequency m - omega / birthReferenceFrequency m =
        (omega' - omega) / birthReferenceFrequency m := by ring
    rw [hs]
    exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)

/-- A single actual spatial-sup Lipschitz constant is produced from the baseline. -/
theorem exists_coefficient_lipschitz {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ omega omega' : ℝ, ∀ x : Complement K,
      ‖coefficient D nu z₀ omega' x - coefficient D nu z₀ omega x‖ ≤ L * |omega' - omega| := by
  obtain ⟨C, hC, _, hdiff⟩ := exists_coefficient_control D hnu z₀
  refine ⟨C / |birthReferenceFrequency m|, div_nonneg hC (abs_nonneg _), ?_⟩
  intro omega omega' x
  calc
    _ ≤ |(omega' - omega) / birthReferenceFrequency m| * C := hdiff omega omega' x
    _ = (C / |birthReferenceFrequency m|) * |omega' - omega| := by
      rw [abs_div]
      ring

/-- Uniform modulus on the actual physical coefficient, with all spatial points. -/
theorem coefficient_uniform_modulus {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ omega omega' : ℝ,
      |omega' - omega| < d → ∀ x : Complement K,
        ‖coefficient D nu z₀ omega' x - coefficient D nu z₀ omega x‖ < ε := by
  obtain ⟨L, hL, hbound⟩ := exists_coefficient_lipschitz D hnu z₀
  intro ε hε
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro omega omega' hsmall x
  have hden : 0 < L + 1 := by positivity
  have hmul : |omega' - omega| * (L + 1) < ε := (lt_div_iff₀ hden).mp hsmall
  have h := hbound omega omega' x
  nlinarith [abs_nonneg (omega' - omega)]

/-- Literal comparison of the original minimal domains, without a domain input. -/
theorem reference_minimal_domain_eq_analytic {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (omega : ℝ) :
    (minimalHessian K hnu z₀ (reference D omega)
      (reference_mem_su2 D omega) (reference_smooth D omega)).domain =
      (minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain :=
  (native_collared_minimal_domain_eq_reference K hnu z₀ (reference D omega)
    (reference_mem_su2 D omega) (reference_smooth D omega) omega
    (referenceBeta D omega) (referenceBeta_smooth D omega) (radius K) (radius_pos K)
    (reference_collar D omega)).symm

/-- The actual D.form domain is the same domain for the entire scaled reference
interval on a single fixed cone.  The original full-beta operators are retained. -/
theorem reference_common_minimal_domain {nu upper omega : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (hupper : upper < 1 / 2)
    (homega : omega ∈ Icc (birthReferenceFrequency m) upper)
    (hgap : 1 < nu * boundaryGap (birthReferenceFrequency m) upper) :
    (minimalHessian K hnu z₀ D.form D.mem_su2 D.smooth).domain =
      (minimalHessian K hnu z₀ (reference D omega)
        (reference_mem_su2 D omega) (reference_smooth D omega)).domain :=
  native_common_first_domain K hnu z₀ D.form (reference D omega)
    D.mem_su2 (reference_mem_su2 D omega) D.smooth (reference_smooth D omega)
    (birthReferenceFrequency_pos m hm) hupper ⟨le_rfl, homega.1.trans homega.2⟩ homega hgap
    D.beta (referenceBeta D omega) D.beta_smooth (referenceBeta_smooth D omega)
    (radius K) (radius K) (radius_pos K) (radius_pos K)
    (baseline_collar D) (reference_collar D omega)

end KnotHolonomy.Handoff20261011.BirthBaselineCoefficientBounds
