import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthFamilyBundle

/-! The actual normalized abelian baseline for the signed birth family is
constructed from the proved integer-character realization. The genuine
geometric meridian identification is retained as the explicit MAIN input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Exact full birth-endpoint holonomy, global diagonal-axis symmetry and
the genuine smaller-collar reference-plus-longitude formula are constructed
together. No initial longitude period is prescribed. -/
theorem exists_birth_normalizedBaseline (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m) :
    ∃ A0 : TangentMatrixForm (𝓡 3) (M := Complement K),
    ∃ hA0 : ∀ x v, A0 x v ∈ su2,
    ∃ hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2),
    ∃ hflat0 : ∀ x, complementCurvature K A0 x = 0,
      complementFlatHolonomy K A0 hA0 hreg0 hflat0 b =
        birthComplementRepresentation K b m hm e (birthParameterZero m hm) ∧
      (∀ x v, ∃ a : ℝ, A0 x v = a • H) ∧
      (∀ x v, A0 x v * H = H * A0 x v) ∧
      ∃ β0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β0 z.proj z.2) ∧
        ∀ (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < collarExtensionInnerRadius K →
          ∀ v : TangentSpace sourceModel x,
          manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K) x v =
            manifoldPullback sourceModel sourceModel
              (sourceReferenceForm K (birthPhaseAngle m 0 / (2 * Real.pi)))
              (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
            β0 (collarClock (innerRadius K) x)
              (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  let φ := (presentationIntegerCharacter m).comp e.toMonoidHom
  have hφ : (φ (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p))).toAdd = 1 := by
    change (presentationIntegerCharacter m (e _)).toAdd = 1
    rw [hμ, presentationIntegerCharacter_meridian]
  obtain ⟨A0, hA0, hreg0, hflat0, hhol0, hdiag, β0, hβ0, hcollar⟩ :=
    exists_global_normalized_abelianConnection K b p (birthPhaseAngle m 0 / (2 * Real.pi)) φ hφ
  refine ⟨A0, hA0, hreg0, hflat0, ?_, hdiag, ?_, β0, hβ0, hcollar⟩
  · rw [hhol0, birthComplementRepresentation_zero, birthAbelianRepresentation_eq_integerCharacter,
      MonoidHom.comp_assoc]
    congr 2
    rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), birthPhaseAngle_zero m hm]
  · intro x v
    obtain ⟨a, ha⟩ := hdiag x v
    rw [ha, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

end KnotHolonomy.Dots.Development.FlatCorrespondence
