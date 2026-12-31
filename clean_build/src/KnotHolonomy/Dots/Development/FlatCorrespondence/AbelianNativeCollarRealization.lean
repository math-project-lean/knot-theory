import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeGaugeIdentity
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianFlatRealization

/-! Actual diagonal integer-character realization with its constructed native
collar normal form. The sole peripheral input is the actual additive positive
normal character value. Singular-domain admission and general irreducible
family realization remain separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)

/-- Exact full SU2 holonomy for any of the genuinely constructed original
diagonal forms carrying the specified native integer period cocycle. -/
theorem diagonalClosedForm_integer_holonomy
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ) (θ : ℝ)
    (hc : zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ (-θ)) :
    complementFlatHolonomy K (su2FormToMatrix (𝓡 3) B.val) (fun x v => (B.val x v).property)
      (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val)
      (diagonalClosedForm_flat K B hB) b = (integerMeridianPower θ).comp φ := by
  apply MonoidHom.ext
  intro γ
  rw [diagonalClosedForm_holonomy K b p B hB γ, hc, integerDiagonalPeriodCocycle_apply, map_smul]
  have hH : SU2Coordinates.diagonalProjection diagonalLie = 1 := rfl
  rw [hH]
  change Family.SU2Characters.meridian (-((-θ * integerCharacterReal φ γ) * 1)) =
    Family.SU2Characters.meridian θ ^ (φ γ).toAdd
  simp only [mul_one, neg_mul, neg_neg, integerCharacterReal]
  exact meridian_int_mul θ (φ γ).toAdd

include b p in
/-- The actual full SU2 normalizing gauge is genuinely matrix-smooth on the
actual open source, as needed by the existing native gauge APIs. -/
theorem collarNativeNormalizingGauge_contMDiff
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (q : ℝ) (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff sourceModel 𝓘(ℝ, Matrix2) ∞
      (fun x : collarSourceOpen (innerRadius K) => (collarNormalizingGauge K B q x.val : Matrix2)) :=
  meridianMatrix_contDiff.contMDiff.comp (collarNativeNormalizingFunction_contMDiff K b p B q hperiod)

/-- A genuine original smooth flat diagonal connection realizes the supplied
integer character and has a constructed smooth full-SU2 collar normalization.
The actual based normal character value is explicit; no longitude condition,
weighted gauge membership or singular operator domain is assumed or concluded. -/
theorem exists_abelianFlatConnection_with_nativeCollar (q : ℝ)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ)
    (hμ : (φ (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p))).toAdd = 1) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
    ∃ hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0,
      zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ (-(q * (2 * Real.pi))) ∧
      (∀ x, complementCurvature K (su2FormToMatrix (𝓡 3) B.val) x = 0) ∧
      complementFlatHolonomy K (su2FormToMatrix (𝓡 3) B.val) (fun x v => (B.val x v).property)
        (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val)
        (diagonalClosedForm_flat K B hB) b = (integerMeridianPower (q * (2 * Real.pi))).comp φ ∧
      ContMDiff sourceModel 𝓘(ℝ, Matrix2) ∞
        (fun x : collarSourceOpen (innerRadius K) => (collarNormalizingGauge K B q x.val : Matrix2)) ∧
      ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => collarLongitudinalForm K B.val z.proj z.2) ∧
      ∀ (x : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel x),
        manifoldGaugeTransform sourceModel
          (manifoldPullback sourceModel (𝓡 3) (su2FormToMatrix (𝓡 3) B.val) (collarTubeMap K))
          (fun y : collarSourceOpen (innerRadius K) => collarNormalizingGauge K B q y.val) x u =
          manifoldPullback sourceModel sourceModel (sourceReferenceForm K q)
            (fun y : collarSourceOpen (innerRadius K) => y.val) x u +
          collarLongitudinalForm K B.val (collarClock (innerRadius K) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u) • H := by
  have hm : (φ (collarBasedPositiveMeridian K b p)).toAdd = 1 := by
    rwa [collarBasedPositiveMeridian_eq_basedRadialMeridian]
  obtain ⟨B, hc, hB, hp⟩ := exists_diagonal_zeroForm_with_zero_collar_period K b p q φ hm
  exact ⟨B, hB, hc, diagonalClosedForm_flat K B hB,
    diagonalClosedForm_integer_holonomy K b p B hB φ (q * (2 * Real.pi)) hc,
    collarNativeNormalizingGauge_contMDiff K b p B q hp, collarLongitudinalForm_contMDiff K B.val,
    collarNativeGauge_reference_plus_longitude K b p B hB q hp⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
