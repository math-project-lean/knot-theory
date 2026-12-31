import KnotHolonomy.Dots.Development.FlatCorrespondence.GlobalNormalizedConnection

/-! A genuine globally normalized abelian representative with exact full SU2
holonomy and the original reference plus smooth base-circle remainder near the
knot. No singular gauge equivalence or operator-domain admission is inferred. -/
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

/-- The exact actual integer normal-circle value yields a globally smooth
flat original connection already in the required local reference-plus-base
form, with full based holonomy fixed. The base covector period is arbitrary. -/
theorem exists_global_normalized_abelianConnection (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x) (q : ℝ)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ)
    (hμ : (φ (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p))).toAdd = 1) :
    ∃ A : TangentMatrixForm (𝓡 3) (M := Complement K),
    ∃ hA : ∀ x v, A x v ∈ su2,
    ∃ hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2),
    ∃ hflat : ∀ x, complementCurvature K A x = 0,
      complementFlatHolonomy K A hA hreg hflat b = (integerMeridianPower (q * (2 * Real.pi))).comp φ ∧
      (∀ x v, ∃ a : ℝ, A x v = a • H) ∧
      ∃ β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        ∀ (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < collarExtensionInnerRadius K →
          ∀ u : TangentSpace sourceModel x,
          manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) x u =
            manifoldPullback sourceModel sourceModel (sourceReferenceForm K q)
              (fun y : collarSourceOpen (innerRadius K) => y.val) x u +
            β (collarClock (innerRadius K) x)
              (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u) • H := by
  have hm : (φ (collarBasedPositiveMeridian K b p)).toAdd = 1 := by
    rwa [collarBasedPositiveMeridian_eq_basedRadialMeridian]
  obtain ⟨B, hc, hB, hp⟩ := exists_diagonal_zeroForm_with_zero_collar_period K b p q φ hm
  refine ⟨globalCollarConnection K b B q, globalCollarConnection_su2 K b p B q hp,
    globalCollarConnection_contMDiff K b p B q hp, globalCollarConnection_flat K b p B hB q hp,
    ?_, ?_, collarLongitudinalForm K B.val, collarLongitudinalForm_contMDiff K B.val, ?_⟩
  · rw [globalCollarConnection_holonomy K b p B hB q hp]
    exact diagonalClosedForm_integer_holonomy K b p B hB φ (q * (2 * Real.pi)) hc
  · intro x v
    exact ⟨_, globalCollarConnection_diagonal K b p B hB q hp x v⟩
  · exact globalCollarConnection_reference_plus_longitude K b p B hB q hp

end KnotHolonomy.Dots.Development.FlatCorrespondence
