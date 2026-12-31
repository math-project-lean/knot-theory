import KnotHolonomy.Handoff20261011.BirthGlobalGaugeFromBaseline
import KnotHolonomy.Handoff20261011.NativeCollarFromSource

/-!
The exact caller-provided abelian baseline is carried through the actual
birth family and its constructed global based gauge into the native collar.
At birth the literal form and the complete longitude covector remain D.form
and D.beta. A rich closed-period baseline may supply its actual toBaseline.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open Set Topology Filter Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence
open SingularAnalysis.FixedCone hiding H
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The actual normalized native family made from this same literal baseline. -/
def baselineBirthNativeNormalizedFamily (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m)
    (D : BirthAbelianBaseline K b m hm e)
    (S : TopologicalSpace.Opens ℝ) (f : S → birthParameterOpen m hm)
    (G : Complement K × S → SU2) :
    S → TangentMatrixForm (𝓡 3) (M := Complement K) :=
  fun t => manifoldGaugeTransform (𝓡 3)
    (baselineBirthOriginalForm K b p m hm e D (f t)) (fun y => G (y, t))

/-- Construct a based normalized native collar family from the same supplied baseline.
All initial identities and the source normal form are outputs of the actual
baseline-relative gauge factory. No native normal form or initial equality
is assumed as an additional input. -/
theorem exists_baseline_globalBasedNativeCollarGauge (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m)
    (D : BirthAbelianBaseline K b m hm e)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) =
      KnotHolonomy.Family.CPresentation.meridian m) :
    ∃ S : TopologicalSpace.Opens ℝ, ∃ h0 : (0 : ℝ) ∈ S,
    ∃ f : S → birthParameterOpen m hm,
    ∃ beta : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ G : Complement K × S → SU2, ∃ R : ℝ,
      0 < R ∧ R ≤ innerRadius K ∧
      (∀ t, (f t).val = t.val) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
      f ⟨0, h0⟩ = birthParameterZero m hm ∧
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × S => beta z.2 z.1.proj z.1.2) ∧
      beta ⟨0, h0⟩ = D.beta ∧
      ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z => (G z : Matrix2)) ∧
      (∀ t, G (b, t) = 1) ∧
      (∀ x, G (x, ⟨0, h0⟩) = 1) ∧
      baselineBirthNativeNormalizedFamily K b p m hm e D S f G ⟨0, h0⟩ = D.form ∧
      ∃ hB : ∀ t x v, baselineBirthNativeNormalizedFamily K b p m hm e D S f G t x v ∈ su2,
      ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) =>
          baselineBirthNativeNormalizedFamily K b p m hm e D S f G t z.proj z.2),
      ∃ hflat : ∀ t x,
        complementCurvature K (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t) x = 0,
        (∀ t, complementFlatHolonomy K
          (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
          (hB t) (hreg t) (hflat t) b =
          birthComplementRepresentation K b m hm e (f t)) ∧
        ∀ t : S,
          NativeCollarNormalForm K
            (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
            (birthPhaseAngle m t.val / (2 * Real.pi)) (beta t) R := by
  obtain ⟨S, h0, f, beta, G, rho, hrho, hfval, hf, hf0, hbeta, hbeta0,
    hG, hGb, hG0, hsource⟩ :=
    exists_baseline_globalBasedCollarGauge K b p m hm e D hμ
  have hGt (t : S) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (G (y, t) : Matrix2)) :=
    hG.comp (contMDiff_id.prodMk contMDiff_const)
  have hB : ∀ t x v,
      baselineBirthNativeNormalizedFamily K b p m hm e D S f G t x v ∈ su2 := by
    intro t x v
    exact manifoldGaugeTransform_mem_su2 (𝓡 3)
      (baselineBirthOriginalForm K b p m hm e D (f t)) (fun y => G (y, t)) x v
      (baselineBirthOriginalForm_mem_su2 K b p m hm e D (f t) x v)
      ((hGt t x).mdifferentiableAt (by simp))
  have hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        baselineBirthNativeNormalizedFamily K b p m hm e D S f G t z.proj z.2) := by
    intro t
    exact manifoldGaugeTransform_contMDiff (𝓡 3)
      (baselineBirthOriginalForm K b p m hm e D (f t)) (fun y => G (y, t))
      (baselineBirthOriginalForm_contMDiff K b p m hm e D (f t)) (hGt t)
  have hflat : ∀ t x,
      complementCurvature K (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t) x = 0 := by
    intro t x
    exact BirthGlobalGauge.globalNormalizedMember_flat K
      (baselineBirthOriginalForm K b p m hm e D (f t))
      (baselineBirthOriginalForm_mem_su2 K b p m hm e D (f t))
      (baselineBirthOriginalForm_contMDiff K b p m hm e D (f t))
      (baselineBirthOriginalForm_flat K b p m hm e D (f t))
      (fun y => G (y, t)) (hGt t) x
  refine ⟨S, h0, f, beta, G, nativeCollarCommonRadius K rho,
    nativeCollarCommonRadius_pos K rho hrho, nativeCollarCommonRadius_le_inner K rho,
    hfval, hf, hf0, hbeta, hbeta0, hG, hGb, hG0, ?_, hB, hreg, hflat, ?_, ?_⟩
  · exact baselineBirthNormalizedForm_initial K b p m hm e D S h0 f hf0 G hG0
  · intro t
    calc
      complementFlatHolonomy K
          (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
          (hB t) (hreg t) (hflat t) b =
          complementFlatHolonomy K (baselineBirthOriginalForm K b p m hm e D (f t))
            (baselineBirthOriginalForm_mem_su2 K b p m hm e D (f t))
            (baselineBirthOriginalForm_contMDiff K b p m hm e D (f t))
            (baselineBirthOriginalForm_flat K b p m hm e D (f t)) b :=
        BirthGlobalGauge.globalNormalizedMember_holonomy K b
          (baselineBirthOriginalForm K b p m hm e D (f t))
          (baselineBirthOriginalForm_mem_su2 K b p m hm e D (f t))
          (baselineBirthOriginalForm_contMDiff K b p m hm e D (f t))
          (baselineBirthOriginalForm_flat K b p m hm e D (f t))
          (fun y => G (y, t)) (hGt t) (hGb t)
      _ = birthComplementRepresentation K b m hm e (f t) :=
        baselineBirthOriginalForm_holonomy K b p m hm e D (f t)
  · intro t
    exact nativeCollarNormalForm_of_sourcePullback K
      (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
      (birthPhaseAngle m t.val / (2 * Real.pi)) (beta t) rho
      (nativeCollarCommonRadius K rho) (nativeCollarCommonRadius_le_inner K rho)
      (nativeCollarCommonRadius_le_source K rho) (hsource t)

end KnotHolonomy.Handoff20261011
