import KnotHolonomy.Handoff20261011.NativeCollarFromBaseline
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity

/-!
Joint parameter/spatial-tangent smoothness of the actual normalized birth
family. The spatial derivative of the joint smooth matrix gauge is obtained
from its actual full product derivative at the horizontal tangent (v,0).
No regularity of the desired transformed family is assumed as a certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

namespace KnotHolonomy.Handoff20261011

section ProductSpatialDerivative
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ V H) (J : ModelWithCorners ℝ W H')
  {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
  [ChartedSpace H M] [ChartedSpace H' T]
  [IsManifold I ∞ M] [IsManifold J ∞ T]

/-- A spatial tangent is inserted in the genuine product tangent with zero
parameter tangent. This uses the existing product tangent equivalence. -/
def spatialHorizontalTangent (z : TangentBundle I M × T) :
    TangentBundle (I.prod J) (M × T) :=
  (equivTangentBundleProd I M J T).symm
    (z.1, (⟨z.2, 0⟩ : TangentBundle J T))

theorem spatialHorizontalTangent_contMDiff :
    ContMDiff (I.tangent.prod J) (I.prod J).tangent ∞
      (spatialHorizontalTangent I J (M := M) (T := T)) := by
  have hzero : ContMDiff J J.tangent ∞
      (fun t : T => (⟨t, 0⟩ : TangentBundle J T)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace J : T → Type _)
  have he : ContMDiff (I.tangent.prod J.tangent) (I.prod J).tangent ∞
      (equivTangentBundleProd I M J T).symm :=
    contMDiff_equivTangentBundleProd_symm
  exact he.comp (contMDiff_fst.prodMk (hzero.comp contMDiff_snd))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chain rule along the actual constant-parameter inclusion computes the
partial spatial derivative; no externally specified derivative is used. -/
theorem spatialSlice_mvfderiv_eq (σ : M × T → F) (x : M) (t : T)
    (hσ : MDifferentiableAt (I.prod J) 𝓘(ℝ, F) σ (x, t)) (v : TangentSpace I x) :
    mvfderiv I (fun y => σ (y, t)) x v =
      mvfderiv (I.prod J) σ (x, t) (v, 0) := by
  have hc := congrArg (fun L : TangentSpace I x →L[ℝ] F => L v)
    (mvfderiv_comp x hσ (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  simpa only [id_eq, mfderiv_prod_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, Function.comp_def] using! hc

/-- Joint smoothness of the genuine full derivative, restricted through the
smooth horizontal tangent insertion, proves joint spatial derivative evaluation. -/
theorem spatialSlice_mvfderiv_joint_contMDiff (σ : M × T → F)
    (hσ : ContMDiff (I.prod J) 𝓘(ℝ, F) ∞ σ) :
    ContMDiff (I.tangent.prod J) 𝓘(ℝ, F) ∞
      (fun z : TangentBundle I M × T => mvfderiv I (fun y => σ (y, z.2)) z.1.proj z.1.2) := by
  have hfull := mvfderiv_evaluation_contMDiff (I.prod J) σ hσ
  have hh := hfull.comp (spatialHorizontalTangent_contMDiff I J (M := M) (T := T))
  convert hh using 1
  funext z
  exact spatialSlice_mvfderiv_eq I J σ z.1.proj z.2
    ((hσ (z.1.proj, z.2)).mdifferentiableAt (by simp)) z.1.2

/-- The ordinary full-SU2 gauge action preserves joint tangent evaluation
regularity. The gauge derivative term is produced from the actual joint gauge. -/
theorem manifoldGaugeTransform_family_joint_contMDiff
    (A : T → TangentMatrixForm I (M := M)) (G : M × T → SU2)
    (hA : ContMDiff (I.tangent.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M × T => A z.2 z.1.proj z.1.2))
    (hG : ContMDiff (I.prod J) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2))) :
    ContMDiff (I.tangent.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M × T =>
        manifoldGaugeTransform I (A z.2) (fun y => G (y, z.2)) z.1.proj z.1.2) := by
  have hb : ContMDiff (I.tangent.prod J) (I.prod J) ∞
      (fun z : TangentBundle I M × T => (z.1.proj, z.2)) :=
    ((Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_fst).prodMk contMDiff_snd
  have hg := hG.comp hb
  have hi := (su2Inverse_contMDiff (I.prod J) G hG).comp hb
  have hd := spatialSlice_mvfderiv_joint_contMDiff I J (fun z => (G z : Matrix2)) hG
  simp only [manifoldGaugeTransform_apply]
  convert (matrix_contMDiff_mul (I.tangent.prod J)
    (matrix_contMDiff_mul (I.tangent.prod J) hg hA) hi).sub
    (matrix_contMDiff_mul (I.tangent.prod J) hd hi) using 1 <;> rfl

end ProductSpatialDerivative

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Reparameterize the constructed original family from the caller's same
literal baseline, and apply its actually constructed jointly smooth gauge. -/
theorem baselineBirthNativeNormalizedFamily_joint_contMDiff
    (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m)
    (D : BirthAbelianBaseline K b m hm e)
    (S : TopologicalSpace.Opens ℝ) (f : S → birthParameterOpen m hm)
    (G : Complement K × S → SU2)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hG : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2))) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × S =>
        baselineBirthNativeNormalizedFamily K b p m hm e D S f G z.2 z.1.proj z.1.2) := by
  have hA : ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × S =>
        baselineBirthOriginalForm K b p m hm e D (f z.2) z.1.proj z.1.2) :=
    (baselineBirthOriginalForm_joint_contMDiff K b p m hm e D).comp
      (f := fun z : TangentBundle (𝓡 3) (Complement K) × S => (z.1, f z.2))
      (contMDiff_fst.prodMk (hf.comp contMDiff_snd))
  exact manifoldGaugeTransform_family_joint_contMDiff (𝓡 3) 𝓘(ℝ, ℝ)
    (fun t => baselineBirthOriginalForm K b p m hm e D (f t)) G hA hG

/-- The actual baseline/native-collar factory provides every input of the
joint regularity theorem. It also retains its original initial form and beta. -/
theorem exists_baseline_jointRegularNativeCollarGauge
    (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m)
    (D : BirthAbelianBaseline K b m hm e)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) =
      KnotHolonomy.Family.CPresentation.meridian m) :
    ∃ S : TopologicalSpace.Opens ℝ, ∃ h0 : (0 : ℝ) ∈ S,
    ∃ f : S → birthParameterOpen m hm,
    ∃ β : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ G : Complement K × S → SU2, ∃ R : ℝ,
      0 < R ∧ R ≤ innerRadius K ∧
      (∀ t, (f t).val = t.val) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
      f ⟨0, h0⟩ = birthParameterZero m hm ∧
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × S => β z.2 z.1.proj z.1.2) ∧
      β ⟨0, h0⟩ = D.beta ∧
      ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2)) ∧
      (∀ t, G (b, t) = 1) ∧
      (∀ x, G (x, ⟨0, h0⟩) = 1) ∧
      baselineBirthNativeNormalizedFamily K b p m hm e D S f G ⟨0, h0⟩ = D.form ∧
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × S =>
          baselineBirthNativeNormalizedFamily K b p m hm e D S f G z.2 z.1.proj z.1.2) ∧
      ∃ hB : ∀ t x v, baselineBirthNativeNormalizedFamily K b p m hm e D S f G t x v ∈ su2,
      ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) =>
          baselineBirthNativeNormalizedFamily K b p m hm e D S f G t z.proj z.2),
      ∃ hflat : ∀ t x,
        complementCurvature K (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t) x = 0,
        (∀ t, complementFlatHolonomy K (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
          (hB t) (hreg t) (hflat t) b = birthComplementRepresentation K b m hm e (f t)) ∧
        ∀ t : S, NativeCollarNormalForm K
          (baselineBirthNativeNormalizedFamily K b p m hm e D S f G t)
          (birthPhaseAngle m t.val / (2 * Real.pi)) (β t) R := by
  obtain ⟨S, h0, f, β, G, R, hR, hRi, hfval, hf, hf0, hβ, hβ0, hG, hGb, hG0,
    hB0, hB, hreg, hflat, hhol, hcollar⟩ :=
    exists_baseline_globalBasedNativeCollarGauge K b p m hm e D hμ
  exact ⟨S, h0, f, β, G, R, hR, hRi, hfval, hf, hf0, hβ, hβ0, hG, hGb, hG0, hB0,
    baselineBirthNativeNormalizedFamily_joint_contMDiff K b p m hm e D S f G hf hG,
    hB, hreg, hflat, hhol, hcollar⟩

end KnotHolonomy.Handoff20261011
