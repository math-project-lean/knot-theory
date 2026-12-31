import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryModelsHaveTheActualPositiveMeridianOnTheirOwnCollar

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem meridian_pullbacks_agree (K : Representative) (omega : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (radius : ℝ) (hRadiusInner : radius ≤ innerRadius K)
    (hCollar : FixedCone.NativeCollarNormalForm K A omega β radius)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (hradius : r < radius)
    (s : Circle) (t : ℝ) :
    A (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) =
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) := by
  let src : ℝ → Source := radialSource r ∘ (planeToTorus ∘ meridianPlaneLift s)
  have hRadius (a : ℝ) : ‖(src a).2‖ = r :=
    (radialSource_norm r _).trans (abs_of_pos hr)
  let γ (a : ℝ) : nativeTubeSourceOpen K := ⟨src a, by
    constructor
    · change ‖(src a).2‖ < tubeRadius K
      rwa [hRadius a]
    · change (src a).2 ≠ 0
      intro hn
      exact hr.ne' (by rw [← hRadius a, hn, norm_zero])⟩
  have hSrc : ContMDiff 𝓘(ℝ, ℝ) sourceModel ∞ src :=
    (radialSource_contMDiff r).comp
      (planeToTorus_contMDiff.comp (meridianPlaneLift_contDiff s).contMDiff)
  have hGamma : ContMDiff 𝓘(ℝ, ℝ) sourceModel ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) γ).mp hSrc
  let u : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  let v : TangentSpace sourceModel (γ t) := realCurveTangent sourceModel γ t
  let inc : nativeTubeSourceOpen K → Source := fun z => (z : Source)
  have hInc : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  have hSrcDeriv := mfderiv_comp t
    ((hInc (γ t)).mdifferentiableAt (by simp)) ((hGamma t).mdifferentiableAt (by simp))
  have hTangent : nativeTubeSourceDerivativeEquiv K (γ t) v =
      mfderiv 𝓘(ℝ, ℝ) sourceModel src t u := by
    change (mfderiv sourceModel sourceModel inc (γ t))
      (mfderiv 𝓘(ℝ, ℝ) sourceModel γ t u) = _
    exact congrArg (fun L => L u) hSrcDeriv.symm
  have hConstant : (Prod.fst : Source → Circle) ∘ src = fun _ => s := by
    funext a
    exact (congrArg Prod.fst (planeToTorus_meridianPlaneLift s a))
  have hFst : MDifferentiableAt sourceModel (𝓡 1) (Prod.fst : Source → Circle) (src t) :=
    mdifferentiableAt_fst
  have hFstDeriv := mfderiv_comp t hFst ((hSrc t).mdifferentiableAt (by simp))
  rw [hConstant, mfderiv_const, mfderiv_fst] at hFstDeriv
  have hLong : (nativeTubeSourceDerivativeEquiv K (γ t) v).1 = 0 := by
    rw [hTangent]
    have hc := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) s =>
      L u) hFstDeriv.symm
    change (mfderiv 𝓘(ℝ, ℝ) sourceModel src t u).1 = 0 at hc
    exact hc
  have hNorm : ‖(γ t).1.2‖ < radius := (hRadius t).trans_lt hradius
  have hA := hCollar (γ t) hNorm v
  have hRef := FixedConeBridge.native_reference_normalForm K omega (γ t) (hNorm.trans_le hRadiusInner) v
  have hPullback : nativeTubeMatrixPullback K A (γ t) v =
      nativeTubeMatrixPullback K (referenceConnection K omega) (γ t) v := by
    rw [hA, hRef, hLong]
    simp
  have hCurve : meridianCurve K r hr hrR s = nativeTubeParam K ∘ γ := by
    funext a
    apply Subtype.ext
    rfl
  rw [hCurve]
  change A ((nativeTubeParam K ∘ γ) t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (nativeTubeParam K ∘ γ) t u) =
    referenceConnection K omega ((nativeTubeParam K ∘ γ) t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (nativeTubeParam K ∘ γ) t u)
  rw [mfderiv_comp t (((nativeTubeParam_contMDiff K) (γ t)).mdifferentiableAt (by simp))
    ((hGamma t).mdifferentiableAt (by simp))]
  exact hPullback

theorem the_native_normal_form_forces_the_actual_positive_meridian_on_the_full_permitted_subcollar :
  ∀ (K : Representative) (ν ell : ℕ), ν ≠ 0 →
  ∀ (omega : ℝ), (ν : ℝ) * omega = (ell : ℝ) →
  ∀ (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (hflat : ∀ p, complementCurvature K A.val p = 0),
    KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm K ν ell A →
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ innerRadius K ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K), r < radius →
      ∀ (s : Circle),
        let meridian := meridianCurve K r hr hrR s
        let rho := complementFlatHolonomy K A.val A.property.1 A.property.2 hflat (meridian 0)
        let mu := FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop K r hr hrR s⟧
        (∀ t : ℝ, A.val (meridian t) (realCurveTangent (𝓡 3) meridian t) =
          referenceConnection K omega (meridian t) (realCurveTangent (𝓡 3) meridian t)) ∧
        rho mu = deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) := by
  intro K ν ell hν omega hCompat A hflat hNormal
  rcases hNormal with ⟨radius, hRadius, hRadiusInner, longitude, hLongitude, hConst, hFrame⟩
  have hDescent :=
    the_same_regular_boundary_coefficients_descend_to_the_original_collar
      K ν ell hν omega hCompat A radius hRadius hRadiusInner longitude hLongitude hConst hFrame
  refine ⟨radius, hRadius, hRadiusInner, ?_⟩
  intro r hr hrR hradius s
  have hMatch := meridian_pullbacks_agree K omega A.val _ radius hRadiusInner hDescent.2.2
    r hr hrR hradius s
  exact ⟨hMatch, complementFlatHolonomy_positiveMeridian K A.val A.property.1 A.property.2
    hflat omega r hr hrR (hradius.le.trans hRadiusInner) s hMatch⟩

end KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryModelsHaveTheActualPositiveMeridianOnTheirOwnCollar
