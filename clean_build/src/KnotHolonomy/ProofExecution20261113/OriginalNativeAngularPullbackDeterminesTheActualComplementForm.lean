import KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge
open private normalCoordinatesAndNorm normalCoframe readInverseDerivative from
  KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm

-- Every tangent at a parametrized point is the image of the actual
-- inverse differential, lifted through the open-source inclusion.
private theorem liftNativeTangent
    (k : Representative) (p : nativeTubeSourceOpen k)
    (v : TangentSpace (𝓡 3) (nativeTubeParam k p)) :
    ∃ w : TangentSpace sourceModel p,
      mfderiv sourceModel (𝓡 3) (nativeTubeParam k) p w = v ∧
      nativeTubeSourceDerivativeEquiv k p w =
        mfderiv (𝓡 3) sourceModel (tubeInverse k) (nativeTubeParam k p) v := by
  let X := mfderiv (𝓡 3) sourceModel (tubeInverse k) (nativeTubeParam k p) v
  let E := nativeTubeSourceDerivativeEquiv k p
  let w := E.symm X
  have hw : E w = X := E.apply_symm_apply X
  refine ⟨w, ?_, hw⟩
  apply tubeInverse_mfderiv_injective k (nativeTubeParam_mem_puncturedTube k p)
  exact (nativeTubeInverse_param_differential k p w).trans hw

-- First evaluate at a literal parameter image, then identify the point
-- in the complement. The inverse is used only on the punctured tube.
private theorem evaluateByInverse
    (k : Representative) (χ : ℝ → ℝ)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hpull : ∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
      nativeTubeOneFormPullback k η p v =
        χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) :
    ∀ (q : KnotHolonomy.Family.KnotComplement.Complement k), q ∈ puncturedTube k →
      ∀ v : TangentSpace (𝓡 3) q,
        η q v = χ ‖(tubeInverse k q).2‖ * sourceAngularForm (tubeInverse k q)
          (mfderiv (𝓡 3) sourceModel (tubeInverse k) q v) := by
  have hparam : ∀ (p : nativeTubeSourceOpen k)
      (v : TangentSpace (𝓡 3) (nativeTubeParam k p)),
      η (nativeTubeParam k p) v =
        χ ‖(tubeInverse k (nativeTubeParam k p)).2‖ *
          sourceAngularForm (tubeInverse k (nativeTubeParam k p))
            (mfderiv (𝓡 3) sourceModel (tubeInverse k) (nativeTubeParam k p) v) := by
    intro p v
    obtain ⟨w, hw, hw'⟩ := liftNativeTangent k p v
    have he := hpull p w
    unfold nativeTubeOneFormPullback at he
    rw [ContinuousLinearMap.comp_apply, hw] at he
    rw [tubeInverse_nativeTubeParam]
    exact he.trans (congrArg (fun z : TangentSpace sourceModel (p : Source) =>
      χ ‖p.1.2‖ * sourceAngularForm (p : Source) z) hw')
  intro q hq
  rw [← nativeTubeParam_sourceOfPoint k q hq]
  exact hparam _

-- The derivative of the angle contains the reciprocal radius. The
-- angular unit covector from the metric computation contains the radius.
private theorem evaluateProjectedAngle (z u : Model 4) (hz : normalProjection z ≠ 0) :
    NormalCone.thetaForm (normalProjection z) (normalProjection u) =
      angularCoefficient z u := by
  have hr := (normalCoordinatesAndNorm z).2.2.1
  have hn : normalRadius z ≠ 0 := by rw [← hr]; exact norm_ne_zero_iff.mpr hz
  have ha := (normalCoframe z u hz).2
  rw [NormalCone.thetaForm_eq hz, _root_.smul_apply, smul_eq_mul,
    ha, hr, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

-- In the fixed two-dimensional normal model both the base point and
-- the normal velocity can be rewritten without dependent transports.
private theorem evaluateAlongChart
    (k : Representative) (χ : ℝ → ℝ)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hinv : ∀ (q : KnotHolonomy.Family.KnotComplement.Complement k), q ∈ puncturedTube k →
      ∀ v : TangentSpace (𝓡 3) q,
        η q v = χ ‖(tubeInverse k q).2‖ * sourceAngularForm (tubeInverse k q)
          (mfderiv (𝓡 3) sourceModel (tubeInverse k) q v)) :
    ∀ (x : Model 4)
      (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k)
      (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      DifferentiableAt ℝ f x →
      c x ∈ puncturedTube k →
      tubeInverse k ∘ c =ᶠ[𝓝 x] (fun y => ((p y).1, normalProjection (f y))) →
      let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ‖(tubeInverse k (c x)).2‖ = normalRadius (f x) ∧
      ∀ u, η (c x) (Dc u) =
        χ (normalRadius (f x)) * angularCoefficient (f x) (fderiv ℝ f x u) := by
  intro x c p f hc hp hf ht he Dc
  have hz : (tubeInverse k (c x)).2 = normalProjection (f x) :=
    congrArg Prod.snd he.eq_of_nhds
  have hn := tubeInverse_normal_ne_zero k ht
  rw [hz] at hn
  have hr : ‖(tubeInverse k (c x)).2‖ = normalRadius (f x) :=
    (congrArg norm hz).trans (normalCoordinatesAndNorm (f x)).2.2.1
  refine ⟨hr, ?_⟩
  intro u
  have hu := (readInverseDerivative k x c p f hc hp hf ht he u).2
  rw [hinv (c x) ht (Dc u), hr, sourceAngularForm_eq_normalTheta]
  have hvelocity :
      ((mfderiv (𝓡 3) sourceModel (tubeInverse k) (c x) (Dc u)).2 : Model 2) =
        normalProjection (fderiv ℝ f x u) := hu
  rw [hvelocity, hz, evaluateProjectedAngle (f x) (fderiv ℝ f x u) hn]

-- A pointwise statement about nonzero values needs no regularity of χ.
-- In particular there is no assertion about the closure of the support.
theorem nativeAngularEvaluation :
    ∀ (k : Representative) (χ : ℝ → ℝ)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ),
    (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
      nativeTubeOneFormPullback k η p v =
        χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
    (∀ (q : KnotHolonomy.Family.KnotComplement.Complement k), q ∈ puncturedTube k →
      ∀ v : TangentSpace (𝓡 3) q,
        η q v = χ ‖(tubeInverse k q).2‖ * sourceAngularForm (tubeInverse k q)
          (mfderiv (𝓡 3) sourceModel (tubeInverse k) q v)) ∧
    (∀ (x : Model 4)
      (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k)
      (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      DifferentiableAt ℝ f x →
      c x ∈ puncturedTube k →
      tubeInverse k ∘ c =ᶠ[𝓝 x] (fun y => ((p y).1, normalProjection (f y))) →
      let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ‖(tubeInverse k (c x)).2‖ = normalRadius (f x) ∧
      ∀ u, η (c x) (Dc u) =
        χ (normalRadius (f x)) * angularCoefficient (f x) (fderiv ℝ f x u)) ∧
    ((∀ q, q ∉ puncturedTube k → η q = 0) →
    ∀ q, η q ≠ 0 →
      q ∈ puncturedTube k ∧
      0 < ‖(tubeInverse k q).2‖ ∧
      ‖(tubeInverse k q).2‖ < tubeRadius k ∧
      χ ‖(tubeInverse k q).2‖ ≠ 0 ∧
      (∀ r : ℝ, (∀ t, r ≤ t → χ t = 0) → ‖(tubeInverse k q).2‖ < r) ∧
      (∀ r : ℝ, (∀ t, t ≤ r → χ t = 0) → r < ‖(tubeInverse k q).2‖)) := by
  intro k χ η hpull
  have hinv := evaluateByInverse k χ η hpull
  refine ⟨hinv, evaluateAlongChart k χ η hinv, ?_⟩
  intro hout q hne
  have ht : q ∈ puncturedTube k := by
    by_contra h
    exact hne (hout q h)
  have hχ : χ ‖(tubeInverse k q).2‖ ≠ 0 := by
    intro hzero
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    change η q v = 0
    rw [hinv q ht v, hzero, zero_mul]
  refine ⟨ht, norm_pos_iff.mpr (tubeInverse_normal_ne_zero k ht),
    tubeInverse_mem_domain k ht, hχ, ?_, ?_⟩
  · intro r hcut
    exact lt_of_not_ge fun h => hχ (hcut _ h)
  · intro r hcut
    exact lt_of_not_ge fun h => hχ (hcut _ h)

end KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm
