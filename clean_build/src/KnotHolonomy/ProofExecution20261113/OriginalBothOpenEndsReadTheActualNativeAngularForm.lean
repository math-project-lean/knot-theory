import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm
import KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndMetricHasTheExactTubeFormula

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
open OriginalNativeAngularPullbackDeterminesTheActualComplementForm
open private spatialLift inverseCoordinates from
  KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndMetricHasTheExactTubeFormula

namespace KnotHolonomy.ProofExecution20261113.OriginalBothOpenEndsReadTheActualNativeAngularForm

-- A covector is evaluated in its own tangent space. Only the equality
-- between the two tangent representatives is stated in the model.
private theorem transportEvaluation
    (k : Representative)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (a b : KnotHolonomy.Family.KnotComplement.Complement k)
    (hab : a = b)
    (v : TangentSpace (𝓡 3) a) (w : TangentSpace (𝓡 3) b)
    (hvw : (v : Model 3) = w) :
    η b w = η a v := by
  subst b
  exact congrArg (η a) hvw.symm

-- No spanning assertion for the derivative of Y is needed to show
-- vanishing of the whole spatial covector at a zero of the cutoff.
private theorem vanishAtZero
    (k : Representative) (χ : ℝ → ℝ)
    (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hinv : ∀ (q : KnotHolonomy.Family.KnotComplement.Complement k), q ∈ puncturedTube k →
      ∀ v : TangentSpace (𝓡 3) q,
        η q v = χ ‖(tubeInverse k q).2‖ * sourceAngularForm (tubeInverse k q)
          (mfderiv (𝓡 3) sourceModel (tubeInverse k) q v))
    (q : KnotHolonomy.Family.KnotComplement.Complement k)
    (ht : q ∈ puncturedTube k)
    (z : Model 4) (hr : ‖(tubeInverse k q).2‖ = normalRadius z)
    (hz : χ (normalRadius z) = 0) : η q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change η q v = 0
  rw [hinv q ht v, hr, hz, zero_mul]

-- The lift chosen near x agrees with the actual boundary point at x.
-- Its velocity is the spatial component defined using the inverse
-- differential of the open inclusion. Both statements use the same c.
private theorem actualSpatialGerm
    {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4) :
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x →
    DifferentiableAt ℝ f x →
    Y =ᶠ[𝓝 x] (fun y => (tubeMap k ((p y).1, normalProjection (f y)), (p y).2)) →
    ∀ hp : openEndMap (d := d) e (Y x) ∉ range (Completion.surfaceMap d),
    ‖normalProjection (f x)‖ < tubeRadius k →
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let q := endBoundaryPoint G e (Y x) hp
    ∃ c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k,
      c x = q ∧
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x ∧
      c x ∈ puncturedTube k ∧
      (tubeInverse k ∘ c =ᶠ[𝓝 x] fun y => ((p y).1, normalProjection (f y))) ∧
      ∀ u : Model 4, (mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) : Model 3) =
          endSpatialVector G e (Y x) hp (DY u) := by
  intro G k hY hf he hp hr DY q
  obtain ⟨c, hcx, hc, hdc, hvel⟩ := spatialLift k x Y hY q rfl
  obtain ⟨hm, hi⟩ := inverseCoordinates k x Y p f c hc hf he hr
  exact ⟨c, hcx, hdc, hm, hi, hvel⟩

-- The end label is arbitrary. The result is valid all the way to
-- the open tube bound and does not use a metric patch radius.
theorem actualOpenEndAngularEvaluation :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    ∀ (χ : ℝ → ℝ) (η : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
      TangentSpace (𝓡 3) q →L[ℝ] ℝ),
    (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
      nativeTubeOneFormPullback k η p v =
        χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    Y =ᶠ[𝓝 x] (fun y => (tubeMap k ((p y).1, normalProjection (f y)), (p y).2)) →
    ∀ hp : openEndMap (d := d) e (Y x) ∉ range (Completion.surfaceMap d),
    ‖normalProjection (f x)‖ < tubeRadius k →
    let DY := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let q := endBoundaryPoint G e (Y x) hp
    q ∈ puncturedTube k ∧
    tubeInverse k q = ((p x).1, normalProjection (f x)) ∧
    ‖(tubeInverse k q).2‖ = normalRadius (f x) ∧
    0 < normalRadius (f x) ∧
    (χ (normalRadius (f x)) = 0 → η q = 0) ∧
    ∀ u, η q (endSpatialVector G e (Y x) hp (DY u)) =
      χ (normalRadius (f x)) * angularCoefficient (f x) (fderiv ℝ f x u) := by
  intro K d e x Y p f G k χ η hpull hY hP hf he hp hr DY q
  obtain ⟨c, hcx, hdc, hm, hi, hvel⟩ :=
    actualSpatialGerm d e x Y p f hY hf he hp hr
  obtain ⟨hinv, hchart, _⟩ := nativeAngularEvaluation k χ η hpull
  obtain ⟨hnorm, heval⟩ := hchart x c p f hdc hP hf hm hi
  change c x = q at hcx
  have hq : q ∈ puncturedTube k := by
    rw [← hcx]
    exact hm
  have hcoords : tubeInverse k q = ((p x).1, normalProjection (f x)) := by
    rw [← hcx]
    exact hi.eq_of_nhds
  have hrad : ‖(tubeInverse k q).2‖ = normalRadius (f x) := by
    rw [← hcx]
    exact hnorm
  have hpos : 0 < normalRadius (f x) := by
    rw [← hrad]
    exact norm_pos_iff.mpr (tubeInverse_normal_ne_zero k hq)
  refine ⟨hq, hcoords, hrad, hpos, vanishAtZero k χ η hinv q hq (f x) hrad, ?_⟩
  intro u
  let Dc := fun w => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  let V := endSpatialVector G e (Y x) hp (DY u)
  have hslot : (Dc u : Model 3) = V := hvel u
  exact (transportEvaluation k η (c x) q hcx (Dc u) V hslot).trans (heval u)

end KnotHolonomy.ProofExecution20261113.OriginalBothOpenEndsReadTheActualNativeAngularForm
