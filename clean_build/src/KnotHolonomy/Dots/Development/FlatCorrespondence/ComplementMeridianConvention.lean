import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeMeridianTransport

/-!
# Full-SU2 positive normal-circle convention for recovered holonomy

The loop is the literal already constructed positive normal circle. For an
actual smooth flat form whose actual tangent pullback along this circle equals
the reference angular model, genuine matrix ODE uniqueness proves the exact
full SU2 endpoint and its positive upper phase. The cutoff reference is not
assumed globally flat, and this loop is not identified with MAIN's meridian.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The actual real normal-circle curve as a native continuous map. -/
def positiveMeridianRealCurve (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) : C(ℝ, Complement K) :=
  ⟨meridianCurve K r hr hrR s, (meridianCurve_contMDiff K r hr hrR s).continuous⟩

/-- The literal positive normal circle is a genuine based loop by its proved endpoints. -/
def positiveNormalMeridianLoop (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) :
    Path (meridianCurve K r hr hrR s 0) (meridianCurve K r hr hrR s 0) :=
  (frameRealCurvePath (positiveMeridianRealCurve K r hr hrR s)).cast rfl
    (meridianCurve_isLoop K r hr hrR s).symm

/-- Its actual geometric points retain the original tube and circle orientation. -/
theorem positiveNormalMeridianLoop_actual (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) (t : I) :
    (positiveNormalMeridianLoop K r hr hrR s t : S3) =
      tubeMap K (s, r • circleCoordinates (Circle.exp (2 * Real.pi * (t : ℝ)))) :=
  meridianCurve_actual K r hr hrR s t

/-- Endpoint casts preserve the full native covering transport, with no inversion. -/
theorem parallelFrameTransport_cast
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {ι : Type*} (C : SimplyConnectedOpenCover M ι)
    (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
    (hU : ∀ i x, x ∈ C.baseSet i →
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
    (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
    {a z a' z' : M} (γ : Path.Homotopic.Quotient a z) (ha : a' = a) (hz : z' = z) :
    parallelFrameTransport C A U hU hPDE (γ.cast ha hz) = parallelFrameTransport C A U hU hPDE γ := by
  subst a'; subst z'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)

/-- Exact full recovered transport for a genuine flat A with the actual reference
pullback along the positive normal circle. This is a geometric boundary input. -/
theorem complementFlatTransport_positiveMeridian (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K) (s : Circle)
    (hmatch : ∀ t, A (meridianCurve K r hr hrR s t)
      (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) =
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t)) :
    complementFlatTransport K A hA hreg hflat
      ⟦frameRealCurvePath (positiveMeridianRealCurve K r hr hrR s)⟧ =
      deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) := by
  apply Subtype.ext
  have he := complementFlatTransport_eq_parallelSolution K A hA hreg hflat
    (positiveMeridianRealCurve K r hr hrR s)
    ((meridianCurve_contMDiff K r hr hrR s).mdifferentiable (by simp))
    (fun t => (meridianTransport omega s t : Matrix2))
    (fun t => by
      change HasDerivAt (fun t => (meridianTransport omega s t : Matrix2))
        (-(A (meridianCurve K r hr hrR s t)
          (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) *
          (meridianTransport omega s t : Matrix2))) t
      rw [hmatch t]
      exact meridianTransport_reference_hasDerivAt K omega r hr hrR hinner s t)
    (by rw [meridianTransport_zero]; rfl)
  exact he.trans (congrArg (fun g : SU2 => (g : Matrix2)) (meridianTransport_one omega s))

/-- The recovered representation has the same exact full-SU2 positive normal-circle
value, retaining the loop's actual basepoint and genuine boundary pullback premise. -/
theorem complementFlatHolonomy_positiveMeridian (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K) (s : Circle)
    (hmatch : ∀ t, A (meridianCurve K r hr hrR s t)
      (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) =
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t)) :
    complementFlatHolonomy K A hA hreg hflat (meridianCurve K r hr hrR s 0)
      (FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop K r hr hrR s⟧) =
      deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) := by
  change parallelFrameTransport _ _ _ _ _
    (Path.Homotopic.Quotient.mk ((frameRealCurvePath
      (positiveMeridianRealCurve K r hr hrR s)).cast rfl (meridianCurve_isLoop K r hr hrR s).symm)) = _
  rw [Path.Homotopic.Quotient.mk_cast, parallelFrameTransport_cast]
  exact complementFlatTransport_positiveMeridian K A hA hreg hflat omega r hr hrR hinner s hmatch

/-- The recovered actual positive normal-circle upper eigenphase is literally
exp(2π i omega), under the stated genuine boundary pullback equality. -/
theorem complementFlatHolonomy_positiveMeridian_upper (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K) (s : Circle)
    (hmatch : ∀ t, A (meridianCurve K r hr hrR s t)
      (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t) =
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (realCurveTangent (𝓡 3) (meridianCurve K r hr hrR s) t)) :
    (complementFlatHolonomy K A hA hreg hflat (meridianCurve K r hr hrR s 0)
      (FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop K r hr hrR s⟧) : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (omega : ℂ)) := by
  rw [complementFlatHolonomy_positiveMeridian K A hA hreg hflat omega r hr hrR hinner s hmatch]
  exact deckHolonomy_meridian_upper_entry omega 0

end KnotHolonomy.Dots.Development.FlatCorrespondence
