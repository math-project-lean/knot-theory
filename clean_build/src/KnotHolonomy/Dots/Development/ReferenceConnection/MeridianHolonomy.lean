import KnotHolonomy.Dots.Development.ReferenceConnection.RadialTransport

/-!
# Actual prescribed meridional holonomy of the global reference form

The loop lies in the fixed open complement and is literally the positively
oriented normal circle in the actual tube. A genuine identity-initial SU(2)
solution of its actual reference-form ODE has endpoint exp(2π i omega) on the
upper eigenline, with the original negative-connection convention. This says
nothing about global flatness or irreducible representation realization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport

/-- A genuine lifted positive meridian at fixed knot-clock value. The argument
is only a fixed initial lift; no global smooth argument function is assumed. -/
def meridianPlaneLift (s : Circle) (t : ℝ) : Plane :=
  (2 * Real.pi * t, Complex.arg (s : ℂ))

theorem meridianPlaneLift_contDiff (s : Circle) : ContDiff ℝ ∞ (meridianPlaneLift s) :=
  (contDiff_const.mul contDiff_id).prodMk contDiff_const

@[simp] theorem meridianPlaneLift_zero (s : Circle) :
    meridianPlaneLift s 0 = (0, Complex.arg (s : ℂ)) := by simp [meridianPlaneLift]

/-- The endpoint is exactly the positive meridian deck generator. -/
theorem meridianPlaneLift_one (s : Circle) :
    meridianPlaneLift s 1 = meridianPlaneLift s 0 + deckEmbedding (1, 0) := by
  ext <;> simp [meridianPlaneLift, deckEmbedding]

/-- The projection is the literal fixed-longitude positive normal circle. -/
theorem planeToTorus_meridianPlaneLift (s : Circle) (t : ℝ) :
    planeToTorus (meridianPlaneLift s t) = (s, Circle.exp (2 * Real.pi * t)) := by
  apply Prod.ext
  · exact Circle.exp_arg s
  · rfl

/-- The actual small meridional curve lies in the fixed open complement. -/
def meridianCurve (K : Representative) (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (s : Circle) : ℝ → Complement K :=
  radialLiftedCurve K r hr hrR (meridianPlaneLift s)

/-- The actual embedded geometric formula, using the original normal frame coordinates. -/
theorem meridianCurve_actual (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) (t : ℝ) :
    (meridianCurve K r hr hrR s t : S3) =
      tubeMap K (s, r • circleCoordinates (Circle.exp (2 * Real.pi * t))) := by
  change tubeMap K (radialSource r (planeToTorus (meridianPlaneLift s t))) = _
  rw [planeToTorus_meridianPlaneLift]
  rfl

theorem meridianCurve_contMDiff (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (meridianCurve K r hr hrR s) :=
  radialLiftedCurve_contMDiff K r hr hrR _ (meridianPlaneLift_contDiff s)

/-- The geometric curve is an actual loop in the actual complement. -/
theorem meridianCurve_isLoop (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) :
    meridianCurve K r hr hrR s 1 = meridianCurve K r hr hrR s 0 := by
  change radialTubePoint K r hr hrR (planeToTorus (meridianPlaneLift s 1)) =
    radialTubePoint K r hr hrR (planeToTorus (meridianPlaneLift s 0))
  rw [meridianPlaneLift_one, planeToTorus_deck]

/-- The existing genuine SU(2) normalized transport, now along the actual meridian. -/
def meridianTransport (omega : ℝ) (s : Circle) (t : ℝ) : SU2 :=
  normalizedTransport omega 0 (meridianPlaneLift s 0) (meridianPlaneLift s t)

@[simp] theorem meridianTransport_zero (omega : ℝ) (s : Circle) : meridianTransport omega s 0 = 1 := by
  simp [meridianTransport]

/-- Its endpoint is exactly the original meridional holonomy representation value. -/
theorem meridianTransport_one (omega : ℝ) (s : Circle) :
    meridianTransport omega s 1 = deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) := by
  unfold meridianTransport
  rw [meridianPlaneLift_one]
  exact descendedTransport_deck_loop omega 0 (meridianPlaneLift s 0) (1, 0)

/-- The actual global reference form has this genuine identity-normalized
parallel solution along every sufficiently small actual meridian. -/
theorem meridianTransport_reference_parallel_equation (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (t : ℝ) :
    deriv (fun a => (meridianTransport omega s a : Matrix2)) t +
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (meridianCurve K r hr hrR s) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
        (meridianTransport omega s t : Matrix2) = 0 :=
  normalizedTransport_reference_parallel_equation K omega r hr hrR hinner _
    ((meridianPlaneLift_contDiff s).differentiable (by simp)) 0 t

/-- The positive normal-circle upper eigenphase is literally exp(2π i omega). -/
theorem meridianTransport_upper_eigenphase (omega : ℝ) (s : Circle) :
    (meridianTransport omega s 1 : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (omega : ℂ)) := by
  rw [meridianTransport_one]
  exact deckHolonomy_meridian_upper_entry omega 0

/-- The second eigenphase has the opposite sign, in the same actual SU(2) holonomy. -/
theorem meridianTransport_lower_eigenphase (omega : ℝ) (s : Circle) :
    (meridianTransport omega s 1 : Matrix2) 1 1 =
      Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I * (omega : ℂ))) := by
  rw [meridianTransport_one]
  simpa only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] using
    deckHolonomy_lower_entry omega 0 1 0

/-- Actual ODE uniqueness identifies the meridional holonomy for every differentiable
identity-initial matrix solution, not only the displayed explicit frame. -/
theorem meridianReference_holonomy_unique (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (s : Circle) (U : ℝ → Matrix2) (hU : Differentiable ℝ U) (hinit : U 0 = 1)
    (hODE : ∀ t : ℝ, deriv U t +
      referenceConnection K omega (meridianCurve K r hr hrR s t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (meridianCurve K r hr hrR s) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) * U t = 0) :
    U 1 = (deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) : Matrix2) := by
  have h := normalizedTransport_reference_unique_solution K omega r hr hrR hinner
    (meridianPlaneLift s) U ((meridianPlaneLift_contDiff s).differentiable (by simp)) hU hODE 0 hinit 1
  exact h.trans (congrArg (fun u : SU2 => (u : Matrix2)) (meridianTransport_one omega s))

end KnotHolonomy.Dots.Development.ReferenceConnection
