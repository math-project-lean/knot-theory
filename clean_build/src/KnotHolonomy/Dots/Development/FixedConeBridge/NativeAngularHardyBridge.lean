import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceDerivative
import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCover
import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerPolarDensity

/-!
# Genuine native meridian coefficients in the complete Fourier graph

The circle graph input is constructed from actual smooth tube coefficients.
The angular direction and its negative root shift are the original ones.
No native Hessian graph estimate or maximal-domain regularity is assumed.
The derivative of a moving-frame scalar coefficient is distinguished from
the full Levi-Civita derivative of a one-form.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence
open SphereIntegration GaugeGeometry ReferenceConnection SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.TwistedCircleGap KnotHolonomy.Analysis.TwistedCircleDomain

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Literal unnormalized positive meridian derivative of a smooth circle function. -/
def smoothCircleAngularDerivative (f : Circle → ℂ) (z : Circle) : ℂ :=
  mvfderiv (𝓡 1) f z (DiagramReparametrization.angularDirection z)

theorem smoothCircleAngularDerivative_contMDiff (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (smoothCircleAngularDerivative f) :=
  (mvfderiv_evaluation_contMDiff (𝓡 1) f hf).comp tubeAngularDirection_contMDiff

/-- The actual manifold angular derivative is the derivative of the real lift. -/
theorem smoothCircleAngularDerivative_hasDerivAt (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => f (Circle.exp x))
      (smoothCircleAngularDerivative f (Circle.exp t)) t := by
  have hd : DifferentiableAt ℝ (fun x : ℝ => f (Circle.exp x)) t :=
    (hf.comp contMDiff_circleExp).contDiff.differentiable (by simp) t
  have he : deriv (fun x : ℝ => f (Circle.exp x)) t =
      smoothCircleAngularDerivative f (Circle.exp t) := by
    calc
      _ = deriv (fun x : ℝ => f (Circle.exp (t + x))) 0 := by
        simpa using (deriv_comp_const_add (fun x : ℝ => f (Circle.exp x)) t 0).symm
      _ = _ := by
        have heq : f ∘ DiagramReparametrization.angularCurve (Circle.exp t) =
            (fun x : ℝ => f (Circle.exp (t + x))) := by
          funext x
          simp only [comp_apply, DiagramReparametrization.angularCurve, Circle.exp_add]
        rw [← heq]
        exact DiagramReparametrization.deriv_comp_angularCurve hf (Circle.exp t)
  rw [← he]
  exact hd.hasDerivAt

/-- Actual normalized Haar-circle value, without a selected argument branch. -/
def smoothCircleValue (f : Circle → ℂ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    C(TubeAngle, ℂ) :=
  ⟨f ∘ AddCircle.homeomorphCircle', hf.continuous.comp AddCircle.homeomorphCircle'.continuous⟩

def smoothCircleDerivative (f : Circle → ℂ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    C(TubeAngle, ℂ) :=
  smoothCircleValue (smoothCircleAngularDerivative f)
    (smoothCircleAngularDerivative_contMDiff f hf)

theorem smoothCircleValue_hasDerivAt (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => smoothCircleValue f hf (x : TubeAngle))
      (smoothCircleDerivative f hf (t : TubeAngle)) t := by
  simpa only [smoothCircleValue, smoothCircleDerivative, ContinuousMap.coe_mk,
    comp_apply, tubeAngle_homeomorphCircle_mk] using
    smoothCircleAngularDerivative_hasDerivAt f hf t

/-- The complete Fourier H1 input is supplied by actual native circle smoothness. -/
def smoothCircleFourierGraph (f : Circle → ℂ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    FourierH1 :=
  circleC1Graph (smoothCircleValue f hf) (smoothCircleDerivative f hf)
    (smoothCircleValue_hasDerivAt f hf)

@[simp] theorem smoothCircleFourierGraph_value (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    circleRealization (valueProjection (smoothCircleFourierGraph f hf)) =
      toCircleL2 (2 * Real.pi) (smoothCircleValue f hf) :=
  circleC1Graph_value _ _ _

@[simp] theorem smoothCircleFourierGraph_boundary (omega : ℝ) (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    circleRealization (boundaryOperator omega (smoothCircleFourierGraph f hf)) =
      toCircleL2 (2 * Real.pi)
        (KnotHolonomy.Analysis.SU2BoundaryAngular.negativeScalarDerivative
          (2 * Real.pi) (2 * omega) (smoothCircleValue f hf) (smoothCircleDerivative f hf)) :=
  circleC1Graph_boundary _ _ _ _

/-- Actual smooth root-valued circle functions satisfy the uniform chamber bound. -/
theorem smoothCircle_native_gap {a b omega : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (homega : omega ∈ Icc a b) (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) :
    boundaryGap a b * ‖toCircleL2 (2 * Real.pi) (smoothCircleValue f hf)‖ ≤
      ‖toCircleL2 (2 * Real.pi)
        (KnotHolonomy.Analysis.SU2BoundaryAngular.negativeScalarDerivative
          (2 * Real.pi) (2 * omega) (smoothCircleValue f hf) (smoothCircleDerivative f hf))‖ := by
  have h := boundary_value_coercive ha hb homega (smoothCircleFourierGraph f hf)
  simpa only [← norm_circleRealization, smoothCircleFourierGraph_value,
    smoothCircleFourierGraph_boundary] using h

/-- The original punctured tube source at a fixed actual longitude and radius. -/
def nativeMeridianSource (K : Representative) (s : Circle) (r : TubeRadial K)
    (z : Circle) : nativeTubeSourceOpen K :=
  ⟨(s, (r : ℝ) • circleCoordinates z), by
    constructor
    · change ‖(r : ℝ) • circleCoordinates z‖ < tubeRadius K
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1,
        circleCoordinates_norm, mul_one] using r.property.2
    · change (r : ℝ) • circleCoordinates z ≠ 0
      exact smul_ne_zero r.property.1.ne' (by
        intro h
        have hn := circleCoordinates_norm z
        rw [h, norm_zero] at hn
        norm_num at hn)⟩

theorem nativeMeridianSource_contMDiff (K : Representative) (s : Circle) (r : TubeRadial K) :
    ContMDiff (𝓡 1) sourceModel ∞ (nativeMeridianSource K s r) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
  have hs : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : Circle => s) := contMDiff_const
  have hr : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => (r : ℝ)) := contMDiff_const
  exact hs.prodMk (hr.smul circleCoordinates_contMDiff)

@[simp] theorem nativeMeridianSource_norm (K : Representative) (s : Circle)
    (r : TubeRadial K) (z : Circle) :
    ‖(nativeMeridianSource K s r z).1.2‖ = (r : ℝ) := by
  simp [nativeMeridianSource, norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1]

/-- These are exactly the native points in the proved physical Haar-polar measure formula. -/
theorem nativeMeridianSource_param (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (z : TubeAngle) :
    nativeTubeParam K (nativeMeridianSource K (AddCircle.homeomorphCircle' s) r
      (AddCircle.homeomorphCircle' z)) = tubePolarPoint K s r z := by
  apply Subtype.ext
  rfl

def nativeMeridianFourierGraph (K : Representative) (f : nativeTubeSourceOpen K → ℂ)
    (hf : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ f) (s : Circle) (r : TubeRadial K) : FourierH1 :=
  smoothCircleFourierGraph (f ∘ nativeMeridianSource K s r)
    (hf.comp (nativeMeridianSource_contMDiff K s r))

/-- The four actual off-diagonal coefficients, in the genuine ordered tube frame. -/
def nativeExtendedRootCoefficient (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (j : Fin 4) : nativeTubeSourceOpen K → ℂ :=
  ![fun x => (u.1 (nativeTubeParam K x)).snd,
    fun x => (nativeTubeOneFormCoefficient K nu u.2 0 x).snd,
    fun x => (nativeTubeOneFormCoefficient K nu u.2 1 x).snd,
    fun x => (nativeTubeOneFormCoefficient K nu u.2 2 x).snd] j

theorem nativeExtendedRootCoefficient_contMDiff (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) :
    ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ (nativeExtendedRootCoefficient K nu u j) := by
  fin_cases j
  · exact (WithLp.sndL 2 ℝ ℝ ℂ).contMDiff.comp
      (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff).comp
        (nativeTubeParam_contMDiff K))
  all_goals
    exact (WithLp.sndL 2 ℝ ℝ ℂ).contMDiff.comp
      (nativeTubeOneFormCoefficient_contMDiff K nu u.2 _)

/-- Every actual smooth native extended field, hence every compact native core
element, supplies its own Fourier H1 input on every genuine meridian. -/
def nativeExtendedMeridianGraph (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (j : Fin 4) (s : Circle) (r : TubeRadial K) : FourierH1 :=
  nativeMeridianFourierGraph K (nativeExtendedRootCoefficient K nu u j)
    (nativeExtendedRootCoefficient_contMDiff K nu u j) s r

end KnotHolonomy.Dots.Development.FixedConeBridge
