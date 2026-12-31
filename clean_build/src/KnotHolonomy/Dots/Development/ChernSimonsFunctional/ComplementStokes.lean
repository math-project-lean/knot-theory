import KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothCarrier
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CompactStokes
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.OrientedIntegral

/-! Newly reconstructed. Actual native compact Stokes on the
original complement, including zero-extension derivative behavior outside its
literal global coordinate domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def complementDirectionalDerivative {K : Representative} (z₀ : Circle)
    (f : Complement K → V) (v : R3) (p : Complement K) : V :=
  mvfderiv (𝓡 3) f p (complementCoordinateFrame K z₀ p v)

theorem complementDirectionalDerivative_smooth {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (v : R3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (complementDirectionalDerivative z₀ f v) :=
  (mvfderiv_evaluation_contMDiff (𝓡 3) f hf).comp
    (complementCoordinateFrame_contMDiff K z₀ v)

theorem complementDirectionalDerivative_eq_zero {K : Representative} (z₀ : Circle)
    {f : Complement K → V} {p : Complement K} (hp : p ∉ tsupport f) (v : R3) :
    complementDirectionalDerivative z₀ f v p = 0 := by
  have he : f =ᶠ[𝓝 p] (0 : Complement K → V) := notMem_tsupport_iff_eventuallyEq.mp hp
  unfold complementDirectionalDerivative mvfderiv
  rw [he.mfderiv_eq]
  simp [Pi.zero_def]

theorem complementDirectionalDerivative_hasCompactSupport {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hs : HasCompactSupport f) (v : R3) :
    HasCompactSupport (complementDirectionalDerivative z₀ f v) := by
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro p hp
  by_contra hn
  exact hp (complementDirectionalDerivative_eq_zero z₀ hn v)

theorem complementDirectionalDerivative_coordinates {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hs : HasCompactSupport f) (v : R3) (p : Complement K) :
    complementDirectionalDerivative z₀ f v p =
      fderiv ℝ (complementCoordinateExtension K z₀ f) (complementCoordinates K z₀ p) v := by
  have hg := complementCoordinateExtension_contDiff K z₀ hs hf
  have he : complementCoordinateExtension K z₀ f ∘ complementCoordinates K z₀ = f :=
    funext (complementCoordinateExtension_apply K z₀ f)
  unfold complementDirectionalDerivative
  conv_lhs => rw [← he]
  rw [mvfderiv_comp p (hg.differentiable (by simp) _).mdifferentiableAt
    ((complementCoordinates_contMDiff K z₀).mdifferentiable (by simp) p), mvfderiv_eq_fderiv]
  change fderiv ℝ (complementCoordinateExtension K z₀ f) _
    (mvfderiv (𝓡 3) (complementCoordinates K z₀) p (complementCoordinateFrame K z₀ p v)) = _
  rw [complementCoordinateFrame_velocity]

theorem complementDirectionalDerivative_extension {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hs : HasCompactSupport f) (v : R3) :
    complementCoordinateExtension K z₀ (complementDirectionalDerivative z₀ f v) =
      fun x => fderiv ℝ (complementCoordinateExtension K z₀ f) x v := by
  funext x
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨x, hx⟩
    have hp : complementCoordinates K z₀ p = x :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply ⟨x, hx⟩)
    rw [← hp, complementCoordinateExtension_apply]
    exact complementDirectionalDerivative_coordinates z₀ hf hs v p
  · rw [complementCoordinateExtension_zero K z₀ _ hx]
    have hn : x ∉ tsupport (complementCoordinateExtension K z₀ f) :=
      fun h => hx (complementCoordinateExtension_tsupport_subset K z₀ hs h)
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem integral_complementDirectionalDerivative_eq_zero [CompleteSpace V]
    {K : Representative} (z₀ : Circle) {f : Complement K → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hs : HasCompactSupport f) (v : R3) :
    Integrable (orientedCoefficient z₀ (complementDirectionalDerivative z₀ f v))
      (complementMeasure K) ∧
    (∫ p, orientedCoefficient z₀ (complementDirectionalDerivative z₀ f v) p
      ∂complementMeasure K) = 0 := by
  have h := orientedCoefficient_integral z₀
    (complementDirectionalDerivative_smooth z₀ hf v).continuous
    (complementDirectionalDerivative_hasCompactSupport z₀ hs v)
  refine ⟨h.1, h.2.2.trans ?_⟩
  rw [complementDirectionalDerivative_extension z₀ hf hs v]
  exact integral_compactDirectionalDerivative_eq_zero
    (complementCoordinateExtension_contDiff K z₀ hs hf)
    (complementCoordinateExtension_hasCompactSupport K z₀ hs) v

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
