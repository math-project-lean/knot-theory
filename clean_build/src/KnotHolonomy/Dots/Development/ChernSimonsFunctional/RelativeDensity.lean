import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CoefficientDifferential
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.OrientedIntegral
import KnotHolonomy.Analysis.ChernSimonsJet
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus

/-! Newly reconstructed actual relative trace/wedge density. Subtraction occurs
before integration and compact support follows from genuine derivative locality.
Neither absolute CS integral of the arbitrary smooth reference is assumed finite. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.ChernSimonsJet
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def elementwiseTrace : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)

@[simp] theorem elementwiseTrace_apply (M : Matrix2) : elementwiseTrace M = Matrix.trace M := rfl

/-- Frozen local CS density evaluated on actual coefficients and native jets. -/
def density {K : Representative} (z₀ : Circle) (A : SmoothForm K) (p : Complement K) : ℂ :=
  densityJet (fun i => coefficient z₀ A i p) (fun j k => coefficientJet z₀ A j k p)

def relativeDensity {K : Representative} (z₀ : Circle) (A₀ : SmoothForm K)
    (a : CompactForm K) (p : Complement K) : ℂ :=
  density z₀ (A₀.add a.toSmoothForm) p - density z₀ A₀ p

theorem density_smooth {K : Representative} (z₀ : Circle) (A : SmoothForm K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (density z₀ A) := by
  have hq (i j k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      (fun p => Matrix.trace (coefficient z₀ A i p *
        (coefficientJet z₀ A j k p - coefficientJet z₀ A k j p))) :=
    elementwiseTrace.contDiff.comp_contMDiff (matrix_contMDiff_mul (𝓡 3)
      (coefficient_smooth z₀ A i)
      ((coefficientJet_smooth z₀ A j k).sub (coefficientJet_smooth z₀ A k j)))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun p => Matrix.trace
      (coefficient z₀ A 0 p * (coefficient z₀ A 1 p * coefficient z₀ A 2 p -
        coefficient z₀ A 2 p * coefficient z₀ A 1 p))) :=
    elementwiseTrace.contDiff.comp_contMDiff (matrix_contMDiff_mul (𝓡 3)
      (coefficient_smooth z₀ A 0)
      ((matrix_contMDiff_mul (𝓡 3) (coefficient_smooth z₀ A 1) (coefficient_smooth z₀ A 2)).sub
        (matrix_contMDiff_mul (𝓡 3) (coefficient_smooth z₀ A 2) (coefficient_smooth z₀ A 1))))
  exact (((hq 0 1 2).add (hq 1 2 0)).add (hq 2 0 1)).add
    ((contDiff_const.mul contDiff_id).comp_contMDiff hc)

theorem relativeDensity_smooth {K : Representative} (z₀ : Circle)
    (A₀ : SmoothForm K) (a : CompactForm K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (relativeDensity z₀ A₀ a) :=
  (density_smooth z₀ (A₀.add a.toSmoothForm)).sub (density_smooth z₀ A₀)

theorem compactForm_coefficients_zero {K : Representative} (z₀ : Circle)
    (a : CompactForm K) {p : Complement K} (hp : p ∉ closure {q | a.form q ≠ 0}) :
    (∀ i, coefficient z₀ a.toSmoothForm i p = 0) ∧
    (∀ j k, coefficientJet z₀ a.toSmoothForm j k p = 0) := by
  have hn (i : Fin 3) : p ∉ tsupport (coefficient z₀ a.toSmoothForm i) :=
    fun h => hp (coefficient_tsupport_subset z₀ a.toSmoothForm i h)
  exact ⟨fun i => image_eq_zero_of_notMem_tsupport (hn i),
    fun j k => coefficientJet_eq_zero_of_notMem_tsupport z₀ a.toSmoothForm j k (hn k)⟩

theorem relativeDensity_hasCompactSupport {K : Representative} (z₀ : Circle)
    (A₀ : SmoothForm K) (a : CompactForm K) : HasCompactSupport (relativeDensity z₀ A₀ a) := by
  apply HasCompactSupport.of_support_subset_isCompact a.compactSupport
  intro p hp
  by_contra hn
  obtain ⟨hc, hd⟩ := compactForm_coefficients_zero z₀ a hn
  apply hp
  simp only [relativeDensity, density, coefficient_add, coefficientJet_add,
    Pi.add_apply, hc, hd, add_zero, sub_self]

def relativeRealDensity {K : Representative} (z₀ : Circle) (A₀ : SmoothForm K)
    (a : CompactForm K) (p : Complement K) : ℝ := (relativeDensity z₀ A₀ a p).re

theorem relativeRealDensity_smooth {K : Representative} (z₀ : Circle)
    (A₀ : SmoothForm K) (a : CompactForm K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (relativeRealDensity z₀ A₀ a) :=
  Complex.reCLM.contDiff.comp_contMDiff (relativeDensity_smooth z₀ A₀ a)

theorem relativeRealDensity_hasCompactSupport {K : Representative} (z₀ : Circle)
    (A₀ : SmoothForm K) (a : CompactForm K) : HasCompactSupport (relativeRealDensity z₀ A₀ a) := by
  apply HasCompactSupport.of_support_subset_isCompact (relativeDensity_hasCompactSupport z₀ A₀ a)
  intro p hp
  apply subset_tsupport
  intro hz
  exact hp (by simp [relativeRealDensity, hz])

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
