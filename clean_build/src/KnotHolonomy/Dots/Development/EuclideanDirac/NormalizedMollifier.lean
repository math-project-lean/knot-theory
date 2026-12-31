import KnotHolonomy.Dots.Development.EuclideanDirac.MollifierConvergence
import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule
import Mathlib.Analysis.Calculus.BumpFunction.Normed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped SchwartzMap Topology
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def spatialBump : ContDiffBump (0 : Spatial) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def normalizedRealMollifier : 𝓢(Spatial, ℝ) :=
 (spatialBump.hasCompactSupport_normed (μ := volume)).toSchwartzMap
  spatialBump.contDiff_normed

def normalizedMollifier : 𝓢(Spatial, ℂ) := realSchwartz normalizedRealMollifier

@[simp] theorem normalizedMollifier_apply (x : Spatial) :
 normalizedMollifier x = (spatialBump.normed volume x : ℂ) := rfl

theorem normalizedMollifier_compact : HasCompactSupport normalizedMollifier := by
 change HasCompactSupport (fun x : Spatial => (spatialBump.normed volume x : ℂ))
 exact spatialBump.hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem normalizedMollifier_integral : (∫ x : Spatial, normalizedMollifier x) = 1 := by
 change (∫ x : Spatial, Complex.ofRealCLM (spatialBump.normed volume x)) = 1
 rw [Complex.ofRealCLM.integral_comp_comm spatialBump.integrable_normed,
  spatialBump.integral_normed]
 rfl

theorem actual_mollification_tendsto (u : SpatialL2) (ε : ℕ → ℝ)
 (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
 Tendsto (fun n => schwartzConvolutionL2
  (rescaledSchwartz (ε n) (hε n) normalizedMollifier normalizedMollifier_compact) u)
  atTop (𝓝 u) :=
 normalized_rescaledConvolution_tendsto normalizedMollifier normalizedMollifier_compact
  normalizedMollifier_integral u ε hε hlim
end KnotHolonomy.Dots.Development.EuclideanDirac
