import KnotHolonomy.ProofPlan.W03_06.Contract
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The half colour Chern normalization on the LITERAL original compact
source and BOTH full signed ends. The compact theta descent is a separate
PH03/PH06 obligation; this file never substitutes an ambient divisor measure. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OriginalSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDCharacteristicNumbers

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d) :=
  puncturedSource_chartedSpace d

def cFormCoreDensity (OmegaCp : SurfaceCurvature G) (p : PuncturedSource d) : ℝ := by
  letI := G.surfaceCharts
  let v := fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2) (Completion.surfaceCore d) p
    (sourceBasis p i)
  exact (Complex.I * (OmegaCp (Completion.surfaceCore d p) v) / (2 * Real.pi : ℂ)).re /
    properSourceReferenceArea d p (sourceBasis p)

def cFormEndDensity (OmegaCp : SurfaceCurvature G) (side : Bool) (z : Model 2) : ℝ := by
  letI := G.surfaceCharts
  let p := surfaceEndParam d side z
  let v := fun i => mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d side) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  exact (if 0 < G.surfaceOrientation.topForm p v then 1 else -1) *
    (Complex.I * (OmegaCp p v) / (2 * Real.pi : ℂ)).re

def CFormIntegrable (OmegaCp : SurfaceCurvature G) : Prop :=
  Integrable (cFormCoreDensity G OmegaCp) (properSourceAreaMeasure d) ∧
    ∀ side : Bool, IntegrableOn (cFormEndDensity G OmegaCp side) endParameterRegion volume

def originalCFormIntegral (OmegaCp : SurfaceCurvature G) : ℝ :=
  (∫ p, cFormCoreDensity G OmegaCp p ∂properSourceAreaMeasure d) +
    ∑ side : Bool, ∫ z in endParameterRegion, cFormEndDensity G OmegaCp side z

theorem chern_negative_real (z : ℂ) :
    (Complex.I * -z / (2 * Real.pi : ℂ)).re = z.im / (2 * Real.pi) := by
  have hden : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by simp
  rw [hden,Complex.div_ofReal_re]
  simp

theorem cFormCoreDensity_negative (OmegaRef : SurfaceCurvature G) :
    cFormCoreDensity G (fun p => -OmegaRef p) =
      fun p => monopoleDensity G OmegaRef p / 2 := by
  funext p
  unfold cFormCoreDensity monopoleDensity
  simp only [ContinuousMultilinearMap.neg_apply,chern_negative_real]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cFormEndDensity_negative (OmegaRef : SurfaceCurvature G) (side : Bool) :
    cFormEndDensity G (fun p => -OmegaRef p) side =
      fun z => endMonopoleDensity G OmegaRef side z / 2 := by
  funext z
  unfold cFormEndDensity endMonopoleDensity
  simp only [ContinuousMultilinearMap.neg_apply,chern_negative_real]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem originalCFormIntegrable_of_reference (OmegaRef : SurfaceCurvature G)
    (h : SurfaceIntegrability G OmegaRef) :
    CFormIntegrable G (fun p => -OmegaRef p) := by
  constructor
  · rw [cFormCoreDensity_negative]
    exact h.1.div_const 2
  · intro side
    rw [cFormEndDensity_negative]
    exact (h.2 side).2.div_const 2

theorem originalCFormIntegral_eq_half (OmegaRef : SurfaceCurvature G) :
    originalCFormIntegral G (fun p => -OmegaRef p) =
      fullSurfaceMonopoleIntegral G OmegaRef / 2 := by
  unfold originalCFormIntegral fullSurfaceMonopoleIntegral
  simp only [cFormCoreDensity_negative,cFormEndDensity_negative,integral_div,add_div,Finset.sum_div]

/-- Both original ends are explicit in the readback; the second term is
the full incoming integral and the third is the full outgoing integral. -/
theorem originalCFormIntegral_full_signed_readback (OmegaRef : SurfaceCurvature G) :
    originalCFormIntegral G (fun p => -OmegaRef p) =
      ((∫ p, monopoleDensity G OmegaRef p ∂properSourceAreaMeasure d) +
        (∫ z in endParameterRegion, endMonopoleDensity G OmegaRef false z) +
        (∫ z in endParameterRegion, endMonopoleDensity G OmegaRef true z)) / 2 := by
  rw [originalCFormIntegral_eq_half]
  unfold fullSurfaceMonopoleIntegral
  simp only [Fintype.sum_bool]
  ring

#print axioms originalCFormIntegrable_of_reference
#print axioms originalCFormIntegral_full_signed_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OriginalSurface
