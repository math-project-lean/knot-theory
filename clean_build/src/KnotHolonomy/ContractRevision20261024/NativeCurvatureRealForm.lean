import KnotHolonomy.ContractRevision20261024.NativeCPDualIntegral
import KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame

/-!
An actual complex alternating bilinear tensor gives its real Chern two-form
with the original -Im/(2*pi) normalization. The form ratio is evaluated on
the actual source coordinate frame, retaining the original area measure and
source basis. No curvature or integrability conclusion is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCurvatureRealForm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 NativeProperSourceFrame

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

def bilinearMultilinear (B : E →L[ℝ] E →L[ℝ] ℂ) :
    MultilinearMap ℝ (fun _ : Fin 2 => E) ℂ where
  toFun v := B (v 0) (v 1)
  map_update_add' := by
    intro inst v i x y
    fin_cases i <;> simp
  map_update_smul' := by
    intro inst v i c x
    fin_cases i <;> simp

def continuousBilinearMultilinear (B : E →L[ℝ] E →L[ℝ] ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℂ where
  toMultilinearMap := bilinearMultilinear B
  cont := by
    classical
    let b := Module.finBasis ℝ E
    have heq : (fun v : Fin 2 → E => B (v 0) (v 1)) =
        fun v => ∑ i, b.repr (v 0) i • B (b i) (v 1) := by
      funext v
      calc
        B (v 0) (v 1) = B (∑ i, b.repr (v 0) i • b i) (v 1) :=
          congrArg (fun x => B x (v 1)) (b.sum_repr (v 0)).symm
        _ = _ := by
          simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply]
    change Continuous (fun v : Fin 2 → E => B (v 0) (v 1))
    rw [heq]
    apply continuous_finset_sum
    intro i hi
    exact (((b.coord i).toContinuousLinearMap.continuous).comp (continuous_apply 0)).smul
      ((B (b i)).continuous.comp (continuous_apply 1))

def imaginaryCoefficient : ℂ →L[ℝ] ℝ :=
  (-((2 * Real.pi)⁻¹) : ℝ) • Complex.imCLM

def realTwoForm (B : E →L[ℝ] E →L[ℝ] ℂ) (hB : ∀ v, B v v = 0) :
    E [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    imaginaryCoefficient.compContinuousMultilinearMap (continuousBilinearMultilinear B)
  map_eq_zero_of_eq' := by
    intro v i j h hij
    change imaginaryCoefficient (B (v 0) (v 1)) = 0
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change v 0 = v 1 at h
      rw [h, hB, map_zero]
    · change v 1 = v 0 at h
      rw [← h, hB, map_zero]
    · exact (hij rfl).elim

theorem realTwoForm_apply (B : E →L[ℝ] E →L[ℝ] ℂ) (hB : ∀ v, B v v = 0)
    (v : Fin 2 → E) :
    realTwoForm B hB v = -(B (v 0) (v 1)).im / (2 * Real.pi) := by
  change -((2 * Real.pi)⁻¹) * (B (v 0) (v 1)).im =
    -(B (v 0) (v 1)).im / (2 * Real.pi)
  ring

variable {K : Representative} (d : ImmersedDisk K)

theorem normalizedBilinear_any_frame (p : PuncturedSource d)
    (B : TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p →L[ℝ] ℂ)
    (hB : ∀ v, B v v = 0) (e : Fin 2 → TangentSpace (𝓡∂ 2) p)
    (hArea : properSourceReferenceArea d p e ≠ 0) :
    -(B (e 0) (e 1)).im / (2 * Real.pi * properSourceReferenceArea d p e) =
      -(B (sourceCoordinateFrame d p 0) (sourceCoordinateFrame d p 1)).im /
        (2 * Real.pi) := by
  calc
    _ = realTwoForm B hB e / properSourceReferenceArea d p e := by
      rw [realTwoForm_apply, div_div]
    _ = properSourceFormRatio d p (realTwoForm B hB) :=
      properSourceFormRatio_any_frame d p (realTwoForm B hB) e hArea
    _ = _ := by rw [sourceFormRatio_coordinateFrame, realTwoForm_apply]

theorem normalizedBilinear_sourceBasis (p : PuncturedSource d)
    (B : TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p →L[ℝ] ℂ)
    (hB : ∀ v, B v v = 0) :
    -(B (ASDCharacteristicNumbers.sourceBasis p 0)
        (ASDCharacteristicNumbers.sourceBasis p 1)).im /
        (2 * Real.pi * properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p)) =
      -(B (sourceCoordinateFrame d p 0) (sourceCoordinateFrame d p 1)).im /
        (2 * Real.pi) :=
  normalizedBilinear_any_frame d p B hB (ASDCharacteristicNumbers.sourceBasis p)
    (properSourceReferenceArea_basis_ne_zero d p)

end KnotHolonomy.ContractRevision20261024.NativeCurvatureRealForm
