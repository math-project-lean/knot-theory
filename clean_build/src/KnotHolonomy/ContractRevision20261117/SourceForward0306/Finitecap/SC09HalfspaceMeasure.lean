import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry

def nativePlaneCoordinates : E4 ≃L[ℝ] (Fin 4 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ _

def normalSplit : E4 ≃ᵐ (ℝ × (Fin 3 → ℝ)) :=
  nativePlaneCoordinates.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)

theorem nativePlaneCoordinates_preserving :
    MeasurePreserving nativePlaneCoordinates volume volume := by
  have h : MeasurePreserving nativePlaneCoordinates.symm volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  exact h.symm nativePlaneCoordinates.symm.toHomeomorph.toMeasurableEquiv

theorem normalSplit_preserving :
    MeasurePreserving normalSplit volume ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp nativePlaneCoordinates_preserving

theorem normalSplit_first (z : E4) : (normalSplit z).1 = EuclideanSpace.proj (0 : Fin 4) z := rfl

theorem integral_native_closedHalfspace (g : E4 → ℂ) :
    (∫ z in {z : E4 | 0 ≤ EuclideanSpace.proj (0 : Fin 4) z}, g z) =
      ∫ p, g (normalSplit.symm p) ∂((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  let U : Set (ℝ × (Fin 3 → ℝ)) := Ici 0 ×ˢ univ
  have hU : MeasurableSet U := measurableSet_Ici.prod MeasurableSet.univ
  have hE : normalSplit ⁻¹' U = {z : E4 | 0 ≤ EuclideanSpace.proj (0 : Fin 4) z} := by
    ext z
    simp [U, normalSplit_first]
  have hp := normalSplit_preserving.restrict_preimage hU
  rw [hE] at hp
  have he := hp.integral_comp normalSplit.measurableEmbedding (fun p => g (normalSplit.symm p))
  have hMeas : ((volume : Measure ℝ).prod volume).restrict U =
      (volume.restrict (Ici (0 : ℝ))).prod (volume : Measure (Fin 3 → ℝ)) := by
    change ((volume : Measure ℝ).prod volume).restrict (Ici 0 ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hMeas] at he
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using he

#print axioms normalSplit_preserving
#print axioms integral_native_closedHalfspace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
