import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeLineDomains
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry

def filledHalfspace : Set E4 := { z | 0 ≤ EuclideanSpace.proj (0 : Fin 4) z }
def slicedHalfspace : Set (Fin 3 → ℝ) := { y | 0 ≤ y 0 }

def nativeCoordinateSplit (i : Fin 4) : E4 ≃ᵐ (ℝ × (Fin 3 → ℝ)) :=
  nativePlaneCoordinates.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i)

theorem nativeCoordinateSplit_symm (i : Fin 4) (q : ℝ × (Fin 3 → ℝ)) :
    (nativeCoordinateSplit i).symm q = nativeLine i q.2 q.1 := rfl

theorem nativeCoordinateSplit_preserving (i : Fin 4) :
    MeasurePreserving (nativeCoordinateSplit i) volume ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i).comp nativePlaneCoordinates_preserving

theorem filledHalfspace_measurable : MeasurableSet filledHalfspace :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous).measurableSet

theorem slicedHalfspace_measurable : MeasurableSet slicedHalfspace :=
  (isClosed_le continuous_const (continuous_apply (0 : Fin 3))).measurableSet

theorem nativeNormalSplit_restrict :
    MeasurePreserving (nativeCoordinateSplit 0) (volume.restrict filledHalfspace)
      ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  let S : Set (ℝ × (Fin 3 → ℝ)) := Ici 0 ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ici.prod MeasurableSet.univ
  have hs : (nativeCoordinateSplit 0) ⁻¹' S = filledHalfspace := by
    ext z
    change 0 ≤ EuclideanSpace.proj (0 : Fin 4) z ∧ (nativeCoordinateSplit 0 z).2 ∈ univ ↔ _
    simp [filledHalfspace]
  have h := (nativeCoordinateSplit_preserving 0).restrict_preimage hS
  rw [hs] at h
  change MeasurePreserving _ _ (((volume : Measure ℝ).prod volume).restrict (Ici 0 ×ˢ univ)) at h
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at h

theorem nativeTangentSplit_restrict (i : Fin 3) :
    MeasurePreserving (nativeCoordinateSplit i.succ) (volume.restrict filledHalfspace)
      ((volume : Measure ℝ).prod (volume.restrict slicedHalfspace)) := by
  let S : Set (ℝ × (Fin 3 → ℝ)) := univ ×ˢ slicedHalfspace
  have hS : MeasurableSet S := MeasurableSet.univ.prod slicedHalfspace_measurable
  have hs : (nativeCoordinateSplit i.succ) ⁻¹' S = filledHalfspace := by
    ext z
    have h := nativeTangentLine_normal i (nativeCoordinateSplit i.succ z).2 (nativeCoordinateSplit i.succ z).1
    rw [← nativeCoordinateSplit_symm, MeasurableEquiv.symm_apply_apply] at h
    simp only [S, mem_preimage, mem_prod, mem_univ, true_and]
    change 0 ≤ (nativeCoordinateSplit i.succ z).2 0 ↔ 0 ≤ EuclideanSpace.proj 0 z
    rw [h]
  have h := (nativeCoordinateSplit_preserving i.succ).restrict_preimage hS
  rw [hs] at h
  change MeasurePreserving _ _ (((volume : Measure ℝ).prod volume).restrict (univ ×ˢ slicedHalfspace)) at h
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at h

#print axioms nativeCoordinateSplit_symm
#print axioms nativeNormalSplit_restrict
#print axioms nativeTangentSplit_restrict
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
