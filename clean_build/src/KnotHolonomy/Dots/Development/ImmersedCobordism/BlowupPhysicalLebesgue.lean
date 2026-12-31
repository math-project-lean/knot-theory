import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupMeasureCarrier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Exact physical Lebesgue normalization and the actual exceptional null fiber -/
noncomputable section
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType

/-- The actual grouping E4 -> C² preserves volume even though C² uses its max norm. -/
theorem complexCoordinates_measurePreserving : MeasurePreserving complexCoordinates := by
  have hsplit : MeasurePreserving splitFour :=
    (WithLp.volume_preserving_ofLp E2 E2).comp
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).measurePreserving.comp
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).measurePreserving)
  have hp : MeasurePreserving (fun x : E2 × E2 =>
      (Complex.orthonormalBasisOneI.repr.symm x.1, Complex.orthonormalBasisOneI.repr.symm x.2)) :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm.prod
      Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  exact hp.comp hsplit

theorem complexFour_measurePreserving : MeasurePreserving complexFour :=
  complexCoordinates_measurePreserving.symm complexCoordinates.toHomeomorph.toMeasurableEquiv

theorem complexFiberZero_volume : (volume : Measure (ℂ × ℂ)) {v | v.2 = 0} = 0 := by
  have he : {v : ℂ × ℂ | v.2 = 0} = (univ : Set ℂ) ×ˢ ({0} : Set ℂ) := by
    ext v
    simp
  rw [he]
  change ((volume : Measure ℂ).prod (volume : Measure ℂ)) (univ ×ˢ {0}) = 0
  rw [Measure.prod_prod]
  simp

theorem northBlowupFrom_exceptional_preimage :
    northBlowupFrom ⁻¹' {x : LocalBlowup | realBlowdown x = 0} = {v : ℂ × ℂ | v.2 = 0} := by
  ext v
  change realBlowdown (northBlowupFrom v) = 0 ↔ v.2 = 0
  have h := northPhysicalBlowdown_eq_zero_iff (complexFour v)
  simpa only [northPhysicalBlowdown, complexCoordinates_complexFour] using h

theorem canonicalLocalBlowupMeasure_exceptional_zero :
    canonicalLocalBlowupMeasure {x : LocalBlowup | realBlowdown x = 0} = 0 := by
  have hm : MeasurableSet {x : LocalBlowup | realBlowdown x = 0} :=
    (isClosed_eq realBlowdown_smooth.continuous continuous_const).measurableSet
  rw [canonicalLocalBlowupMeasure, Measure.map_apply northBlowupFrom_continuous.measurable hm,
    northBlowupFrom_exceptional_preimage]
  exact withDensity_absolutelyContinuous volume _ complexFiberZero_volume

end KnotHolonomy.Dots.Development.ImmersedCobordism
