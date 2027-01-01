import SectorMoments
import SurfaceSplit036

noncomputable section

namespace Knot036.Chart

open Gaussian
open Real
open MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem axis_moments (θ X Y a : ℝ) (ha : 0 < a) (hs : sin (θ / 2) ≠ 0) :
    Integrable (fun z : Axis2 => normalTerm θ X Y (a⁻¹ • z).ofLp) volume ∧
      (∫ z : Axis2, normalTerm θ X Y (a⁻¹ • z).ofLp) =
        a ^ 2 * (X / (16 * π * sin (θ / 2) ^ 2) +
          ((sin θ) / 2 * Y) / (16 * π * sin (θ / 2) ^ 4)) := by
  let e : Axis2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let f : Axis2 → ℝ := fun z => normalTerm θ X Y z.ofLp
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  obtain ⟨hIntegrable, hIntegral⟩ := normalTerm_integral θ X Y hs
  have hf : Integrable f volume :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hIntegrable
  have hMass : (∫ z : Axis2, f z) = ∫ z : Fin 2 → ℝ, normalTerm θ X Y z :=
    he.integral_comp e.measurableEmbedding (normalTerm θ X Y)
  constructor
  · exact (integrable_comp_smul_iff (volume : Measure Axis2) f (inv_ne_zero ha.ne')).2 hf
  · change (∫ z : Axis2, f (a⁻¹ • z)) = _
    calc
      _ = a ^ 2 * ∫ z : Axis2, f z := by
        simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using
          Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Axis2) f ha.le
      _ = _ := by rw [hMass, hIntegral]

#print axioms axis_moments

end Knot036.Chart

end

