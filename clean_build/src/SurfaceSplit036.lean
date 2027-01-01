import DeckTrace036

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev Axis2 := EuclideanSpace ℝ (Fin 2)

private def axisEquiv : Axis2 ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm

private def axisSum : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ (Fin 2 ⊕ Fin 2 → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).symm

private def axisIndex : (Fin 2 ⊕ Fin 2 → ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finSumFinEquiv

private def joinEquiv : Axis2 × Axis2 ≃ᵐ Plane :=
  (axisEquiv.prodCongr axisEquiv).trans
    (axisSum.trans (axisIndex.trans (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))))

def join2 (x z : Axis2) : Plane := joinEquiv (x, z)
def axisBase (x : Axis2) : Plane := join2 x 0
def axisNorm (z : Axis2) : Plane := join2 0 z

theorem join2_left (x z : Axis2) (i : Fin 2) : join2 x z (Fin.castAdd 2 i) = x i := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finSumFinEquiv)
    (axisSum (x.ofLp, z.ofLp)) (Fin.castAdd 2 i) = axisSum (x.ofLp, z.ofLp) (Sum.inl i)
  simpa only [finSumFinEquiv_apply_left] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 4 => ℝ) finSumFinEquiv
      (axisSum (x.ofLp, z.ofLp)) (Sum.inl i : Fin 2 ⊕ Fin 2))

theorem join2_right (x z : Axis2) (i : Fin 2) : join2 x z (Fin.natAdd 2 i) = z i := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finSumFinEquiv)
    (axisSum (x.ofLp, z.ofLp)) (Fin.natAdd 2 i) = axisSum (x.ofLp, z.ofLp) (Sum.inr i)
  simpa only [finSumFinEquiv_apply_right] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 4 => ℝ) finSumFinEquiv
      (axisSum (x.ofLp, z.ofLp)) (Sum.inr i : Fin 2 ⊕ Fin 2))

theorem join_decomp (x z : Axis2) (h : ℝ) :
    join2 x (h • z) = ray036 (axisBase x) (axisNorm z) h := by
  apply PiLp.ext
  intro j
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
  · intro i
    change join2 x (h • z) (Fin.castAdd 2 i) = ray036 (axisBase x) (axisNorm z) h (Fin.castAdd 2 i)
    simp only [ray036, axisBase, axisNorm, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      join2_left, smul_zero, add_zero]
  · intro i
    change join2 x (h • z) (Fin.natAdd 2 i) = ray036 (axisBase x) (axisNorm z) h (Fin.natAdd 2 i)
    simp only [ray036, axisBase, axisNorm, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      join2_right, zero_add]

private theorem join2_norm (x z : Axis2) :
    ‖join2 x z‖ = Real.sqrt ((∑ i, ‖x i‖ ^ 2) + ∑ i, ‖z i‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_add (a := 2) (b := 2)]
  simp only [join2_left, join2_right]

theorem axisBase_norm (x : Axis2) : ‖axisBase x‖ = ‖x‖ := by
  rw [axisBase, join2_norm, EuclideanSpace.norm_eq x]
  simp only [PiLp.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, add_zero]

theorem axisNorm_norm (z : Axis2) : ‖axisNorm z‖ = ‖z‖ := by
  rw [axisNorm, join2_norm, EuclideanSpace.norm_eq z]
  simp only [PiLp.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, zero_add]

theorem join2_continuous : Continuous (fun p : Axis2 × Axis2 => join2 p.1 p.2) := by
  have hc : Continuous (@WithLp.toLp 2 (Fin 4 → ℝ)) := PiLp.continuous_toLp 2 _
  have hs : Continuous (fun p : Axis2 × Axis2 => (join2 p.1 p.2).ofLp) := by
    apply continuous_pi
    intro j
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
    · intro i
      have h : (fun p : Axis2 × Axis2 => (join2 p.1 p.2).ofLp (Fin.castAdd 2 i)) =
          (fun p => p.1 i) := funext (fun p => join2_left p.1 p.2 i)
      rw [h]
      exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).comp continuous_fst
    · intro i
      have h : (fun p : Axis2 × Axis2 => (join2 p.1 p.2).ofLp (Fin.natAdd 2 i)) =
          (fun p => p.2 i) := funext (fun p => join2_right p.1 p.2 i)
      rw [h]
      exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).comp continuous_snd
  exact hc.comp hs

theorem axisBase_continuous : Continuous axisBase :=
  join2_continuous.comp (continuous_id.prodMk continuous_const)

theorem axisNorm_continuous : Continuous axisNorm :=
  join2_continuous.comp (continuous_const.prodMk continuous_id)

private theorem join_preserving : MeasurePreserving joinEquiv volume volume := by
  have hAxis : MeasurePreserving axisEquiv volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hProd : MeasurePreserving (axisEquiv.prodCongr axisEquiv) volume volume :=
    hAxis.prod hAxis
  have hSum : MeasurePreserving axisSum volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  have hIndex : MeasurePreserving axisIndex volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv : (Fin 2 ⊕ Fin 2) ≃ Fin (2+2))
  have hLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  exact hProd.trans (hSum.trans (hIndex.trans hLp))

theorem split_plane (f : Plane → ℝ) (h : ℝ) (hh : 0 < h) :
    (∫ u, f u) = h ^ 2 * ∫ p : Axis2 × Axis2, f (join2 p.1 (h • p.2)) := by
  let μ : Measure Axis2 := volume
  let scale : Axis2 ≃ᵐ Axis2 :=
    (Homeomorph.smul (Units.mk0 h⁻¹ (inv_ne_zero hh.ne')) : Axis2 ≃ₜ Axis2).toMeasurableEquiv
  let e : (Axis2 × Axis2) ≃ᵐ (Axis2 × Axis2) :=
    (MeasurableEquiv.refl Axis2).prodCongr scale
  have he (p : Axis2 × Axis2) : e p = (p.1, h⁻¹ • p.2) := rfl
  have hm₂ : Measure.map scale μ = ENNReal.ofReal (h ^ 2) • μ := by
    change Measure.map (fun z : Axis2 => h⁻¹ • z) μ = _
    rw [Measure.map_addHaar_smul μ (inv_ne_zero hh.ne')]
    simp [finrank_euclideanSpace, inv_pow, abs_of_nonneg (sq_nonneg h)]
  have hm : Measure.map e (volume : Measure (Axis2 × Axis2)) =
      ENNReal.ofReal (h ^ 2) • (volume : Measure (Axis2 × Axis2)) := by
    change Measure.map (Prod.map id scale) (μ.prod μ) = ENNReal.ofReal (h ^ 2) • (μ.prod μ)
    rw [← Measure.map_prod_map μ μ measurable_id scale.measurable, Measure.map_id, hm₂,
      Measure.prod_smul_right]
  let g : Axis2 × Axis2 → ℝ := fun p => f (join2 p.1 (h • p.2))
  have hcomp (p : Axis2 × Axis2) : g (e p) = f (join2 p.1 p.2) := by
    rw [he]
    simp [g, smul_smul, mul_inv_cancel₀ hh.ne']
  calc
    (∫ u, f u) = ∫ p : Axis2 × Axis2, f (join2 p.1 p.2) :=
      (join_preserving.integral_comp joinEquiv.measurableEmbedding f).symm
    _ = ∫ p, g (e p) := integral_congr_ae (Filter.Eventually.of_forall (fun p => (hcomp p).symm))
    _ = ∫ p, g p ∂Measure.map e volume := (integral_map_equiv e g).symm
    _ = h ^ 2 * ∫ p, g p := by
      rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg h), smul_eq_mul]

#print axioms join2
#print axioms axisBase
#print axioms axisNorm
#print axioms join2_left
#print axioms join2_right
#print axioms join_decomp
#print axioms axisBase_norm
#print axioms axisNorm_norm
#print axioms join2_continuous
#print axioms axisBase_continuous
#print axioms axisNorm_continuous
#print axioms split_plane

end Knot036.Chart
end

