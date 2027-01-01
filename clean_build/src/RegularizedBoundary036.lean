import PhaseParts036
import VortexRoots036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators

namespace Knot036.Chart

def adjustedSlot (t : ℝ) (f : Axis2 → Axis2) (a : Axis2 → ℝ) (i : Fin 2) (x : Axis2) : ℝ :=
  attenuation t (f x) * a x + phaseSlot f t (axialBasis i) x

theorem adjusted_smooth {U : Set Axis2} {f : Axis2 → Axis2} {a : Axis2 → ℝ}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (ha : ContDiffOn ℝ ∞ a U)
    {t : ℝ} (ht : 0 < t) (i : Fin 2) : ContDiffOn ℝ ∞ (adjustedSlot t f a i) U := by
  have hCoord (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => f x j) U :=
    (EuclideanSpace.proj j : Axis2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  have hn : ContDiffOn ℝ ∞ (fun x => normTwo (f x)) U :=
    ((hCoord 0).pow 2).add ((hCoord 1).pow 2)
  have hDen : ContDiffOn ℝ ∞ (fun x => t ^ 2 + normTwo (f x)) U :=
    contDiffOn_const.add hn
  have hAtt : ContDiffOn ℝ ∞ (fun x => attenuation t (f x)) U :=
    hn.div hDen (fun x _ => (normTwo_denom ht (f x)).ne')
  exact (hAtt.mul ha).add (phaseSlot_smooth hu hf ht (axialBasis i))

theorem adjusted_limit {U : Set Axis2} {b a d : Axis2 → ℝ} {f : Axis2 → Axis2}
    (hu : IsOpen U) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (hd : ContDiffOn ℝ ∞ d U) (hf : ContDiffOn ℝ ∞ f U)
    (Z : Finset Axis2)
    (hZ : ∀ z ∈ Z, z ∈ U ∧ f z = 0 ∧ Function.Bijective (fderiv ℝ f z))
    (hs : ∀ z ∈ tsupport b, f z = 0 → z ∈ Z) :
    Tendsto (fun t => ∫ x, movingBoundary b (adjustedSlot t f a 0) (adjustedSlot t f d 1) x)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x, movingBoundary b a d x) + ∑ z ∈ Z, b z * jacSign f z * (2 * Real.pi))) := by
  have hAvoid : ∀ᵐ x ∂(volume : Measure Axis2), x ∉ (Z : Set Axis2) :=
    Z.finite_toSet.countable.ae_notMem volume
  have hNonzero : ∀ᵐ x ∂volume, movingBoundary b a d x ≠ 0 → f x ≠ 0 :=
    hAvoid.mono fun x hx hB hFx => hx (hs x (Classical.byContradiction (fun hKx => hB (boundary_off a d hKx))) hFx)
  have hAttInt (t : ℝ) (ht : 0 < t) :
      Integrable (fun x => attenuation t (f x) * movingBoundary b a d x) volume :=
    attenuated_boundary_integrable hu hb hk hK ha hd hf ht
  have hAtt := attenuated_integral (boundary_integrable hu hb hk hK ha hd)
    (fun t ht => (hAttInt t ht).aestronglyMeasurable) hNonzero
  have hVortex := finite_vortices hu hf Z hZ b hb.continuous hk hK hs
  apply (hAtt.add hVortex).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let p := phaseSlot f t (axialBasis 0)
  let q := phaseSlot f t (axialBasis 1)
  have hP : (∫ x, movingBoundary b p q x) = ∫ x, vortexRow f b t x :=
    phase_parts hu hb hk hK hf ht
  have hPInt : Integrable (movingBoundary b p q) volume :=
    boundary_integrable hu hb hk hK (phaseSlot_smooth hu hf ht (axialBasis 0))
      (phaseSlot_smooth hu hf ht (axialBasis 1))
  change (∫ x, attenuation t (f x) * movingBoundary b a d x) + (∫ x, vortexRow f b t x) =
    ∫ x, movingBoundary b (adjustedSlot t f a 0) (adjustedSlot t f d 1) x
  rw [← hP, ← integral_add (hAttInt t ht) hPInt]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [movingBoundary, p, q, adjustedSlot]
  ring

#print axioms adjustedSlot
#print axioms adjusted_smooth
#print axioms adjusted_limit

end Knot036.Chart
