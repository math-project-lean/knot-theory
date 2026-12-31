import KnotHolonomy.ProofExecution20261113.OriginalTheActualCutoffGaugeHasItsProjectedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology
open OriginalTheActualCutoffGaugeHasItsProjectedCovariantDerivative
  (the_actual_cutoff_gauge_has_its_projected_covariant_derivative)
open OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall
  (the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball)
open private along_direction from KnotHolonomy.ProofExecution20261113.OriginalTheActualCutoffGaugeHasItsProjectedCovariantDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalSmoothReadingIdentifiesThePhysicalProjectedRowAlmostEverywhere

private theorem derivativeOfReading (F Y G : E4 → Quaternion ℝ) (z v : E4)
    (hF : DifferentiableAt ℝ F z) (hY : DifferentiableAt ℝ Y z)
    (he : G =ᶠ[𝓝 z] (F * Y)) :
    fderiv ℝ G z v = fderiv ℝ F z v * Y z + F z * fderiv ℝ Y z v := by
  rw [he.fderiv_eq]
  have hd := (along_direction F z v hF).mul (along_direction Y z v hY)
  have h := (along_direction (F * Y) z v (hF.mul hY)).unique hd
  simpa only [zero_smul, add_zero] using h

private theorem connectionCancellation (a b c f y df dy t r : Quaternion ℝ)
    (hy : y ≠ 0) (ht : t = r * y⁻¹)
    (hf : df = t - b * f + f * c) (hd : dy + c * y = y * a) :
    df * y + f * dy + b * (f * y) - f * y * a = r := by
  rw [hf, ht, show dy = y * a - c * y from eq_sub_of_add_eq hd]
  simp only [add_mul, sub_mul, mul_sub, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  abel

theorem one_local_smooth_reading_identifies_the_physical_projected_row_almost_everywhere :
∀ U W O : Set E4, IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
  volume.restrict W = volume.restrict U →
  ∀ η : ℝ, (η = 1 ∨ η = -1) →
  ∀ raw g : E4 → Quaternion ℝ,
  (∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g ∘ χ) U ∧
            ContinuousOn (g) (χ '' U) ∧
            (g =ᵐ[volume.restrict (χ '' U)] raw) ∧
            ∀ z ∈ U,
              A z (g (χ z)) = F z * Y z ∧
              ‖g (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)))) →
  ∀ (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
  (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧ A z 1 = 1) →
  (∀ u, ContinuousOn (fun z => A z u) W) →
  ∀ (w F Y : E4 → Quaternion ℝ) (q : E4 → ℝ),
  ContDiffOn ℝ 1 F O → ContDiffOn ℝ 1 Y O → ContDiffOn ℝ 1 q O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ A₀ B C R T X : Fin 4 → E4 → Quaternion ℝ,
  (∀ i, T i =ᵐ[volume.restrict O] fun z => R i z * (Y z)⁻¹) →
  let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) (z : E4) =>
    fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))
  (∀ z ∈ O ∩ W, ∀ i, (A₀ i z).re = 0 ∧ (B i z).re = 0 ∧
    q z • X i z = q z • (A₀ i z - B i z) ∧
    d i F z = T i z - B i z * F z + F z * C i z ∧
    d i Y z + C i z * Y z = Y z * A₀ i z) →
  let W₀ := fun z => η • A z (g (χ z))
  let V := fun z => (1 - q z) • W₀ z + q z • (1 : Quaternion ℝ)
  let P := fun z => ‖V z‖⁻¹ • V z
  ∀ᵐ z ∂volume.restrict O, W₀ z = w z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
    ∀ i,
      let row := (1 - q z) • R i z - q z • X i z +
            fderiv ℝ q z (EuclideanSpace.single i (1 : ℝ)) • (1 - w z);
      -((d i P z + B i z * P z - P z * A₀ i z) * star (P z)) =
           -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := by
  intro U W O hW hO hOU hWU hμ η hη raw g hread χ A hχ hA w F Y q
    hFs hYs hqs hunit hw hF hb A₀ B C R T X hT d hrows W₀ V P
  have hc := hFs.continuousOn
  have hY := hYs.continuousOn
  have hbound := the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball
    U W O hW hO hOU hWU hμ η hη raw g hread χ A hχ hA w F Y q hc hY hunit hw hF hb
  have twice (v : Quaternion ℝ) : η • (η • v) = v := by
    rcases hη with rfl | rfl <;> simp
  have hleft : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict O :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hright : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict W :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hae : ∀ᵐ z ∂volume.restrict (O ∩ W),
      η • F z = A z (raw (χ z)) * (Y z)⁻¹ := by
    filter_upwards [ae_mono hleft hF, ae_mono hright hw] with z hz he
    change F z = w z * (Y z)⁻¹ at hz
    rw [hz, he, ← smul_mul_assoc, twice]
  have h := hread (O ∩ W) χ A (fun z => η • F z) Y (hO.inter hW)
    (fun z hz => ⟨(hχ z hz.2).1, (hχ z hz.2).2.1⟩)
    (fun u => (hA u).mono inter_subset_right)
    ((continuousOn_const : ContinuousOn (fun _ : E4 => η) (O ∩ W)).smul (hc.mono inter_subset_left))
    (hY.mono inter_subset_left) (fun z hz => hunit z hz.1) hae
  have hmem : ∀ᵐ z ∂volume.restrict U, z ∈ W := by
    rw [← hμ]
    exact ae_restrict_mem hW.measurableSet
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  have hpoint (z : E4) (hz : z ∈ O ∩ W) : W₀ z = F z * Y z := by
    have hframe : A z (g (χ z)) = (η • F z) * Y z := (h.2.2.2 z hz).1
    unfold W₀
    rw [hframe, ← smul_mul_assoc, twice]
  have hall : ∀ᵐ z ∂volume.restrict O, ∀ i, T i z = R i z * (Y z)⁻¹ :=
    ae_all_iff.mpr hT
  filter_upwards [ae_restrict_mem hO.measurableSet, ae_mono hle hmem, hF, hbound, hall]
    with z hz ho he hl ht
  have hz' : z ∈ O ∩ W := ⟨hz, ho⟩
  have hloc : W₀ =ᶠ[𝓝 z] (F * Y) := by
    filter_upwards [(hO.inter hW).mem_nhds hz'] with u hu
    exact hpoint u hu
  have hn : Y z ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit z hz]; exact one_ne_zero)
  have hwz : W₀ z = w z := by
    change F z = w z * (Y z)⁻¹ at he
    rw [hpoint z hz', he, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  have hdf := hFs.differentiableOn_one.differentiableAt (hO.mem_nhds hz)
  have hdy := hYs.differentiableOn_one.differentiableAt (hO.mem_nhds hz)
  have hdq := hqs.differentiableOn_one.differentiableAt (hO.mem_nhds hz)
  have hdw : DifferentiableAt ℝ W₀ z := hloc.differentiableAt_iff.mpr (hdf.mul hdy)
  have hrow (i : Fin 4) : d i W₀ z + B i z * W₀ z - W₀ z * A₀ i z = R i z := by
    have hd : d i W₀ z = d i F z * Y z + F z * d i Y z :=
      derivativeOfReading F Y W₀ z (EuclideanSpace.single i (1 : ℝ)) hdf hdy hloc
    rw [hd, hpoint z hz']
    exact connectionCancellation (A₀ i z) (B i z) (C i z) (F z) (Y z)
      (d i F z) (d i Y z) (T i z) (R i z) hn (ht i)
      (hrows z hz' i).2.2.2.1 (hrows z hz' i).2.2.2.2
  have hlow : 5 / 32 ≤ ‖V z‖ ^ 2 := by
    unfold V
    rw [hwz]
    exact hl.2
  obtain ⟨hp, hu, hi⟩ := the_actual_cutoff_gauge_has_its_projected_covariant_derivative
    z W₀ q hdw hdq (fun i => A₀ i z) (fun i => B i z) (fun i => X i z) (fun i => R i z)
    (fun i => ⟨(hrows z hz' i).1, (hrows z hz' i).2.1⟩)
    (fun i => (hrows z hz' i).2.2.1) hrow hlow
  refine ⟨hwz, hp, hu, ?_⟩
  intro i row
  unfold row
  rw [← hwz]
  exact (hi i).2.2.2

private theorem checkedExpected :
  ∀ U W O : Set E4, IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
  volume.restrict W = volume.restrict U →
  ∀ η : ℝ, (η = 1 ∨ η = -1) →
  ∀ raw g : E4 → Quaternion ℝ,
  (∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen U →
            (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) U) →
            ContinuousOn F U → ContinuousOn Y U →
            (∀ z ∈ U, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict U,
              F z = A z (raw (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g ∘ χ) U ∧
            ContinuousOn (g) (χ '' U) ∧
            (g =ᵐ[volume.restrict (χ '' U)] raw) ∧
            ∀ z ∈ U,
              A z (g (χ z)) = F z * Y z ∧
              ‖g (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g (χ z))‖⁻¹ • A z (g (χ z)))) →
  ∀ (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
  (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧ A z 1 = 1) →
  (∀ u, ContinuousOn (fun z => A z u) W) →
  ∀ (w F Y : E4 → Quaternion ℝ) (q : E4 → ℝ),
  ContDiffOn ℝ 1 F O → ContDiffOn ℝ 1 Y O → ContDiffOn ℝ 1 q O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ A₀ B C R T X : Fin 4 → E4 → Quaternion ℝ,
  (∀ i, T i =ᵐ[volume.restrict O] fun z => R i z * (Y z)⁻¹) →
  let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) (z : E4) =>
    fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))
  (∀ z ∈ O ∩ W, ∀ i, (A₀ i z).re = 0 ∧ (B i z).re = 0 ∧
    q z • X i z = q z • (A₀ i z - B i z) ∧
    d i F z = T i z - B i z * F z + F z * C i z ∧
    d i Y z + C i z * Y z = Y z * A₀ i z) →
  let W₀ := fun z => η • A z (g (χ z))
  let V := fun z => (1 - q z) • W₀ z + q z • (1 : Quaternion ℝ)
  let P := fun z => ‖V z‖⁻¹ • V z
  ∀ᵐ z ∂volume.restrict O, W₀ z = w z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
    ∀ i,
      let row := (1 - q z) • R i z - q z • X i z +
            fderiv ℝ q z (EuclideanSpace.single i (1 : ℝ)) • (1 - w z);
      -((d i P z + B i z * P z - P z * A₀ i z) * star (P z)) =
           -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := one_local_smooth_reading_identifies_the_physical_projected_row_almost_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalSmoothReadingIdentifiesThePhysicalProjectedRowAlmostEverywhere
