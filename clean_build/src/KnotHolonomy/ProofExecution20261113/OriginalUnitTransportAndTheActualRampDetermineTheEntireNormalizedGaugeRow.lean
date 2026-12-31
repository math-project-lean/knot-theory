import KnotHolonomy.ProofExecution20261113.OriginalOneLocalSmoothReadingIdentifiesThePhysicalProjectedRowAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall
import KnotHolonomy.ProofExecution20261113.OriginalTheLowWindowRightGaugeCancelsFromTheActualNormalizedMatrixRow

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
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff tailCutoff_zero tailCutoff_contDiff)
open OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall
  (the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball)
open OriginalOneLocalSmoothReadingIdentifiesThePhysicalProjectedRowAlmostEverywhere
  (one_local_smooth_reading_identifies_the_physical_projected_row_almost_everywhere)

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitTransportAndTheActualRampDetermineTheEntireNormalizedGaugeRow

private theorem unitOrthogonality
    (O : Set E4) (hO : IsOpen O)
    (Y : E4 → Quaternion ℝ)
    (hY : ContDiffOn ℝ 1 Y O)
    (hunit : ∀ z ∈ O, ‖Y z‖ = 1)
    (z : E4) (hz : z ∈ O) (v : E4) :
    ⟪Y z, fderiv ℝ Y z v⟫_ℝ = 0 := by
  have hd : DifferentiableAt ℝ Y z :=
    hY.differentiableOn_one.differentiableAt (hO.mem_nhds hz)
  have hs := hd.hasFDerivAt.norm_sq
  have he : (fun y => ‖Y y‖ ^ 2) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
    filter_upwards [hO.mem_nhds hz] with y hy
    rw [hunit y hy, one_pow]
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [hs.fderiv, fderiv_const_apply] at he'
  have hv := DFunLike.congr_fun he' v
  have hzero : 2 * ⟪Y z, fderiv ℝ Y z v⟫_ℝ = 0 := by
    simpa using hv
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem leftAndRightComponents
    (y c a : Quaternion ℝ) (hu : ‖y‖ = 1) :
    ⟪y, c * y⟫_ℝ = c.re ∧ ⟪y, y * a⟫_ℝ = a.re := by
  have hself : ⟪y, y⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hl : ⟪y, c * y⟫_ℝ = c.re * ⟪y, y⟫_ℝ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  have hr : ⟪y, y * a⟫_ℝ = a.re * ⟪y, y⟫_ℝ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [hl, hr, hself, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

private theorem transportedComponent
    (O : Set E4) (hO : IsOpen O)
    (Y : E4 → Quaternion ℝ)
    (hY : ContDiffOn ℝ 1 Y O)
    (hunit : ∀ z ∈ O, ‖Y z‖ = 1)
    (z : E4) (hz : z ∈ O) (v : E4)
    (c a : Quaternion ℝ)
    (hc : c.re = 0)
    (hrow : fderiv ℝ Y z v + c * Y z = Y z * a) :
    a.re = 0 := by
  have ht := unitOrthogonality O hO Y hY hunit z hz v
  obtain ⟨hl, hr⟩ := leftAndRightComponents (Y z) c a (hunit z hz)
  calc
    a.re = ⟪Y z, Y z * a⟫_ℝ := hr.symm
    _ = ⟪Y z, fderiv ℝ Y z v + c * Y z⟫_ℝ := by rw [hrow]
    _ = 0 := by rw [inner_add_right, ht, hl, hc, add_zero]

private theorem rampRegularity
    (U : Set E4) (j₀ len j : ℕ)
    (s : E4 → ℝ) (hs : ContDiffOn ℝ ∞ s U) :
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let q := fun z =>
      (∑ i ∈ Finset.range len,
        θ ((s z + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (len : ℝ)
    ContDiffOn ℝ ∞ q U := by
  intro θ q
  have hθ : ContDiff ℝ ∞ θ := by
    have hlin : ContDiff ℝ ∞ (fun t : ℝ => 4 * t) :=
      contDiff_const.mul contDiff_id
    exact (tailCutoff_contDiff (25 / 2)).comp hlin
  have hshift : ContDiffOn ℝ ∞ (fun z => s z + (j : ℝ) - 3) U :=
    (hs.add contDiffOn_const).sub contDiffOn_const
  let u := fun (i : ℕ) (z : E4) =>
    (s z + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3
  have hu (i : ℕ) : ContDiffOn ℝ ∞ (u i) U :=
    (hshift.sub contDiffOn_const).add contDiffOn_const
  have hsummand (i : ℕ) : ContDiffOn ℝ ∞ (fun z => θ (u i z)) U :=
    hθ.comp_contDiffOn (hu i)
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ i ∈ Finset.range len, θ (u i z)) U :=
    ContDiffOn.sum (f := fun i z => θ (u i z))
      (s := Finset.range len) (fun i _ => hsummand i)
  exact hsum.div_const (len : ℝ)

private theorem vanishingRamp
    (j₀ len j : ℕ) (hj : j < j₀)
    (t : ℝ) (ht : t < 129 / 32) :
    let θ := fun r : ℝ => tailCutoff (25 / 2) (4 * r)
    (∑ i ∈ Finset.range len,
      θ ((t + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (len : ℝ) = 0 := by
  intro θ
  have hj' : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hj
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold θ
  apply tailCutoff_zero
  linarith only [hi, hj', ht]

private theorem constantGaugeConnection
    (U : Set E4) (hU : IsOpen U)
    (Y : E4 → Quaternion ℝ) (hY : ∀ y ∈ U, Y y = 1)
    (z : E4) (hz : z ∈ U) (v : E4)
    (c a : Quaternion ℝ)
    (htransport : fderiv ℝ Y z v + c * Y z = Y z * a) :
    c = a := by
  have hloc : Y =ᶠ[𝓝 z] (fun _ => (1 : Quaternion ℝ)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hY y hy
  have hd : fderiv ℝ Y z v = 0 := by
    rw [hloc.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
    rfl
  rw [hd, hY z hz, zero_add, mul_one, one_mul] at htransport
  exact htransport

private theorem weightedDifference
    (U : Set E4) (hU : IsOpen U)
    (j₀ len j : ℕ) (s : E4 → ℝ)
    (hs : MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)))
    (Y : E4 → Quaternion ℝ) (hY : j₀ ≤ j → ∀ y ∈ U, Y y = 1)
    (z : E4) (hz : z ∈ U) (v : E4)
    (a b c x : Quaternion ℝ)
    (hcx : j₀ ≤ j → c = b + x)
    (htransport : fderiv ℝ Y z v + c * Y z = Y z * a) :
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let q := (∑ i ∈ Finset.range len,
      θ ((s z + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (len : ℝ)
    q • x = q • (a - b) := by
  intro θ q
  rcases lt_or_ge j j₀ with hlow | hhigh
  · have hq : q = 0 :=
      vanishingRamp j₀ len j hlow (s z) (hs hz).2
    rw [hq, zero_smul, zero_smul]
  · have hca := constantGaugeConnection U hU Y (hY hhigh) z hz v c a htransport
    have hdiff : a - b = x := by
      rw [← hca, hcx hhigh]
      abel
    rw [hdiff]

theorem unit_transport_and_the_actual_ramp_determine_the_entire_normalized_gauge_row :
∀ U W O : Set E4, IsOpen U → IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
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
  ∀ w F Y : E4 → Quaternion ℝ,
  ∀ (j₀ len j : ℕ) (s : E4 → ℝ),
  ContDiffOn ℝ ∞ s U → MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
  let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
  let q := fun z =>
    (∑ i ∈ Finset.range len, θ ((s z + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (len : ℝ)
  ContDiffOn ℝ 1 F O → ContDiffOn ℝ 1 Y O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ A₀ B C R T X : Fin 4 → E4 → Quaternion ℝ,
  (∀ i, T i =ᵐ[volume.restrict O] fun z => R i z * (Y z)⁻¹) →
  let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) (z : E4) =>
    fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))
  (j₀ ≤ j → ∀ z ∈ U, Y z = 1) →
  (j₀ ≤ j → ∀ z ∈ O, ∀ i, C i z = B i z + X i z) →
  (∀ z ∈ O ∩ W, ∀ i, (B i z).re = 0 ∧ (C i z).re = 0 ∧
    d i F z = T i z - B i z * F z + F z * C i z ∧
    d i Y z + C i z * Y z = Y z * A₀ i z) →
  let W₀ := fun z => η • A z (g (χ z))
  let V := fun z => (1 - q z) • W₀ z + q z • (1 : Quaternion ℝ)
  let P := fun z => ‖V z‖⁻¹ • V z
  ∀ᵐ z ∂volume.restrict O, ‖w z‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • w z + q z • (1 : Quaternion ℝ)‖ ^ 2 ∧
    W₀ z = w z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
    ∀ i,
      let row := (1 - q z) • R i z - q z • X i z +
            fderiv ℝ q z (EuclideanSpace.single i (1 : ℝ)) • (1 - w z);
      -((d i P z + B i z * P z - P z * A₀ i z) * star (P z)) =
           -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := by
  intro U W O hU hW hO hOU hWU hμ η hη raw g hread χ A hχ hA w F Y
    j₀ len j s hs hmap θ q hFs hYs hunit hw hF hb A₀ B C R T X hT d
    hhigh hpert hrows W₀ V P
  have hglobal : ContDiffOn ℝ ∞ q U :=
    rampRegularity U j₀ len j s hs
  have hqs : ContDiffOn ℝ 1 q O :=
    (hglobal.mono hOU).of_le (by simp)
  have htransport (z : E4) (hz : z ∈ O ∩ W) (i : Fin 4) :
      d i Y z + C i z * Y z = Y z * A₀ i z :=
    (hrows z hz i).2.2.2
  have hreal (z : E4) (hz : z ∈ O ∩ W) (i : Fin 4) :
      (A₀ i z).re = 0 := by
    have hc := (hrows z hz i).2.1
    exact transportedComponent O hO Y hYs hunit
      z hz.1 (EuclideanSpace.single i (1 : ℝ))
      (C i z) (A₀ i z) hc (htransport z hz i)
  have hweight (z : E4) (hz : z ∈ O ∩ W) (i : Fin 4) :
      q z • X i z = q z • (A₀ i z - B i z) := by
    have hzU : z ∈ U := hOU hz.1
    have hcx (hj : j₀ ≤ j) : C i z = B i z + X i z :=
      hpert hj z hz.1 i
    exact weightedDifference U hU j₀ len j s hmap
      Y hhigh z hzU (EuclideanSpace.single i (1 : ℝ))
      (A₀ i z) (B i z) (C i z) (X i z)
      hcx (htransport z hz i)
  have hfull (z : E4) (hz : z ∈ O ∩ W) (i : Fin 4) :
      (A₀ i z).re = 0 ∧
      (B i z).re = 0 ∧
      q z • X i z = q z • (A₀ i z - B i z) ∧
      d i F z = T i z - B i z * F z + F z * C i z ∧
      d i Y z + C i z * Y z = Y z * A₀ i z := by
    obtain ⟨hbReal, _, hdf, hdy⟩ := hrows z hz i
    exact ⟨hreal z hz i, hbReal, hweight z hz i, hdf, hdy⟩
  have hprotected :=
    the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball
      U W O hW hO hOU hWU hμ
      η hη raw g hread χ A hχ hA
      w F Y q hFs.continuousOn hYs.continuousOn
      hunit hw hF hb
  have hprojected :=
    one_local_smooth_reading_identifies_the_physical_projected_row_almost_everywhere
      U W O hW hO hOU hWU hμ
      η hη raw g hread χ A hχ hA
      w F Y q hFs hYs hqs hunit hw hF hb
      A₀ B C R T X hT hfull
  filter_upwards [hprotected, hprojected] with z hbound hrow
  exact ⟨hbound.1, hbound.2, hrow⟩

private theorem checkedExpected :
  ∀ U W O : Set E4, IsOpen U → IsOpen W → IsOpen O → O ⊆ U → W ⊆ U →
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
  ∀ w F Y : E4 → Quaternion ℝ,
  ∀ (j₀ len j : ℕ) (s : E4 → ℝ),
  ContDiffOn ℝ ∞ s U → MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
  let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
  let q := fun z =>
    (∑ i ∈ Finset.range len, θ ((s z + (j : ℝ) - 3) - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (len : ℝ)
  ContDiffOn ℝ 1 F O → ContDiffOn ℝ 1 Y O → (∀ z ∈ O, ‖Y z‖ = 1) →
  (∀ᵐ z ∂volume.restrict W, w z = η • A z (raw (χ z))) →
  F =ᵐ[volume.restrict O] (fun z => w z * (Y z)⁻¹) →
  (∀ z ∈ W, ‖g (χ z)‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • (η • g (χ z)) + q z • (1 : Quaternion ℝ)‖ ^ 2) →
  ∀ A₀ B C R T X : Fin 4 → E4 → Quaternion ℝ,
  (∀ i, T i =ᵐ[volume.restrict O] fun z => R i z * (Y z)⁻¹) →
  let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) (z : E4) =>
    fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))
  (j₀ ≤ j → ∀ z ∈ U, Y z = 1) →
  (j₀ ≤ j → ∀ z ∈ O, ∀ i, C i z = B i z + X i z) →
  (∀ z ∈ O ∩ W, ∀ i, (B i z).re = 0 ∧ (C i z).re = 0 ∧
    d i F z = T i z - B i z * F z + F z * C i z ∧
    d i Y z + C i z * Y z = Y z * A₀ i z) →
  let W₀ := fun z => η • A z (g (χ z))
  let V := fun z => (1 - q z) • W₀ z + q z • (1 : Quaternion ℝ)
  let P := fun z => ‖V z‖⁻¹ • V z
  ∀ᵐ z ∂volume.restrict O, ‖w z‖ ≤ 2 ∧
    5 / 32 ≤ ‖(1 - q z) • w z + q z • (1 : Quaternion ℝ)‖ ^ 2 ∧
    W₀ z = w z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
    ∀ i,
      let row := (1 - q z) • R i z - q z • X i z +
            fderiv ℝ q z (EuclideanSpace.single i (1 : ℝ)) • (1 - w z);
      -((d i P z + B i z * P z - P z * A₀ i z) * star (P z)) =
           -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := unit_transport_and_the_actual_ramp_determine_the_entire_normalized_gauge_row

end KnotHolonomy.ProofExecution20261113.OriginalUnitTransportAndTheActualRampDetermineTheEntireNormalizedGaugeRow
