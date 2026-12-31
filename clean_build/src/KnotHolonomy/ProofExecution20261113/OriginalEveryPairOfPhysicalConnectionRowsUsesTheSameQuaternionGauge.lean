import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Set Filter
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge

local notation "GaugeX" => EuclideanSpace ℝ (Fin 4)
local notation "GaugeQ" => Quaternion ℝ

private theorem unit_products (y : GaugeQ) (hy : ‖y‖ = 1) :
    y * star y = 1 ∧ star y * y = 1 := by
  have hs : Quaternion.normSq y = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hy, one_mul]
  constructor
  · rw [Quaternion.self_mul_star, hs, Quaternion.coe_one]
  · rw [Quaternion.star_mul_self, hs, Quaternion.coe_one]

-- The original coefficient is read from the adjoint model, so its two
-- required identities hold before invoking the matrix gauge equation.
private theorem model_reading
    (ρ : GaugeQ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] GaugeQ)
    (hLie : ∀ F : Matrix2, F ∈ su2 → ρ (ψ F) = F ∧ (ψ F).re = 0)
    (T : ASDAdjoint.AdjointModel) :
    ρ (ψ (ASDAdjoint.modelMatrix T)) = ASDAdjoint.modelMatrix T ∧
    (ψ (ASDAdjoint.modelMatrix T)).re = 0 :=
  hLie (ASDAdjoint.modelMatrix T) (AdjointModelIdentification.modelMatrix_mem_su2 T)

private theorem conjugated_model_is_imaginary (y a : GaugeQ) (ha : a.re = 0) :
    (y * a * star y).re = 0 := by
  have hs : star a = -a := Quaternion.star_eq_neg.mpr ha
  apply Quaternion.star_eq_neg.mp
  rw [star_mul, star_star, star_mul, hs, neg_mul, mul_neg, mul_assoc]

-- The norm constraint holds only on O. Equality of germs suffices to
-- differentiate the square of the norm in every physical direction.
private theorem unit_tangent
    (O : Set GaugeX) (hO : IsOpen O) (y : GaugeX → GaugeQ)
    (hunit : ∀ x ∈ O, ‖y x‖ = 1)
    (z : GaugeX) (hz : z ∈ O) (hy : DifferentiableAt ℝ y z)
    (v : GaugeX) :
    (fderiv ℝ y z v * star (y z)).re = 0 := by
  have he : (fun _ : GaugeX => (1 : ℝ)) =ᶠ[𝓝 z] (fun x => ‖y x‖ ^ 2) := by
    filter_upwards [hO.mem_nhds hz] with x hx
    rw [hunit x hx, one_pow]
  have hsq := hy.hasFDerivAt.norm_sq
  have hzero := (hsq.congr_of_eventuallyEq he).unique (hasFDerivAt_const (1 : ℝ) z)
  have hpair := DFunLike.congr_fun hzero v
  simp only [two_smul, _root_.add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, _root_.zero_apply] at hpair
  rw [← Quaternion.inner_def, real_inner_comm]
  linarith only [hpair]

-- Recover the derivative of the actual matrix-valued function. In particular
-- this does not use a multiplicativity property of ψ on arbitrary matrices.
private theorem matrix_derivative
    (ρ : GaugeQ →L[ℝ] Matrix2)
    (O : Set GaugeX) (hO : IsOpen O)
    (Y : GaugeX → Matrix2) (y : GaugeX → GaugeQ)
    (hrec : ∀ x ∈ O, ρ (y x) = Y x)
    (z : GaugeX) (hz : z ∈ O) (hy : DifferentiableAt ℝ y z)
    (v : GaugeX) :
    ρ (fderiv ℝ y z v) = fderiv ℝ Y z v := by
  have he : Y =ᶠ[𝓝 z] (ρ ∘ y) := by
    filter_upwards [hO.mem_nhds hz] with x hx
    exact (hrec x hx).symm
  have hcomp : HasFDerivAt (ρ ∘ y) (ρ.comp (fderiv ℝ y z)) z :=
    ρ.hasFDerivAt.comp z hy.hasFDerivAt
  have hd : fderiv ℝ Y z = ρ.comp (fderiv ℝ y z) :=
    (hcomp.congr_of_eventuallyEq he).fderiv
  exact (DFunLike.congr_fun hd v).symm

-- First solve for the product cY. Only then multiply by the matrix of
-- star y on the right. The step establishes that c is in the range of ρ.
private theorem matrix_coefficient
    (ρ : GaugeQ →L[ℝ] Matrix2)
    (hone : ρ 1 = 1) (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (y a v : GaugeQ) (Y F H c : Matrix2)
    (hunit : y * star y = 1) (hY : ρ y = Y)
    (hF : ρ a = F) (hH : ρ v = H)
    (he : H + c * Y = Y * F) :
    ρ ((y * a - v) * star y) = c := by
  have hp : ρ (y * a - v) = c * Y := by
    calc
      ρ (y * a - v) = Y * F - H := by rw [map_sub, hmul, hY, hF, hH]
      _ = (H + c * Y) - H := by rw [he]
      _ = c * Y := by abel
  have hr : Y * ρ (star y) = 1 := by
    calc
      Y * ρ (star y) = ρ (y * star y) := by rw [hmul, hY]
      _ = 1 := by rw [hunit, hone]
  calc
    ρ ((y * a - v) * star y) = ρ (y * a - v) * ρ (star y) := hmul _ _
    _ = c * (Y * ρ (star y)) := by rw [hp, mul_assoc]
    _ = c := by rw [hr, mul_one]

private theorem quaternion_coefficient
    (y a v : GaugeQ) (hunit : star y * y = 1)
    (ha : a.re = 0) (hv : (v * star y).re = 0) :
    v + ((y * a - v) * star y) * y = y * a ∧
    ((y * a - v) * star y).re = 0 := by
  constructor
  · rw [mul_assoc (y * a - v) (star y) y, hunit, mul_one]
    abel
  · rw [sub_mul, Quaternion.re_sub, conjugated_model_is_imaginary y a ha, hv, sub_zero]

-- The same quaternion recovers the coefficient, has zero real part,
-- and solves the equation. No Lie-algebra hypothesis on c is used.
private theorem read_row
    (ρ : GaugeQ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] GaugeQ)
    (hone : ρ 1 = 1) (hleft : ∀ q, ψ (ρ q) = q)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hLie : ∀ F : Matrix2, F ∈ su2 → ρ (ψ F) = F ∧ (ψ F).re = 0)
    (y v : GaugeQ) (Y H c : Matrix2) (T : ASDAdjoint.AdjointModel)
    (hy : ‖y‖ = 1) (hY : ρ y = Y)
    (hv : (v * star y).re = 0) (hH : ρ v = H)
    (he : H + c * Y = Y * ASDAdjoint.modelMatrix T) :
    v + ψ c * y = y * ψ (ASDAdjoint.modelMatrix T) ∧
    (ψ c).re = 0 ∧ ρ (ψ c) = c := by
  let a := ψ (ASDAdjoint.modelMatrix T)
  obtain ⟨hF, ha⟩ := model_reading ρ ψ hLie T
  obtain ⟨hr, hl⟩ := unit_products y hy
  have hc : ρ ((y * a - v) * star y) = c :=
    matrix_coefficient ρ hone hmul y a v Y (ASDAdjoint.modelMatrix T) H c hr hY hF hH he
  have hψ : ψ c = (y * a - v) * star y := by
    calc
      ψ c = ψ (ρ ((y * a - v) * star y)) := congrArg ψ hc.symm
      _ = (y * a - v) * star y := hleft _
  obtain ⟨heq, hre⟩ := quaternion_coefficient y a v hl ha hv
  rw [hψ]
  exact ⟨heq, hre, hc⟩

-- This calculation is performed for one fixed gauge. No bound for the
-- derivatives of the sequence of gauges is involved.
private theorem read_gauge
    (ρ : GaugeQ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] GaugeQ)
    (hone : ρ 1 = 1) (hleft : ∀ q, ψ (ρ q) = q)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hLie : ∀ F : Matrix2, F ∈ su2 → ρ (ψ F) = F ∧ (ψ F).re = 0)
    (hgroup : ∀ g : SU2, ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val))
    (O : Set GaugeX) (hO : IsOpen O)
    (Y : GaugeX → Matrix2)
    (c : Fin 4 → GaugeX → Matrix2)
    (f : Fin 4 → GaugeX → ASDAdjoint.AdjointModel)
    (hY : ContDiffOn ℝ 1 Y O)
    (hg : ∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (he : ∀ z ∈ O, ∀ j, fderiv ℝ Y z (EuclideanSpace.single j (1 : ℝ)) +
      c j z * Y z = Y z * ASDAdjoint.modelMatrix (f j z)) :
    let y := fun z => ψ (Y z)
    ContDiffOn ℝ 1 y O ∧ ∀ z ∈ O,
      ‖y z‖ = 1 ∧ ρ (y z) = Y z ∧
      ∀ j, fderiv ℝ y z (EuclideanSpace.single j (1 : ℝ)) + ψ (c j z) * y z =
          y z * ψ (ASDAdjoint.modelMatrix (f j z)) ∧
        (ψ (c j z)).re = 0 ∧ ρ (ψ (c j z)) = c j z := by
  intro y
  have hy : ContDiffOn ℝ 1 y O := ψ.contDiff.comp_contDiffOn hY
  have hunit (z : GaugeX) (hz : z ∈ O) : ‖y z‖ = 1 :=
    (hgroup ⟨Y z, hg z hz⟩).2.1
  have hrec (z : GaugeX) (hz : z ∈ O) : ρ (y z) = Y z :=
    (hgroup ⟨Y z, hg z hz⟩).1
  refine ⟨hy, ?_⟩
  intro z hz
  have hdy : DifferentiableAt ℝ y z :=
    (hy.differentiableOn one_ne_zero z hz).differentiableAt (hO.mem_nhds hz)
  have ht := unit_tangent O hO y hunit z hz hdy
  have hd := matrix_derivative ρ O hO Y y hrec z hz hdy
  refine ⟨hunit z hz, hrec z hz, ?_⟩
  intro j
  let v : GaugeX := EuclideanSpace.single j (1 : ℝ)
  exact read_row ρ ψ hone hleft hmul hLie
    (y z) (fderiv ℝ y z v) (Y z) (fderiv ℝ Y z v) (c j z) (f j z)
    (hunit z hz) (hrec z hz) (ht v) (hd v) (he z hz j)

-- Apply one fixed continuous linear reading to the entire sequence.
-- The base point and the order of the strong local words are unchanged.
private theorem read_strong_rows
    (ψ : Matrix2 →L[ℝ] GaugeQ)
    (O : Set GaugeX) (hball : O ⊆ Metric.ball (0 : GaugeX) 1)
    (c : Fin 4 → ℕ → GaugeX → Matrix2)
    (hc : ∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) :
    ∀ z ∈ O, ∀ j, StrongReadAt 3 z (fun n x => ψ (c j n x)) := by
  intro z hz j
  obtain ⟨_, _, hlinear, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 z (hball hz)
  exact hlinear ψ (c j) (hc z hz j)

theorem every_pair_of_physical_connection_rows_uses_the_same_quaternion_gauge :
  ∀ B₀ A₀ : Matrix2, B₀ ∈ su2 → A₀ ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    (let D₀ := fun q h : Quaternion ℝ => h + ψ B₀ * q - q * ψ A₀;
      (∀ q h, ρ (D₀ q h) = ρ h + B₀ * ρ q - ρ q * A₀) ∧
      (∀ q r h k, ⟪D₀ q h, r⟫_ℝ + ⟪q, D₀ r k⟫_ℝ = ⟪h, r⟫_ℝ + ⟪q, k⟫_ℝ)) ∧
    ∀ (O : Set (EuclideanSpace ℝ (Fin 4))) (Y : ℕ → (EuclideanSpace ℝ (Fin 4)) → Matrix2)
      (c : Fin 4 → ℕ → (EuclideanSpace ℝ (Fin 4)) → Matrix2) (f : ℕ → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ASDAdjoint.AdjointModel),
      IsOpen O → O ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
      (∀ n, ContDiffOn ℝ 1 (Y n) O ∧
        ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) →
      (∀ n z, z ∈ O → ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
        c j n z * Y n z = Y n z * ASDAdjoint.modelMatrix (f n j z)) →
      let y := fun n z => ψ (Y n z)
      let A := fun n j z => ψ (ASDAdjoint.modelMatrix (f n j z))
      let C := fun j n z => ψ (c j n z)
      let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      (∀ z ∈ O, ∀ j, StrongReadAt 3 z (C j)) ∧
      ∀ n, ContDiffOn ℝ 1 (y n) O ∧ ∀ z ∈ O,
        ‖y n z‖ = 1 ∧ ρ (y n z) = Y n z ∧
        ∀ j, d j (y n) z + C j n z * y n z = y n z * A n j z ∧
          (C j n z).re = 0 ∧ ρ (C j n z) = c j n z := by
  intro B₀ A₀ hB₀ hA₀
  obtain ⟨ρ, ψ, hentries, hread, hleft, hmul, hstar, _, htrace, hgroup, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      B₀ A₀ hB₀ hA₀
  obtain ⟨hone, _, _, _, _, _, _, hLie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ hentries hread
  refine ⟨ρ, ψ, hentries, hread, hleft, hmul, hstar, htrace, ⟨hD.1, hD.2.2.1⟩, ?_⟩
  intro O Y c f hO hball hY hc he y A C d
  refine ⟨read_strong_rows ψ O hball c hc, ?_⟩
  intro n
  exact read_gauge ρ ψ hone hleft hmul hLie hgroup O hO
    (Y n) (fun j => c j n) (f n) (hY n).1 (hY n).2 (he n)

private theorem checkedExpected :
  ∀ B₀ A₀ : Matrix2, B₀ ∈ su2 → A₀ ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    (let D₀ := fun q h : Quaternion ℝ => h + ψ B₀ * q - q * ψ A₀;
      (∀ q h, ρ (D₀ q h) = ρ h + B₀ * ρ q - ρ q * A₀) ∧
      (∀ q r h k, ⟪D₀ q h, r⟫_ℝ + ⟪q, D₀ r k⟫_ℝ = ⟪h, r⟫_ℝ + ⟪q, k⟫_ℝ)) ∧
    ∀ (O : Set (EuclideanSpace ℝ (Fin 4))) (Y : ℕ → (EuclideanSpace ℝ (Fin 4)) → Matrix2)
      (c : Fin 4 → ℕ → (EuclideanSpace ℝ (Fin 4)) → Matrix2) (f : ℕ → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ASDAdjoint.AdjointModel),
      IsOpen O → O ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
      (∀ n, ContDiffOn ℝ 1 (Y n) O ∧
        ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) →
      (∀ n z, z ∈ O → ∀ j, fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) +
        c j n z * Y n z = Y n z * ASDAdjoint.modelMatrix (f n j z)) →
      let y := fun n z => ψ (Y n z)
      let A := fun n j z => ψ (ASDAdjoint.modelMatrix (f n j z))
      let C := fun j n z => ψ (c j n z)
      let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      (∀ z ∈ O, ∀ j, StrongReadAt 3 z (C j)) ∧
      ∀ n, ContDiffOn ℝ 1 (y n) O ∧ ∀ z ∈ O,
        ‖y n z‖ = 1 ∧ ρ (y n z) = Y n z ∧
        ∀ j, d j (y n) z + C j n z * y n z = y n z * A n j z ∧
          (C j n z).re = 0 ∧ ρ (C j n z) = c j n z := every_pair_of_physical_connection_rows_uses_the_same_quaternion_gauge

end KnotHolonomy.ProofExecution20261113.OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge
