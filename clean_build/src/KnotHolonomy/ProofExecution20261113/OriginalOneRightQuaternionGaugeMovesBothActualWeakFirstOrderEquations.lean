import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ContDiff
open MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations

local notation "GaugeX" => EuclideanSpace ℝ (Fin 4)
local notation "GaugeQ" => Quaternion ℝ

private def direction (i : Fin 4) (v : GaugeX → GaugeQ) (x : GaugeX) : GaugeQ :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

private def connection (A B : Fin 4 → GaugeX → GaugeQ)
    (i : Fin 4) (v : GaugeX → GaugeQ) (x : GaugeX) : GaugeQ :=
  direction i v x + B i x * v x - v x * A i x

private def admissible (U : Set GaugeX) (φ : GaugeX → GaugeQ) : Prop :=
  ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

private theorem unit_inverse (y : GaugeQ) (hy : ‖y‖ = 1) :
    y⁻¹ = star y := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hy,
    one_mul, inv_one, one_smul]

private theorem move_pairing (y : GaugeQ) (hy : ‖y‖ = 1)
    (hiso : ∀ p q : GaugeQ, ⟪p * y⁻¹, q * y⁻¹⟫_ℝ = ⟪p, q⟫_ℝ)
    (p q : GaugeQ) :
    ⟪p * y⁻¹, q⟫_ℝ = ⟪p, q * y⟫_ℝ := by
  have hne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have e := hiso p (q * y)
  rw [mul_assoc q, mul_inv_cancel₀ hne, mul_one] at e
  exact e

private theorem product_direction (i : Fin 4) (φ Y : GaugeX → GaugeQ) (x : GaugeX)
    (hφ : DifferentiableAt ℝ φ x) (hY : DifferentiableAt ℝ Y x) :
    direction i (fun t => φ t * Y t) x =
      φ x * direction i Y x + direction i φ x * Y x := by
  unfold direction
  rw [fderiv_fun_mul' hφ hY]
  rfl

private theorem cancel_connection (a b c y z dy dz : GaugeQ)
    (hy : dy + c * y = y * a) :
    z * dy + dz * y + b * (z * y) - z * y * a =
      (dz + b * z - z * c) * y := by
  have he : z * dy + z * c * y = z * y * a := by
    rw [mul_assoc z c, ← mul_add, hy, mul_assoc]
  rw [← he, sub_mul, add_mul, mul_assoc b]
  abel

private theorem move_test (U : Set GaugeX) (hU : IsOpen U)
    (Y : GaugeX → GaugeQ) (hY : ContDiffOn ℝ 1 Y U)
    (A B C : Fin 4 → GaugeX → GaugeQ)
    (he : ∀ i x, x ∈ U → direction i Y x + C i x * Y x = Y x * A i x)
    (φ : GaugeX → GaugeQ) (hφ : admissible U φ) :
    admissible U (fun t => φ t * Y t) ∧
    ∀ i x, x ∈ U → connection A B i (fun t => φ t * Y t) x =
      connection C B i φ x * Y x := by
  obtain ⟨hreg, hcompact, hsupp⟩ := hφ
  constructor
  · have hc : HasCompactSupport (φ * Y) := hcompact.mul_right
    have hs : tsupport (φ * Y) ⊆ tsupport φ := tsupport_mul_subset_left (f := φ) (g := Y)
    exact ⟨hreg.mul hY, hc, hs.trans hsupp⟩
  · intro i x hx
    have hp := (hreg.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    have hq := (hY.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    unfold connection
    rw [product_direction i φ Y x hp hq]
    exact cancel_connection _ _ _ _ _ _ _ (he i x hx)

private theorem transport_first (U : Set GaugeX) (hU : IsOpen U) (μ : Measure GaugeX)
    (Y w : GaugeX → GaugeQ) (r : Fin 4 → GaugeX → GaugeQ)
    (A B C : Fin 4 → GaugeX → GaugeQ)
    (hp : ∀ x ∈ U, ∀ p q : GaugeQ, ⟪p * (Y x)⁻¹, q⟫_ℝ = ⟪p, q * Y x⟫_ℝ)
    (φ : GaugeX → GaugeQ)
    (hc : ∀ i x, x ∈ U → connection A B i (fun t => φ t * Y t) x =
      connection C B i φ x * Y x)
    (i : Fin 4)
    (h : (∫ x, ⟪r i x, φ x * Y x⟫_ℝ ∂μ.restrict U) +
      (∫ x, ⟪w x, connection A B i (fun t => φ t * Y t) x⟫_ℝ ∂μ.restrict U) = 0) :
    (∫ x, ⟪r i x * (Y x)⁻¹, φ x⟫_ℝ ∂μ.restrict U) +
      (∫ x, ⟪w x * (Y x)⁻¹, connection C B i φ x⟫_ℝ ∂μ.restrict U) = 0 := by
  have hr : (∫ x, ⟪r i x * (Y x)⁻¹, φ x⟫_ℝ ∂μ.restrict U) =
      ∫ x, ⟪r i x, φ x * Y x⟫_ℝ ∂μ.restrict U := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hp x hx (r i x) (φ x)
  have hw : (∫ x, ⟪w x * (Y x)⁻¹, connection C B i φ x⟫_ℝ ∂μ.restrict U) =
      ∫ x, ⟪w x, connection A B i (fun t => φ t * Y t) x⟫_ℝ ∂μ.restrict U := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [hc i x hx]
    exact hp x hx _ _
  rw [hr, hw]
  exact h

private theorem transport_adjoint (U : Set GaugeX) (hU : IsOpen U) (μ : Measure GaugeX)
    (Y : GaugeX → GaugeQ) (r : Fin 4 → GaugeX → GaugeQ)
    (A B C : Fin 4 → GaugeX → GaugeQ) (g : Fin 4 → Fin 4 → GaugeX → ℝ)
    (hp : ∀ x ∈ U, ∀ p q : GaugeQ, ⟪p * (Y x)⁻¹, q⟫_ℝ = ⟪p, q * Y x⟫_ℝ)
    (φ : GaugeX → GaugeQ)
    (hc : ∀ i x, x ∈ U → connection A B i (fun t => φ t * Y t) x =
      connection C B i φ x * Y x)
    (h : (∫ x, ∑ i, ∑ j, g i j x *
      ⟪r i x, connection A B j (fun t => φ t * Y t) x⟫_ℝ ∂μ.restrict U) = 0) :
    (∫ x, ∑ i, ∑ j, g i j x *
      ⟪r i x * (Y x)⁻¹, connection C B j φ x⟫_ℝ ∂μ.restrict U) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hc j x hx, hp x hx]

private theorem right_action_from_frames
    (ρ : GaugeQ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] GaugeQ)
    (hleft : ∀ q, ψ (ρ q) = q)
    (hsu : ∀ q, ‖q‖ = 1 → ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hinv : ∀ j : SU2, ψ (j⁻¹ : SU2).val = star (ψ j.val))
    (hact : ∀ g j : SU2, ∀ p q : GaugeQ,
      let T := fun v => ψ g.val * v * ψ (j⁻¹ : SU2).val
      ‖T p‖ = ‖p‖ ∧ ‖T p - T q‖ = ‖p - q‖ ∧
        ⟪T p, T q⟫_ℝ = ⟪p, q⟫_ℝ)
    (y : GaugeQ) (hy : ‖y‖ = 1) :
    ∀ p q : GaugeQ,
      ‖p * y⁻¹‖ = ‖p‖ ∧
      ‖p * y⁻¹ - q * y⁻¹‖ = ‖p - q‖ ∧
      ⟪p * y⁻¹, q⟫_ℝ = ⟪p, q * y⟫_ℝ := by
  let e : SU2 := ⟨ρ 1, hsu 1 norm_one⟩
  let j : SU2 := ⟨ρ y, hsu y hy⟩
  have he : ψ e.val = 1 := hleft 1
  have hj : ψ j.val = y := hleft y
  have hi : ψ (j⁻¹ : SU2).val = y⁻¹ := by
    rw [hinv, hj, unit_inverse y hy]
  have hpair (p q : GaugeQ) :
      ‖p * y⁻¹‖ = ‖p‖ ∧
      ‖p * y⁻¹ - q * y⁻¹‖ = ‖p - q‖ ∧
      ⟪p * y⁻¹, q * y⁻¹⟫_ℝ = ⟪p, q⟫_ℝ := by
    have ha := hact e j p q
    simpa only [he, hi, one_mul] using ha
  intro p q
  exact ⟨(hpair p q).1, (hpair p q).2.1,
    move_pairing y hy (fun a b => (hpair a b).2.2) p q⟩

attribute [local instance] LieRing.ofAssociativeRing

theorem one_right_quaternion_gauge_moves_both_actual_weak_first_order_equations :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4)))
      (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)), ContDiffOn ℝ 1 Y U →
      (∀ x ∈ U, ‖Y x‖ = 1) →
    ∀ (A B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    let ν := μ.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    ∃ (ρ : (Quaternion ℝ) →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] (Quaternion ℝ)),
      (∀ q : (Quaternion ℝ),
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ H : Matrix2, ψ H =
        (⟨(H 0 0).re, (H 0 0).im, (H 0 1).re, (H 0 1).im⟩ : (Quaternion ℝ))) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ x ∈ U, ρ (Y x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ρ (W x) = ρ (w x) * star (ρ (Y x)) ∧
        (∀ i, ρ (R i x) = ρ (r i x) * star (ρ (Y x))) ∧
        ‖W x‖ = ‖w x‖ ∧ (∀ q, ⟪W x, q⟫_ℝ = ⟪w x, q * Y x⟫_ℝ) ∧
        (∀ i, ‖R i x‖ = ‖r i x‖ ∧
          ∀ q, ⟪R i x, q⟫_ℝ = ⟪r i x, q * Y x⟫_ℝ) ∧
        (∀ p q : (Quaternion ℝ), ‖p * (Y x)⁻¹ - q * (Y x)⁻¹‖ = ‖p - q‖)) ∧
      (∀ φ, test φ → test (fun x => φ x * Y x) ∧
        ∀ i x, x ∈ U → D A B i (fun t => φ t * Y t) x = D C B i φ x * Y x) ∧
      (∀ φ, test φ → ∀ x ∈ U,
        (∀ i, ⟪R i x, φ x⟫_ℝ = ⟪r i x, φ x * Y x⟫_ℝ ∧
          ⟪W x, D C B i φ x⟫_ℝ = ⟪w x, D A B i (fun t => φ t * Y t) x⟫_ℝ) ∧
        (∀ i j, ⟪R i x, D C B j φ x⟫_ℝ =
          ⟪r i x, D A B j (fun t => φ t * Y t) x⟫_ℝ) ∧
        (∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ) =
          ∑ i, ∑ j, g i j x * ⟪r i x, D A B j (fun t => φ t * Y t) x⟫_ℝ) ∧
      ((∀ φ, test φ → ∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) →
      (∀ φ, test φ → ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0)) ∧
      ((∀ φ, test φ →
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) →
      (∀ φ, test φ →
        (∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0)) := by
  intro U hU μ Y hY hunit A B C w r g ν d D test W R he
  obtain ⟨ρ, ψ, hentries, hread, hleft, hmul, hstar, hdet, _, hgroup, haction, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 KnotHolonomy.Analysis.SU2AngularConnection.su2.zero_mem
      KnotHolonomy.Analysis.SU2AngularConnection.su2.zero_mem
  have hsu (q : GaugeQ) (hq : ‖q‖ = 1) :
      ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (hdet q).2.2.2.mpr hq
  have hiso (x : GaugeX) (hx : x ∈ U) :=
    right_action_from_frames ρ ψ hleft hsu
      (fun j => (hgroup j).2.2) (fun a b p q => (haction a b p q).2)
      (Y x) (hunit x hx)
  have hpair (x : GaugeX) (hx : x ∈ U) (p q : GaugeQ) :
      ⟪p * (Y x)⁻¹, q⟫_ℝ = ⟪p, q * Y x⟫_ℝ :=
    (hiso x hx p q).2.2
  have hmatrix (x : GaugeX) (hx : x ∈ U) (p : GaugeQ) :
      ρ (p * (Y x)⁻¹) = ρ p * star (ρ (Y x)) := by
    rw [hmul, unit_inverse _ (hunit x hx), hstar]
  have htest (φ : GaugeX → GaugeQ) (hφ : test φ) :=
    move_test U hU Y hY A B C he φ hφ
  refine ⟨ρ, ψ, hentries, hread, hleft, ?_, htest, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hsu _ (hunit x hx), hmatrix x hx (w x),
      fun i => hmatrix x hx (r i x), (hiso x hx (w x) 0).1,
      hpair x hx (w x), ?_, ?_⟩
    · intro i
      exact ⟨(hiso x hx (r i x) 0).1, hpair x hx (r i x)⟩
    · intro p q
      exact (hiso x hx p q).2.1
  · intro φ hφ x hx
    have hc : ∀ j, D A B j (fun t => φ t * Y t) x = D C B j φ x * Y x :=
      fun j => (htest φ hφ).2 j x hx
    have hrow (i j : Fin 4) :
        ⟪R i x, D C B j φ x⟫_ℝ =
          ⟪r i x, D A B j (fun t => φ t * Y t) x⟫_ℝ := by
      rw [hc j]
      exact hpair x hx _ _
    refine ⟨?_, hrow, ?_⟩
    · intro i
      refine ⟨hpair x hx (r i x) (φ x), ?_⟩
      rw [hc i]
      exact hpair x hx _ _
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hrow i j]
  · intro hfirst φ hφ i
    obtain ⟨ht, hc⟩ := htest φ hφ
    exact transport_first U hU μ Y w r A B C hpair φ hc i
      (hfirst (fun t => φ t * Y t) ht i)
  · intro hadjoint φ hφ
    obtain ⟨ht, hc⟩ := htest φ hφ
    exact transport_adjoint U hU μ Y r A B C g hpair φ hc
      (hadjoint (fun t => φ t * Y t) ht)

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4)))
      (Y : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)), ContDiffOn ℝ 1 Y U →
      (∀ x ∈ U, ‖Y x‖ = 1) →
    ∀ (A B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ))
      (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    let ν := μ.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let W := fun x => w x * (Y x)⁻¹
    let R := fun i x => r i x * (Y x)⁻¹
    (∀ i x, x ∈ U → d i Y x + C i x * Y x = Y x * A i x) →
    ∃ (ρ : (Quaternion ℝ) →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] (Quaternion ℝ)),
      (∀ q : (Quaternion ℝ),
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ H : Matrix2, ψ H =
        (⟨(H 0 0).re, (H 0 0).im, (H 0 1).re, (H 0 1).im⟩ : (Quaternion ℝ))) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ x ∈ U, ρ (Y x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ρ (W x) = ρ (w x) * star (ρ (Y x)) ∧
        (∀ i, ρ (R i x) = ρ (r i x) * star (ρ (Y x))) ∧
        ‖W x‖ = ‖w x‖ ∧ (∀ q, ⟪W x, q⟫_ℝ = ⟪w x, q * Y x⟫_ℝ) ∧
        (∀ i, ‖R i x‖ = ‖r i x‖ ∧
          ∀ q, ⟪R i x, q⟫_ℝ = ⟪r i x, q * Y x⟫_ℝ) ∧
        (∀ p q : (Quaternion ℝ), ‖p * (Y x)⁻¹ - q * (Y x)⁻¹‖ = ‖p - q‖)) ∧
      (∀ φ, test φ → test (fun x => φ x * Y x) ∧
        ∀ i x, x ∈ U → D A B i (fun t => φ t * Y t) x = D C B i φ x * Y x) ∧
      (∀ φ, test φ → ∀ x ∈ U,
        (∀ i, ⟪R i x, φ x⟫_ℝ = ⟪r i x, φ x * Y x⟫_ℝ ∧
          ⟪W x, D C B i φ x⟫_ℝ = ⟪w x, D A B i (fun t => φ t * Y t) x⟫_ℝ) ∧
        (∀ i j, ⟪R i x, D C B j φ x⟫_ℝ =
          ⟪r i x, D A B j (fun t => φ t * Y t) x⟫_ℝ) ∧
        (∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ) =
          ∑ i, ∑ j, g i j x * ⟪r i x, D A B j (fun t => φ t * Y t) x⟫_ℝ) ∧
      ((∀ φ, test φ → ∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
      (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) →
      (∀ φ, test φ → ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪W x, D C B i φ x⟫_ℝ ∂ν) = 0)) ∧
      ((∀ φ, test φ →
      (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) →
      (∀ φ, test φ →
        (∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D C B j φ x⟫_ℝ ∂ν) = 0)) := one_right_quaternion_gauge_moves_both_actual_weak_first_order_equations

end KnotHolonomy.ProofExecution20261113.OriginalOneRightQuaternionGaugeMovesBothActualWeakFirstOrderEquations
