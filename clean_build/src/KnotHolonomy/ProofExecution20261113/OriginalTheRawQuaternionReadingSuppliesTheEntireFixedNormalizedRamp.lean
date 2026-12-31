import KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.FullContracts20261013.ASDSectors (SU2Model)
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open private normalized_rows from
  KnotHolonomy.ProofExecution20261113.OriginalOneFrozenTransitionControlsTheMovingNormalizedSeamAndAllItsRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp

private theorem matrix_frame
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    let T := op.symm (U : SU2Model →L[ℂ] SU2Model)
    star T * T = 1 ∧ T * star T = 1 ∧ T.det ≠ 0 ∧
    ∀ X Y : Matrix2, T * X = Y * T ↔ ∀ s, U (op X s) = op Y (U s) := by
  intro T
  have hinj : Function.Injective op := op.injective
  have he : op T = (U : SU2Model →L[ℂ] SU2Model) := op.apply_symm_apply _
  have hl : star T * T = 1 := by
    apply hinj
    rw [map_mul, map_star, he, U.star_eq_symm, map_one]
    apply ContinuousLinearMap.ext
    intro s
    exact U.symm_apply_apply s
  have hr : T * star T = 1 := by
    apply hinj
    rw [map_mul, map_star, he, U.star_eq_symm, map_one]
    apply ContinuousLinearMap.ext
    intro s
    exact U.apply_symm_apply s
  have hd : T.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hr
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨hl, hr, hd, ?_⟩
  intro X Y
  rw [← hinj.eq_iff, map_mul, map_mul, he]
  constructor
  · intro h s
    exact DFunLike.congr_fun h s
  · intro h
    exact ContinuousLinearMap.ext h

private theorem transport_special (T X Y : Matrix2)
    (hl : star T * T = 1) (_hr : T * star T = 1)
    (hd : T.det ≠ 0) (he : T * X = Y * T)
    (hY : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨hu, hy⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hY
  have hyu := Matrix.mem_unitaryGroup_iff'.mp hu
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    calc
      star X * X = star (T * X) * (T * X) := by
        rw [star_mul, ← mul_assoc, mul_assoc (star X), hl, mul_one]
      _ = star (Y * T) * (Y * T) := by rw [he]
      _ = 1 := by
        rw [star_mul, ← mul_assoc, mul_assoc (star T), hyu, mul_one, hl]
  · have h := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_mul, hy, one_mul] at h
    exact mul_left_cancel₀ hd (h.trans (mul_one _).symm)

private theorem normalized_read
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (hone : ρ 1 = 1)
    (hdet : ∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ))
    (hsu : ∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1)
    (R : Matrix2) (t : ℝ) (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (r : Quaternion ℝ)
    (h : ∀ s, U (op R s) = op (ρ r) (U s)) :
    let v := (1 - t) • r + t • (1 : Quaternion ℝ)
    let A := (1 - t) • R + t • (1 : Matrix2)
    let Z := (Real.sqrt A.det.re)⁻¹ • A
    A.det.re = ‖v‖ ^ 2 ∧
    (0 < ‖v‖ ^ 2 → Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ s, U (op Z s) = op (ρ (‖v‖⁻¹ • v)) (U s) := by
  intro v A Z
  let T := op.symm (U : SU2Model →L[ℂ] SU2Model)
  obtain ⟨hl, hr, hd, iffT⟩ := matrix_frame op U
  have hR : T * R = ρ r * T := (iffT R (ρ r)).mpr h
  have hA : T * A = ρ v * T := by
    unfold A v
    rw [map_add, map_smul, map_smul, hone, mul_add, add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hR,
      mul_one, one_mul]
  have hdA : A.det = (ρ v).det := by
    have he := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (ρ v).det] at he
    exact mul_left_cancel₀ hd he
  have hre : A.det.re = ‖v‖ ^ 2 := by
    rw [hdA, hdet, Complex.ofReal_re, Quaternion.normSq_eq_norm_mul_self, sq]
  have hZ : T * Z = ρ (‖v‖⁻¹ • v) * T := by
    unfold Z
    rw [hre, Real.sqrt_sq (norm_nonneg _), map_smul, Matrix.mul_smul, Matrix.smul_mul, hA]
  refine ⟨hre, ?_, (iffT Z _).mp hZ⟩
  intro hv
  have hn : ‖v‖ ≠ 0 := by
    intro hz
    rw [hz, sq, zero_mul] at hv
    exact lt_irrefl _ hv
  have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hn]
  apply transport_special T Z (ρ (‖v‖⁻¹ • v)) hl hr hd hZ
  apply (hsu _).mpr
  rw [Quaternion.normSq_eq_norm_mul_self, hnorm, one_mul]

private theorem closed_read {E : Type} [TopologicalSpace E] {O : Set V}
    (ho : IsOpen O) {f : V → E} (hc : ContinuousOn f O)
    {D : Set E} (hd : IsClosed D)
    (hm : ∀ᵐ z ∂(volume : Measure V).restrict O, f z ∈ D) :
    ∀ z ∈ O, f z ∈ D := by
  let B := O ∩ f ⁻¹' Dᶜ
  have hb : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (ho.mem_nhds hz.1) ?_
    exact hc.continuousAt (ho.mem_nhds hz.1) (hd.isOpen_compl.mem_nhds hz.2)
  have hn : (volume : Measure V) B = 0 := by
    have h := ae_imp_of_ae_restrict hm
    simp only [ae_iff, Classical.not_imp] at h
    exact h
  intro z hz
  by_contra h
  have hzB : z ∈ B := ⟨hz, h⟩
  simp [hb.eq_empty_of_measure_zero hn] at hzB

theorem the_raw_quaternion_reading_supplies_the_entire_fixed_normalized_ramp :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (R : V → Matrix2) (t : V → ℝ), ContDiffOn ℝ ∞ t O →
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    let Read := fun (z : V) (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (r : Quaternion ℝ) =>
      ∀ s, U (op (R z) s) = op (ρ₀ r) (U s)
    let v := fun (z : V) (r : Quaternion ℝ) => (1 - t z) • r + t z • (1 : Quaternion ℝ)
    (∀ᵐ z ∂(volume : Measure V).restrict O,
      ∃ U r, Read z U r ∧ 5 / 32 ≤ ‖v z r‖ ^ 2) →
    let A := fun z => (1 - t z) • R z + t z • (1 : Matrix2)
    let Z := fun z => (Real.sqrt (A z).det.re)⁻¹ • A z
    ∀ z ∈ O, 5 / 32 ≤ (A z).det.re ∧
      StrongWithRowsAt 3 z (fun _ => Z) ∧
      Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ U r, Read z U r → ∀ s, U (op (Z z) s) = op (ρ₀ (‖v z r‖⁻¹ • v z r)) (U s) := by
  intro op ρ₀ hρ ψ₀ hψ O ho hb R t ht hR Read v hae A Z
  obtain ⟨hone, _, _, _, hdet, hsu, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hρ hψ
  have read := fun z => normalized_read op ρ₀ hone hdet hsu (R z) (t z)
  have hcR : ContinuousOn R O := by
    intro z hz
    obtain ⟨W, hw, hzw, hwR⟩ := (hR z hz).1
    exact ((hwR 0).continuousOn.continuousAt (hw.mem_nhds hzw)).continuousWithinAt
  have hcA : ContinuousOn A O :=
    ((continuousOn_const.sub ht.continuousOn).smul hcR).add
      (ht.continuousOn.smul continuousOn_const)
  have hcd : ContinuousOn (fun z => (A z).det.re) O :=
    Complex.continuous_re.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hcA)
  have hp : (0 : ℝ) < 5 / 32 := by norm_num
  have hlow : ∀ z ∈ O, 5 / 32 ≤ (A z).det.re := by
    apply closed_read ho hcd (isClosed_Ici (a := (5 / 32 : ℝ)))
    filter_upwards [hae] with z hz
    obtain ⟨U, r, h, hv⟩ := hz
    exact hv.trans_eq (read z U r h).1.symm
  have hrows : ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z) := by
    let w : V → ℝ := fun z => 1 - t z
    have hw : ContDiffOn ℝ ∞ w O := contDiffOn_const.sub ht
    have he (y : V) : (1 - w y) • (1 : Matrix2) + w y • R y = A y := by
      unfold w A
      rw [sub_sub_cancel, add_comm]
    intro z hz
    have hs := normalized_rows O ho z (hb hz) hz (fun _ => R) w (hR z hz) hw
      ⟨5 / 32, hp, fun _ y hy => by rw [he]; exact hlow y hy⟩
    change StrongWithRowsAt 3 z (fun _ y =>
      (Real.sqrt ((1 - w y) • (1 : Matrix2) + w y • R y).det.re)⁻¹ •
        ((1 - w y) • (1 : Matrix2) + w y • R y)) at hs
    simp only [he] at hs
    exact hs
  have hcZ : ContinuousOn Z O := by
    intro z hz
    obtain ⟨W, hw, hzw, hwZ⟩ := (hrows z hz).1
    exact ((hwZ 0).continuousOn.continuousAt (hw.mem_nhds hzw)).continuousWithinAt
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
    have hd : Continuous (Matrix.det : Matrix2 → ℂ) := continuous_id.matrix_det
    rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
      (unitary Matrix2 : Set Matrix2) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) from by
        ext A'
        exact Matrix.mem_specialUnitaryGroup_iff]
    exact isClosed_unitary.inter (isClosed_singleton.preimage hd)
  have hzsu : ∀ z ∈ O, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply closed_read ho hcZ hclosed
    filter_upwards [hae] with z hz
    obtain ⟨U, r, h, hv⟩ := hz
    exact (read z U r h).2.1 (hp.trans_le hv)
  intro z hz
  exact ⟨hlow z hz, hrows z hz, hzsu z hz, fun U r h => (read z U r h).2.2⟩

private theorem checkedExpected :
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (R : V → Matrix2) (t : V → ℝ), ContDiffOn ℝ ∞ t O →
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    let Read := fun (z : V) (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (r : Quaternion ℝ) =>
      ∀ s, U (op (R z) s) = op (ρ₀ r) (U s)
    let v := fun (z : V) (r : Quaternion ℝ) => (1 - t z) • r + t z • (1 : Quaternion ℝ)
    (∀ᵐ z ∂(volume : Measure V).restrict O,
      ∃ U r, Read z U r ∧ 5 / 32 ≤ ‖v z r‖ ^ 2) →
    let A := fun z => (1 - t z) • R z + t z • (1 : Matrix2)
    let Z := fun z => (Real.sqrt (A z).det.re)⁻¹ • A z
    ∀ z ∈ O, 5 / 32 ≤ (A z).det.re ∧
      StrongWithRowsAt 3 z (fun _ => Z) ∧
      Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ U r, Read z U r → ∀ s, U (op (Z z) s) = op (ρ₀ (‖v z r‖⁻¹ • v z r)) (U s) := the_raw_quaternion_reading_supplies_the_entire_fixed_normalized_ramp

end KnotHolonomy.ProofExecution20261113.OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp
