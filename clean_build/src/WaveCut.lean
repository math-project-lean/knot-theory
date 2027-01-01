import WaveJoint
import WaveEstimate
import ModelRow
import K036TargetAllOrders
import K036PhysicalDiagonals
import K036IncomingDeep
import K036OutgoingDeep
import K036OutgoingMixed
import NeckPieces
import ZeroEnergy
import K036PhysicalMixed

noncomputable section

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart
open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)
local notation "WaveDomain" U:arg => (Ioi (0 : ℝ) ×ˢ (U ×ˢ (univ : Set Plane)))

def cutWave (η : Plane → ℝ) (p : WavePoly) (t : ℝ) (x : Plane) : Fibre :=
  η x • wave p t x

private def cutSlot (η : Plane → ℝ) (j : Fin 4) (x : Plane) : ℝ :=
  fderiv ℝ η x (e j)

private theorem along_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (e j)) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem slot_smul_read {a : Plane → ℝ} {f : Plane → Fibre} (x : Plane) (j : Fin 4)
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    slotD j (fun z => a z • f z) x = a x • slotD j f x + cutSlot a j x • f x := by
  unfold slotD cutSlot
  rw [fderiv_fun_smul ha hf] <;> rfl

private theorem slot_add_read {f g : Plane → Fibre} (x : Plane) (j : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    slotD j (fun z => f z + g z) x = slotD j f x + slotD j g x := by
  unfold slotD
  rw [fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

theorem cutWave_smooth (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η)
    (p : WavePoly) (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (cutWave η p t) :=
  hη.smul (wave_smooth p t ht)

private theorem cut_first_read (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η)
    (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) (j : Fin 4) :
    slotD j (cutWave η p t) x =
      η x • slotD j (wave p t) x + cutSlot η j x • wave p t x :=
  slot_smul_read x j (hη.differentiable (by simp) x)
    ((wave_smooth p t ht).differentiable (by simp) x)

private theorem cut_second_read (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η)
    (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) (j k : Fin 4) :
    slotD j (slotD k (cutWave η p t)) x =
      (η x • slotD j (slotD k (wave p t)) x + cutSlot η j x • slotD k (wave p t) x) +
      (cutSlot η k x • slotD j (wave p t) x + cutSlot (cutSlot η k) j x • wave p t x) := by
  have ha := hη.differentiable (by simp) x
  have hf := (wave_smooth p t ht).differentiable (by simp) x
  have hak : DifferentiableAt ℝ (cutSlot η k) x :=
    (along_smooth hη k).differentiable (by simp) x
  have hfk : DifferentiableAt ℝ (slotD k (wave p t)) x :=
    (along_smooth (wave_smooth p t ht) k).differentiable (by simp) x
  have hFun : slotD k (cutWave η p t) =
      fun z => η z • slotD k (wave p t) z + cutSlot η k z • wave p t z :=
    funext (fun z => cut_first_read η hη p t ht z k)
  rw [hFun, slot_add_read (f := fun z => η z • slotD k (wave p t) z)
      (g := fun z => cutSlot η k z • wave p t z) x j (ha.smul hfk) (hak.smul hf),
    slot_smul_read x j ha hfk, slot_smul_read x j hak hf]

private theorem argument_continuous :
    Continuous (fun q : ℝ × Plane × Plane => q.2.2) :=
  continuous_snd.comp continuous_snd

theorem cut_joint (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (U : Set Plane)
    (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly U (fun y => p y m i)) :
    ContinuousOn (fun q : ℝ × Plane × Plane => cutWave η (p q.2.1) q.1 q.2.2)
      (WaveDomain U) :=
  (hη.continuous.comp argument_continuous).continuousOn.smul (wave_joint U p hp)

theorem cut_first_joint (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (U : Set Plane)
    (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly U (fun y => p y m i)) (j : Fin 4) :
    ContinuousOn (fun q : ℝ × Plane × Plane => slotD j (cutWave η (p q.2.1) q.1) q.2.2)
      (WaveDomain U) := by
  have h0 := (hη.continuous.comp argument_continuous).continuousOn (s := WaveDomain U)
  have hd := ((along_smooth hη j).continuous.comp argument_continuous).continuousOn
    (s := WaveDomain U)
  exact ((h0.smul (wave_first_joint U p hp j)).add (hd.smul (wave_joint U p hp))).congr
    (fun q hq => cut_first_read η hη (p q.2.1) q.1 hq.1 q.2.2 j)

theorem cut_second_joint (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (U : Set Plane)
    (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly U (fun y => p y m i)) (j k : Fin 4) :
    ContinuousOn (fun q : ℝ × Plane × Plane =>
      slotD j (slotD k (cutWave η (p q.2.1) q.1)) q.2.2) (WaveDomain U) := by
  have h0 := (hη.continuous.comp argument_continuous).continuousOn (s := WaveDomain U)
  have h1 (l : Fin 4) :=
    ((along_smooth hη l).continuous.comp argument_continuous).continuousOn (s := WaveDomain U)
  have h2 := ((along_smooth (along_smooth hη k) j).continuous.comp
      argument_continuous).continuousOn (s := WaveDomain U)
  have hp1 := (h0.smul (wave_second_joint U p hp j k)).add ((h1 j).smul (wave_first_joint U p hp k))
  have hp2 := ((h1 k).smul (wave_first_joint U p hp j)).add (h2.smul (wave_joint U p hp))
  exact (hp1.add hp2).congr (fun q hq => cut_second_read η hη (p q.2.1) q.1 hq.1 q.2.2 j k)

private theorem compact_scalar_bound (a : Plane → ℝ) (ha : Continuous a) (hK : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |a x| ≤ B := by
  have hSupp : IsCompact (tsupport a) := hK
  obtain ⟨b, hb⟩ := hSupp.bddAbove_image ha.abs.continuousOn
  refine ⟨max 0 b, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport a
  · exact (hb (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_left _ _

private theorem cut_coefficients (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |η x| ≤ B ∧ (∀ j, |cutSlot η j x| ≤ B) ∧
      ∀ j k, |cutSlot (cutSlot η k) j x| ≤ B := by
  obtain ⟨a, ha, hA⟩ := compact_scalar_bound η hη.continuous hK
  choose b hb hB using fun j : Fin 4 =>
    compact_scalar_bound (cutSlot η j) (along_smooth hη j).continuous (hK.fderiv_apply ℝ (e j))
  choose c hc hC using fun j k : Fin 4 =>
    compact_scalar_bound (cutSlot (cutSlot η k) j) (along_smooth (along_smooth hη k) j).continuous
      ((hK.fderiv_apply ℝ (e k)).fderiv_apply ℝ (e j))
  let B := a + (∑ j, b j) + ∑ j, ∑ k, c j k
  have hbSum : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  have hcSum : 0 ≤ ∑ j, ∑ k, c j k :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hc j k))
  refine ⟨B, add_nonneg (add_nonneg ha hbSum) hcSum, fun x => ⟨?_, ?_, ?_⟩⟩
  · refine (hA x).trans ?_
    dsimp [B]
    linarith
  · intro j
    have hj : b j ≤ ∑ l, b l := Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ j)
    refine (hB j x).trans ?_
    dsimp [B]
    linarith
  · intro j k
    have hk : c j k ≤ ∑ l, c j l :=
      Finset.single_le_sum (fun l _ => hc j l) (Finset.mem_univ k)
    have hj : (∑ l, c j l) ≤ ∑ m, ∑ l, c m l :=
      Finset.single_le_sum (fun m _ => Finset.sum_nonneg (fun l _ => hc m l)) (Finset.mem_univ j)
    refine (hC j k x).trans ?_
    dsimp [B]
    linarith

private theorem smul_bound {a B C : ℝ} {v : Fibre} (ha : |a| ≤ B)
    (hB : 0 ≤ B) (hv : ‖v‖ ≤ C) : ‖a • v‖ ≤ B * C := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ha hv (norm_nonneg v) hB

theorem cut_estimate (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η)
    (K : Set Plane) (hk : IsCompact K) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly K (fun y => p y m i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Plane,
      ‖cutWave η (p y) t x‖ ≤ C / t ^ 2 * radial t x ∧
      ∀ j, ‖slotD j (cutWave η (p y) t) x‖ ≤ C * (1 / Real.sqrt t) / t ^ 2 * radial t x := by
  obtain ⟨B, hB, hCoeff⟩ := cut_coefficients η hη hK
  obtain ⟨C, hC, hWave⟩ := wave_estimate K hk p hp
  refine ⟨2 * B * C, mul_nonneg (mul_nonneg (by norm_num) hB) hC, ?_⟩
  intro y hy t ht x
  obtain ⟨hBase, hFirst⟩ := hWave y hy t ht x
  have hRad : 0 ≤ radial t x := (Real.exp_pos _).le
  have hSqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hInv : 1 ≤ 1 / Real.sqrt t :=
    (le_div_iff₀ hSqrt).2 (by simpa only [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt ht.2)
  let D := C / t ^ 2 * radial t x
  let D' := C * (1 / Real.sqrt t) / t ^ 2 * radial t x
  have hD : 0 ≤ D := mul_nonneg (div_nonneg hC (sq_nonneg t)) hRad
  have hDD' : D ≤ D' := by
    apply mul_le_mul_of_nonneg_right _ hRad
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv hC
  refine ⟨?_, fun j => ?_⟩
  · calc
      _ ≤ B * D := smul_bound (hCoeff x).1 hB hBase
      _ ≤ (2 * B) * D := mul_le_mul_of_nonneg_right (by linarith) hD
      _ = _ := by dsimp [D]; ring
  · rw [cut_first_read η hη (p y) t ht.1 x j]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ B * D' + B * D' := add_le_add
        (smul_bound (hCoeff x).1 hB (hFirst j))
        (smul_bound ((hCoeff x).2.1 j) hB (hBase.trans hDD'))
      _ = _ := by dsimp [D']; ring

theorem cut_away (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η)
    (K : Set Plane) (hk : IsCompact K) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly K (fun y => p y m i)) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Plane, d ≤ ‖x‖ →
      ‖cutWave η (p y) t x‖ ≤ C * radial t x ∧
      (∀ j, ‖slotD j (cutWave η (p y) t) x‖ ≤ C * radial t x) ∧
      (∀ j k, ‖slotD j (slotD k (cutWave η (p y) t)) x‖ ≤ C * radial t x) := by
  obtain ⟨B, hB, hCoeff⟩ := cut_coefficients η hη hK
  obtain ⟨C, hC, hWave⟩ := wave_away K hk p hp d hd
  refine ⟨4 * B * C, mul_nonneg (mul_nonneg (by norm_num) hB) hC, ?_⟩
  intro y hy t ht x hx
  obtain ⟨hBase, hFirst, hSecond⟩ := hWave y hy t ht x hx
  let D := B * (C * radial t x)
  have hD : 0 ≤ D := mul_nonneg hB (mul_nonneg hC (Real.exp_pos _).le)
  have hScale : (4 * B * C) * radial t x = 4 * D := by dsimp [D]; ring
  have hTerm {a : ℝ} {v : Fibre} (ha : |a| ≤ B) (hv : ‖v‖ ≤ C * radial t x) :
      ‖a • v‖ ≤ D := smul_bound ha hB hv
  refine ⟨(hTerm (hCoeff x).1 hBase).trans ?_, fun j => ?_, fun j k => ?_⟩
  · rw [hScale]
    linarith
  · rw [cut_first_read η hη (p y) t ht.1 x j, hScale]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ D + D := add_le_add (hTerm (hCoeff x).1 (hFirst j)) (hTerm ((hCoeff x).2.1 j) hBase)
      _ ≤ 4 * D := by linarith
  · rw [cut_second_read η hη (p y) t ht.1 x j k, hScale]
    calc
      _ ≤ (_ + _) + (_ + _) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (D + D) + (D + D) :=
        add_le_add
          (add_le_add (hTerm (hCoeff x).1 (hSecond j k)) (hTerm ((hCoeff x).2.1 j) (hFirst k)))
          (add_le_add (hTerm ((hCoeff x).2.1 k) (hFirst j)) (hTerm ((hCoeff x).2.2 j k) hBase))
      _ = 4 * D := by ring

#print axioms cutWave
#print axioms cutWave_smooth
#print axioms cut_joint
#print axioms cut_first_joint
#print axioms cut_second_joint
#print axioms cut_estimate
#print axioms cut_away

end Knot036.Chart
end
