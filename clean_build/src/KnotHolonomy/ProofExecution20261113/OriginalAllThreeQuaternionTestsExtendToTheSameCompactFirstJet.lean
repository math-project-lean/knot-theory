import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothSequenceTestsBothWeightedConnectionSlots
import Mathlib.MeasureTheory.Integral.Bochner.Basic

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

open scoped InnerProductSpace Classical ContDiff _root_.Topology
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalOneSmoothSequenceTestsBothWeightedConnectionSlots

namespace KnotHolonomy.ProofExecution20261113.OriginalAllThreeQuaternionTestsExtendToTheSameCompactFirstJet

local notation "SlotPoint" => EuclideanSpace ℝ (Fin 4)
local notation "SlotQ" => Quaternion ℝ

private def derivSlot (A B : Fin 4 → SlotPoint → SlotQ) (i : Fin 4)
    (v : SlotPoint → SlotQ) (x : SlotPoint) : SlotQ :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) + B i x * v x - v x * A i x

-- The outer multiplier belongs to the real pairing. The inner multiplier must
-- remain inside the derivative, even when the derivative index is interchanged.
private def weighted (g : SlotPoint → ℝ) (v b : SlotPoint → SlotQ)
    (x : SlotPoint) : ℝ :=
  g x * ⟪v x, b x⟫_ℝ

private def innerSlot (A B : Fin 4 → SlotPoint → SlotQ) (j : Fin 4)
    (t : SlotPoint → ℝ) (b : SlotPoint → SlotQ) : SlotPoint → SlotQ :=
  derivSlot A B j (fun x => t x • b x)

private def slots (U : Set SlotPoint) (A B : Fin 4 → SlotPoint → SlotQ)
    (F : ℕ → SlotPoint → SlotQ) (φ : SlotPoint → SlotQ) : Prop :=
  let ν := volume.restrict U
  ∀ v : SlotPoint → SlotQ, MemLp v 2 ν →
  ∀ g t : SlotPoint → ℝ, ContinuousOn g U → ContDiff ℝ ∞ t → ∀ j : Fin 4,
    (Integrable (weighted g v φ) ν ∧
      Integrable (weighted g v (innerSlot A B j t φ)) ν) ∧
    (∀ n, Integrable (weighted g v (F n)) ν ∧
      Integrable (weighted g v (innerSlot A B j t (F n))) ν) ∧
    Tendsto (fun n => ∫ x, weighted g v (F n) x ∂ν)
      atTop (𝓝 (∫ x, weighted g v φ x ∂ν)) ∧
    Tendsto (fun n => ∫ x, weighted g v (innerSlot A B j t (F n)) x ∂ν)
      atTop (𝓝 (∫ x, weighted g v (innerSlot A B j t φ) x ∂ν))

private theorem zero_of_limits (f : ℕ → ℝ) (a : ℝ)
    (hf : Tendsto f atTop (𝓝 a)) (hz : ∀ n, f n = 0) : a = 0 := by
  have hzero : f = fun _ => 0 := funext hz
  rw [hzero] at hf
  exact tendsto_nhds_unique hf tendsto_const_nhds

private theorem double_sum_limit
    (f : ℕ → Fin 4 → Fin 4 → ℝ) (a : Fin 4 → Fin 4 → ℝ)
    (h : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (a i j))) :
    Tendsto (fun n => ∑ i, ∑ j, f n i j) atTop (𝓝 (∑ i, ∑ j, a i j)) := by
  exact tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => h i j

private theorem split_integral (ν : Measure SlotPoint)
    (a : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (ha : ∀ i j, Integrable (a i j) ν) :
    (∫ x, ∑ i, ∑ j, a i j x ∂ν) = ∑ i, ∑ j, ∫ x, a i j x ∂ν := by
  have hrow (i : Fin 4) : Integrable (fun x => ∑ j, a i j x) ν :=
    integrable_finsetSum _ (fun j _ => ha i j)
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ (fun j _ => ha i j)

-- Split both the approximating and limiting integrals. A formal expansion
-- of the limiting integral would be invalid without its own integrability.
private theorem integral_sum_limit (ν : Measure SlotPoint)
    (a : ℕ → Fin 4 → Fin 4 → SlotPoint → ℝ)
    (b : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (ha : ∀ n i j, Integrable (a n i j) ν)
    (hb : ∀ i j, Integrable (b i j) ν)
    (h : ∀ i j, Tendsto (fun n => ∫ x, a n i j x ∂ν)
      atTop (𝓝 (∫ x, b i j x ∂ν))) :
    Tendsto (fun n => ∫ x, ∑ i, ∑ j, a n i j x ∂ν)
      atTop (𝓝 (∫ x, ∑ i, ∑ j, b i j x ∂ν)) := by
  rw [split_integral ν b hb]
  have hs := double_sum_limit
    (fun n i j => ∫ x, a n i j x ∂ν)
    (fun i j => ∫ x, b i j x ∂ν) h
  exact hs.congr (fun n => (split_integral ν (a n) (ha n)).symm)

section Limits

variable {U : Set SlotPoint} {A B : Fin 4 → SlotPoint → SlotQ}
    {φ : SlotPoint → SlotQ} {F : ℕ → SlotPoint → SlotQ}

private theorem bare_pairing_limit (h : slots U A B F φ)
    (v : SlotPoint → SlotQ) (hv : MemLp v 2 (volume.restrict U)) :
    Tendsto (fun n => ∫ x, ⟪v x, F n x⟫_ℝ ∂volume.restrict U)
      atTop (𝓝 (∫ x, ⟪v x, φ x⟫_ℝ ∂volume.restrict U)) := by
  have ht := (h v hv (fun _ => 1) (fun _ => 1)
    continuousOn_const contDiff_const 0).2.2.1
  simpa only [weighted, one_mul] using ht

private theorem inner_multiplier_limit (h : slots U A B F φ)
    (v : SlotPoint → SlotQ) (hv : MemLp v 2 (volume.restrict U))
    (t : SlotPoint → ℝ) (ht : ContDiff ℝ ∞ t) (j : Fin 4) :
    Tendsto (fun n => ∫ x, ⟪v x, innerSlot A B j t (F n) x⟫_ℝ ∂volume.restrict U)
      atTop (𝓝 (∫ x, ⟪v x, innerSlot A B j t φ x⟫_ℝ ∂volume.restrict U)) := by
  have hl := (h v hv (fun _ => 1) t continuousOn_const ht j).2.2.2
  simpa only [weighted, one_mul] using hl

private theorem first_limit (h : slots U A B F φ)
    (w : SlotPoint → SlotQ) (r : Fin 4 → SlotPoint → SlotQ)
    (hw : MemLp w 2 (volume.restrict U))
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U)) (i : Fin 4) :
    let ν := volume.restrict U
    Tendsto (fun n => (∫ x, ⟪r i x, F n x⟫_ℝ ∂ν) +
      (∫ x, ⟪w x, derivSlot A B i (F n) x⟫_ℝ ∂ν)) atTop
      (𝓝 ((∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪w x, derivSlot A B i φ x⟫_ℝ ∂ν))) := by
  intro ν
  have hl := bare_pairing_limit h (r i) (hr i)
  have hd := inner_multiplier_limit h w hw (fun _ => 1) contDiff_const i
  simpa only [innerSlot, one_smul] using hl.add hd

private def metricEntry (A B r : Fin 4 → SlotPoint → SlotQ)
    (g : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (b : SlotPoint → SlotQ) (i j : Fin 4) : SlotPoint → ℝ :=
  weighted (g i j) (r i) (derivSlot A B j b)

private theorem metric_entry_limit (h : slots U A B F φ)
    (r : Fin 4 → SlotPoint → SlotQ)
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U))
    (g : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (hg : ∀ i j, ContinuousOn (g i j) U) (i j : Fin 4) :
    let ν := volume.restrict U
    Integrable (metricEntry A B r g φ i j) ν ∧
    (∀ n, Integrable (metricEntry A B r g (F n) i j) ν) ∧
    Tendsto (fun n => ∫ x, metricEntry A B r g (F n) i j x ∂ν)
      atTop (𝓝 (∫ x, metricEntry A B r g φ i j x ∂ν)) := by
  intro ν
  have he := h (r i) (hr i) (g i j) (fun _ => 1) (hg i j) contDiff_const j
  refine ⟨?_, ?_, ?_⟩
  · simpa only [metricEntry, innerSlot, one_smul] using he.1.2
  · intro n
    simpa only [metricEntry, innerSlot, one_smul] using (he.2.1 n).2
  · simpa only [metricEntry, innerSlot, one_smul] using he.2.2.2

private theorem metric_limit (h : slots U A B F φ)
    (r : Fin 4 → SlotPoint → SlotQ)
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U))
    (g : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (hg : ∀ i j, ContinuousOn (g i j) U) :
    let ν := volume.restrict U
    Tendsto (fun n => ∫ x, ∑ i, ∑ j, g i j x *
        ⟪r i x, derivSlot A B j (F n) x⟫_ℝ ∂ν)
      atTop (𝓝 (∫ x, ∑ i, ∑ j, g i j x *
        ⟪r i x, derivSlot A B j φ x⟫_ℝ ∂ν)) := by
  intro ν
  have he := metric_entry_limit h r hr g hg
  exact integral_sum_limit ν
    (fun n => metricEntry A B r g (F n)) (metricEntry A B r g φ)
    (fun n i j => (he i j).2.1 n)
    (fun i j => (he i j).1)
    (fun i j => (he i j).2.2)

private def skewEntry (ν : Measure SlotPoint)
    (A B r : Fin 4 → SlotPoint → SlotQ)
    (c : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (b : SlotPoint → SlotQ) (i j : Fin 4) : ℝ :=
  (∫ x, ⟪r i x, innerSlot A B j (c i j) b x⟫_ℝ ∂ν) -
    ∫ x, ⟪r j x, innerSlot A B i (c i j) b x⟫_ℝ ∂ν

private theorem skew_entry_limit (h : slots U A B F φ)
    (r : Fin 4 → SlotPoint → SlotQ)
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U))
    (c : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) (i j : Fin 4) :
    let ν := volume.restrict U
    Tendsto (fun n => skewEntry ν A B r c (F n) i j)
      atTop (𝓝 (skewEntry ν A B r c φ i j)) := by
  intro ν
  have hleft := inner_multiplier_limit h (r i) (hr i) (c i j) (hc i j) j
  have hright := inner_multiplier_limit h (r j) (hr j) (c i j) (hc i j) i
  exact hleft.sub hright

private theorem skew_limit (h : slots U A B F φ)
    (r : Fin 4 → SlotPoint → SlotQ)
    (hr : ∀ i, MemLp (r i) 2 (volume.restrict U))
    (c : Fin 4 → Fin 4 → SlotPoint → ℝ)
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j)) :
    let ν := volume.restrict U
    Tendsto (fun n => ∑ i, ∑ j, skewEntry ν A B r c (F n) i j)
      atTop (𝓝 (∑ i, ∑ j, skewEntry ν A B r c φ i j)) := by
  intro ν
  exact double_sum_limit (fun n => skewEntry ν A B r c (F n))
    (skewEntry ν A B r c φ) (skew_entry_limit h r hr c hc)

end Limits

theorem all_three_quaternion_tests_extend_to_the_same_compact_first_jet :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContinuousOn (g i j) U) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let eq := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪r j x, D A B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0)
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → eq φ) →
    ∀ φ, test φ → eq φ := by
  intro U hU hUB A B hA hB w r ν hw hr g c hg hc d D test eq hsmooth φ hφ
  obtain ⟨F, hF, hlim⟩ :=
    one_smooth_sequence_tests_both_weighted_connection_slots
      U hU hUB φ hφ.1 hφ.2.1 hφ.2.2
  have h : slots U A B F φ := hlim A B hA hB
  have he (n : ℕ) : eq (F n) :=
    hsmooth (F n) (hF n).1 (hF n).2.1 (hF n).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact zero_of_limits _ _ (first_limit h w r hw hr i)
      (fun n => (he n).1 i)
  · exact zero_of_limits _ _ (metric_limit h r hr g hg)
      (fun n => (he n).2.1)
  · exact zero_of_limits _ _ (skew_limit h r hr c hc)
      (fun n => (he n).2.2)

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ (A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ (w : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (r : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    MemLp w 2 ν → (∀ i, MemLp (r i) 2 ν) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContinuousOn (g i j) U) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (F G : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i v x + G i x * v x - v x * F i x
    let test := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      ContDiffOn ℝ 1 φ U ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U
    let eq := fun φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ) =>
      (∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂ν) +
        (∫ x, ⟪w x, D A B i φ x⟫_ℝ ∂ν) = 0) ∧
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, D A B j φ x⟫_ℝ ∂ν) = 0) ∧
      (∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪r j x, D A B i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0)
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → eq φ) →
    ∀ φ, test φ → eq φ := all_three_quaternion_tests_extend_to_the_same_compact_first_jet

end KnotHolonomy.ProofExecution20261113.OriginalAllThreeQuaternionTestsExtendToTheSameCompactFirstJet
