import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionConnectionHasOneStrongLowerMatrix

section Readings

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- A field fixed across the sequence can still depend on the space variable.
   Insert it as the coefficient of a bilinear observation of the two constant
   real words 1. This does not require any finite-dimensionality of the target. -/
private def liftField : E →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] E :=
  (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] E)
    (ContinuousLinearMap.id ℝ ℝ)).comp
      (ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ))

private theorem liftField_apply (v : E) (a b : ℝ) :
    liftField v a b = a • b • v := by
  rfl

private theorem smooth_field_reading
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (u : E4 → E) (hu : ContDiff ℝ ∞ u) :
    StrongReadAt 3 x₀ (fun _ => u) := by
  obtain ⟨_, constRead, _, _, observe⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  let one : ℕ → E4 → ℝ := fun _ _ => 1
  have hOne : StrongReadAt 3 x₀ one := constRead (1 : ℝ)
  let T : E4 → ℝ →L[ℝ] ℝ →L[ℝ] E := fun z => liftField (u z)
  have hT : ContDiff ℝ ∞ T := by
    have hL : ContDiff ℝ ∞ (fun v : E => liftField v) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E)
        (F := ℝ →L[ℝ] ℝ →L[ℝ] E) liftField
    exact hL.comp hu
  have hread : StrongReadAt 3 x₀ (fun n z => T z (one n z) (one n z)) :=
    observe one one Set.univ T hOne hOne isOpen_univ (Set.mem_univ x₀) hT.contDiffOn
  have he : (fun n z => T z (one n z) (one n z)) = (fun _ : ℕ => u) := by
    funext n z
    change liftField (u z) 1 1 = u z
    rw [liftField_apply, one_smul, one_smul]
  rw [he] at hread
  exact hread

/- Subtraction uses the two summands at exactly the same index n. -/
private theorem sub_readings
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (u v : ℕ → E4 → E)
    (hu : StrongReadAt 3 x₀ u) (hv : StrongReadAt 3 x₀ v) :
    StrongReadAt 3 x₀ (fun n z => u n z - v n z) := by
  obtain ⟨_, _, mapRead, sumRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  let negate : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  have hn : StrongReadAt 3 x₀ (fun n z => negate (v n z)) :=
    mapRead negate v hv
  let pair : Fin 2 → ℕ → E4 → E :=
    fun i => if i = 0 then u else fun n z => negate (v n z)
  have hp : ∀ i, StrongReadAt 3 x₀ (pair i) := by
    intro i
    by_cases hi : i = 0
    · simpa only [pair, ite_eq_left hi] using hu
    · simpa only [pair, ite_eq_right hi] using hn
  have hsum := sumRead pair hp
  have he : (fun n z => ∑ i : Fin 2, pair i n z) =
      (fun n z => u n z - v n z) := by
    funext n z
    rw [Fin.sum_univ_two]
    change u n z + -v n z = u n z - v n z
    exact (sub_eq_add_neg _ _).symm
  rw [he] at hsum
  exact hsum

/- A real coefficient multiplies the observation on the left. We only need
   the scalar product law here, even when the original words are quaternionic. -/
private theorem weighted_reading
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (p : E4 → ℝ) (w : ℕ → E4 → ℝ)
    (hp : ContDiff ℝ ∞ p) (hw : StrongReadAt 3 x₀ w) :
    StrongReadAt 3 x₀ (fun n z => p z * w n z) := by
  obtain ⟨_, _, _, _, observe⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  have hr : StrongReadAt 3 x₀ (fun _ => p) :=
    smooth_field_reading hx p hp
  let T : E4 → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun _ => ContinuousLinearMap.mul ℝ ℝ
  have hT : ContDiffOn ℝ ∞ T Set.univ := contDiffOn_const
  exact observe (fun _ => p) w Set.univ T hr hw isOpen_univ (Set.mem_univ x₀) hT

end Readings

section Connection

/- The test quaternion occupies opposite slots on the two sides of the
   connection. In particular the second action is *left* multiplication by q. -/
private def rightAction (q : Quaternion ℝ) : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  (ContinuousLinearMap.mul ℝ (Quaternion ℝ)).flip q

private def leftAction (q : Quaternion ℝ) : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  ContinuousLinearMap.mul ℝ (Quaternion ℝ) q

private theorem connection_reading
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (B : E4 → Quaternion ℝ) (C : ℕ → E4 → Quaternion ℝ)
    (hB : ContDiff ℝ ∞ B) (hC : StrongReadAt 3 x₀ C)
    (q : Quaternion ℝ) :
    StrongReadAt 3 x₀ (fun n z => B z * q - q * C n z) := by
  obtain ⟨_, _, mapRead, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  have hb : StrongReadAt 3 x₀ (fun _ => B) :=
    smooth_field_reading hx B hB
  have hr : StrongReadAt 3 x₀ (fun _ z => B z * q) :=
    mapRead (rightAction q) (fun _ => B) hb
  have hl : StrongReadAt 3 x₀ (fun n z => q * C n z) :=
    mapRead (leftAction q) C hC
  exact sub_readings hx (fun _ z => B z * q) (fun n z => q * C n z) hr hl

/- l is the test direction and s is the coordinate of the output. -/
private theorem tested_connection_reading
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (B : E4 → Quaternion ℝ) (C : ℕ → E4 → Quaternion ℝ)
    (hB : ContDiff ℝ ∞ B) (hC : StrongReadAt 3 x₀ C)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (l s : Fin 4) :
    StrongReadAt 3 x₀ (fun n z => ⟪b s, B z * b l - b l * C n z⟫_ℝ) := by
  obtain ⟨_, _, mapRead, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  let T : Quaternion ℝ →L[ℝ] ℝ := innerSL ℝ (b s)
  let w : ℕ → E4 → Quaternion ℝ := fun n z => B z * b l - b l * C n z
  have hw : StrongReadAt 3 x₀ w := connection_reading hx B C hB hC (b l)
  exact mapRead T w hw

private theorem weighted_connection_readings
    {x₀ : E4} (hx : x₀ ∈ Metric.ball (0 : E4) 1)
    (p : Fin 4 → E4 → ℝ)
    (B : Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (hp : ∀ j, ContDiff ℝ ∞ (p j))
    (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hC : ∀ j, StrongReadAt 3 x₀ (C j))
    (l s : Fin 4) :
    ∀ j, StrongReadAt 3 x₀ (fun n z =>
      p j z * ⟪b s, B j z * b l - b l * C j n z⟫_ℝ) := by
  let entry := fun (j : Fin 4) (n : ℕ) (z : E4) =>
    ⟪b s, B j z * b l - b l * C j n z⟫_ℝ
  have hentry : ∀ j, StrongReadAt 3 x₀ (entry j) := by
    intro j
    exact tested_connection_reading hx (B j) (C j) (hB j) (hC j) b l s
  let term := fun (j : Fin 4) (n : ℕ) (z : E4) => p j z * entry j n z
  have hterm : ∀ j, StrongReadAt 3 x₀ (term j) := by
    intro j
    exact weighted_reading hx (p j) (entry j) (hp j) (hentry j)
  exact hterm

end Connection

section Correction

/- The only derivatives needed for the correction are derivatives of the
   fixed principal coefficients, taken in the actual Cartesian directions. -/
private def directional (j : Fin 4) (v : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))

private theorem smooth_directional
    (j : Fin 4) (v : E4 → ℝ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (directional j v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) :=
    hv.fderiv_right (m := ∞) (by simp)
  have he : ContDiff ℝ ∞ (fun _ : E4 => (EuclideanSpace.single j (1 : ℝ) : E4)) :=
    contDiff_const
  exact hd.clm_apply he

private theorem smooth_divergence
    (p : Fin 4 → E4 → ℝ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) :
    ContDiff ℝ ∞ (fun x => ∑ j, directional j (p j) x) := by
  exact ContDiff.sum (f := fun j => directional j (p j))
    (fun j _ => smooth_directional j (p j) (hp j))

private def diagonalCorrection
    (p : Fin 4 → E4 → ℝ) (a s l : Fin 4) (x : E4) : ℝ :=
  if a = 0 ∧ s = l then ∑ j, directional j (p j) x else 0

private theorem smooth_diagonal_correction
    (p : Fin 4 → E4 → ℝ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j))
    (a s l : Fin 4) :
    ContDiff ℝ ∞ (diagonalCorrection p a s l) := by
  by_cases h : a = 0 ∧ s = l
  · have he : diagonalCorrection p a s l =
        (fun x => ∑ j, directional j (p j) x) := by
      funext x
      simp only [diagonalCorrection, ite_eq_left h]
    rw [he]
    exact smooth_divergence p hp
  · have he : diagonalCorrection p a s l = (fun _ => 0) := by
      funext x
      simp only [diagonalCorrection, ite_eq_right h]
    rw [he]
    exact contDiff_const

end Correction

theorem every_real_entry_of_the_quaternion_lower_matrix_has_the_same_strong_reading :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ l s a i : Fin 4, StrongReadAt 3 x₀ (h l s a i) := by
  intro x₀ hx P B C b hP hB hC d L h l s a i
  let p : Fin 4 → E4 → ℝ := fun j => P a j i
  have hp : ∀ j, ContDiff ℝ ∞ (p j) := fun j => hP a j i
  obtain ⟨_, _, _, sumRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  let term : Fin 4 → ℕ → E4 → ℝ :=
    fun j n x => p j x * ⟪b s, L j n x (b l)⟫_ℝ
  have hterm : ∀ j, StrongReadAt 3 x₀ (term j) :=
    weighted_connection_readings hx p B C b hp hB hC l s
  let raw : ℕ → E4 → ℝ :=
    fun n x => ∑ j, p j x * ⟪b s, L j n x (b l)⟫_ℝ
  have hraw : StrongReadAt 3 x₀ raw := sumRead term hterm
  let correction : E4 → ℝ :=
    fun x => if a = 0 ∧ s = l then ∑ j, d j (p j) x else 0
  have hcorrection : ContDiff ℝ ∞ correction :=
    smooth_diagonal_correction p hp a s l
  have hfixed : StrongReadAt 3 x₀ (fun _ => correction) :=
    smooth_field_reading hx correction hcorrection
  change StrongReadAt 3 x₀ (fun n x => raw n x - correction x)
  exact sub_readings hx raw (fun _ => correction) hraw hfixed

private theorem checkedExpected :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ l s a i : Fin 4, StrongReadAt 3 x₀ (h l s a i) := every_real_entry_of_the_quaternion_lower_matrix_has_the_same_strong_reading

end KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionConnectionHasOneStrongLowerMatrix
