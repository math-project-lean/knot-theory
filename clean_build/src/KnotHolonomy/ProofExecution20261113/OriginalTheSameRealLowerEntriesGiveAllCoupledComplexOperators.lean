import KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionConnectionHasOneStrongLowerMatrix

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheQuaternionConnectionHasOneStrongLowerMatrix

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators

/- Each matrix unit is complex linear. The parameter multiplying it is real,
   as required by the scalar observations of the connection. -/
private def matrixUnit (r i : Fin 2 × Fin 2) : C4 →L[ℂ] C4 :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (EuclideanSpace.single r (1 : ℂ))

private def coefficientMap (r i : Fin 2 × Fin 2) : ℝ →L[ℝ] C4 →L[ℂ] C4 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (matrixUnit r i)

private theorem coefficientMap_apply
    (r i : Fin 2 × Fin 2) (c : ℝ) (u : C4) (s : Fin 2 × Fin 2) :
    coefficientMap r i c u s = if s = r then c • u i else 0 := by
  change (c • (u i • (EuclideanSpace.single r (1 : ℂ) : C4))) s = _
  rw [PiLp.smul_apply, PiLp.smul_apply]
  by_cases hs : s = r
  · subst s
    rw [PiLp.single_eq_same, smul_eq_mul, mul_one, ite_eq_left rfl]
  · rw [ite_eq_right hs]
    have hz : (EuclideanSpace.single r (1 : ℂ) : C4) s = 0 := by
      simp [hs]
    rw [hz, smul_zero, smul_zero]

private theorem sum_coordinate
    (T : (Fin 2 × Fin 2) → C4 →L[ℂ] C4)
    (u : C4) (s : Fin 2 × Fin 2) :
    (∑ i, T i) u s = ∑ i, T i u s := by
  rw [_root_.sum_apply]
  exact map_sum (EuclideanSpace.proj (𝕜 := ℂ) s) (fun i => T i u) Finset.univ

/- Sum the elementary operators by columns. At a fixed output coordinate s
   the inner sum has just the single nonzero index r = s. -/
private def assemble
    (p : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ) : C4 →L[ℂ] C4 :=
  ∑ i, ∑ r, coefficientMap r i (p r i)

private theorem assemble_apply
    (p : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ)
    (u : C4) (s : Fin 2 × Fin 2) :
    assemble p u s = ∑ i, p s i • u i := by
  unfold assemble
  rw [sum_coordinate]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sum_coordinate, Finset.sum_eq_single s]
  · rw [coefficientMap_apply, ite_eq_left rfl]
  · intro r _ hr
    rw [coefficientMap_apply, ite_eq_right (Ne.symm hr)]
  · intro h
    exact (h (Finset.mem_univ s)).elim

private theorem smooth_assembly
    (p : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → E4 → ℝ)
    (hp : ∀ r i, ContDiff ℝ ∞ (p r i)) :
    ContDiff ℝ ∞ (fun x => assemble (fun r i => p r i x)) := by
  let term := fun (i r : Fin 2 × Fin 2) (x : E4) =>
    coefficientMap r i (p r i x)
  have ht : ∀ i r, ContDiff ℝ ∞ (term i r) := by
    intro i r
    have hL : ContDiff ℝ ∞ (fun c : ℝ => coefficientMap r i c) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ)
        (F := C4 →L[ℂ] C4) (coefficientMap r i)
    exact hL.comp (hp r i)
  have hc : ∀ i, ContDiff ℝ ∞ (fun x => ∑ r, term i r x) := by
    intro i
    exact ContDiff.sum (f := term i) (fun r _ => ht i r)
  exact ContDiff.sum (f := fun i x => ∑ r, term i r x) (fun i _ => hc i)

theorem the_same_real_entries_produce_the_principal_family_and_all_strong_lower_operators :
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
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ A : Fin 4 → E4 → C4 →L[ℂ] C4,
    ∃ H : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4,
      (∀ j, ContDiff ℝ ∞ (A j)) ∧
      (∀ j x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        A j x u r = ∑ i : Fin 2 × Fin 2, P (coord r) j (coord i) x • u i) ∧
      (∀ l s, StrongReadAt 3 x₀ (H l s)) ∧
      (∀ l s n x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        H l s n x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) n x • u i) := by
  intro x₀ hx P B C b hP hB hC d L h coord
  have hh : ∀ l s a i, StrongReadAt 3 x₀ (h l s a i) :=
    every_real_entry_of_the_quaternion_lower_matrix_has_the_same_strong_reading
      x₀ hx P B C b hP hB hC
  obtain ⟨_, _, mapRead, sumRead, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x₀ hx
  let A := fun (j : Fin 4) (x : E4) =>
    assemble (fun r i => P (coord r) j (coord i) x)
  let H := fun (l s : Fin 4) (n : ℕ) (x : E4) =>
    assemble (fun r i => h l s (coord r) (coord i) n x)
  refine ⟨A, H, ?_, ?_, ?_, ?_⟩
  · intro j
    exact smooth_assembly (fun r i => P (coord r) j (coord i))
      (fun r i => hP (coord r) j (coord i))
  · intro j x u r
    exact assemble_apply (fun t i => P (coord t) j (coord i) x) u r
  · intro l s
    let term := fun (i r : Fin 2 × Fin 2) (n : ℕ) (x : E4) =>
      coefficientMap r i (h l s (coord r) (coord i) n x)
    have ht : ∀ i r, StrongReadAt 3 x₀ (term i r) := by
      intro i r
      exact mapRead (coefficientMap r i) (h l s (coord r) (coord i))
        (hh l s (coord r) (coord i))
    let column := fun (i : Fin 2 × Fin 2) (n : ℕ) (x : E4) =>
      ∑ r, term i r n x
    have hc : ∀ i, StrongReadAt 3 x₀ (column i) := by
      intro i
      exact sumRead (term i) (ht i)
    exact sumRead column hc
  · intro l s n x u r
    exact assemble_apply (fun t i => h l s (coord t) (coord i) n x) u r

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
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ A : Fin 4 → E4 → C4 →L[ℂ] C4,
    ∃ H : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4,
      (∀ j, ContDiff ℝ ∞ (A j)) ∧
      (∀ j x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        A j x u r = ∑ i : Fin 2 × Fin 2, P (coord r) j (coord i) x • u i) ∧
      (∀ l s, StrongReadAt 3 x₀ (H l s)) ∧
      (∀ l s n x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        H l s n x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) n x • u i) := the_same_real_entries_produce_the_principal_family_and_all_strong_lower_operators

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators
