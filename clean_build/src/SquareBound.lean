import OperatorSquare

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)

private theorem compact_family_norm_bound {I X Z : Type*} [Fintype I] [TopologicalSpace X]
    [NormedAddCommGroup Z] {T : Set X} (hT : IsCompact T)
    (f : I → X → Z) (hf : ∀ i, ContinuousOn (f i) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ T → ‖f i x‖ ≤ C := by
  classical
  choose B hB using fun i => hT.exists_bound_of_continuousOn (hf i)
  let C := ∑ i, max (B i) 0
  have hNonneg (i : I) : 0 ≤ max (B i) 0 := le_max_right _ _
  refine ⟨C, Finset.sum_nonneg (fun i _ => hNonneg i), fun i x hx => ?_⟩
  exact (hB i x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)))

private theorem norm_four_sum_le (v : Fin 4 → Fibre) (m : ℝ) (h : ∀ j, ‖v j‖ ≤ m) :
    ‖∑ j, v j‖ ≤ 4 * m := by
  calc
    _ ≤ ∑ j, ‖v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, m := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem norm_add_three_le (u v w : Fibre) :
    ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
  (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)


theorem square_bound {Y : Type*} [TopologicalSpace Y]
    (K : Set Y) (hk : IsCompact K) (U L : Set Plane) (hu : IsOpen U) (hl : IsCompact L) (hlu : L ⊆ U)
    (A : Y → FirstMatrix) (B : Y → ZeroMatrix) (a : Y → FirstMatrix) (b : Y → ZeroMatrix)
    (ha : ∀ y ∈ K, ∀ k, ContDiffOn ℝ ∞ (a y k) U)
    (hb : ∀ y ∈ K, ContDiffOn ℝ ∞ (b y) U)
    (hA : ∀ j, ContinuousOn (fun q : Y × Plane => A q.1 j q.2) (K ×ˢ L))
    (hB : ContinuousOn (fun q : Y × Plane => B q.1 q.2) (K ×ˢ L))
    (hca : ∀ j, ContinuousOn (fun q : Y × Plane => a q.1 j q.2) (K ×ˢ L))
    (hcb : ContinuousOn (fun q : Y × Plane => b q.1 q.2) (K ×ˢ L))
    (haD : ∀ j k, ContinuousOn (fun q : Y × Plane => fderiv ℝ (a q.1 k) q.2 (e j)) (K ×ˢ L))
    (hbD : ∀ j, ContinuousOn (fun q : Y × Plane => fderiv ℝ (b q.1) q.2 (e j)) (K ×ˢ L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ x ∈ L, ∀ f : Plane → Fibre, ContDiff ℝ ∞ f →
      ∀ r : ℝ, 0 ≤ r → ‖f x‖ ≤ r → (∀ j, ‖slotD j f x‖ ≤ r) →
        ‖operate (a y) (b y) f x‖ ≤ M * r ∧
        ((∀ j k, ‖slotD j (slotD k f) x‖ ≤ r) →
          ‖operate (A y) (B y) (operate (a y) (b y) f) x‖ ≤ M * r) := by
  have hKL := hk.prod hl
  obtain ⟨CA, hCA, bA⟩ := compact_family_norm_bound hKL (fun j q => A q.1 j q.2) hA
  obtain ⟨CB, bB⟩ := hKL.exists_bound_of_continuousOn hB
  obtain ⟨ca, hCa, ba⟩ := compact_family_norm_bound hKL (fun j q => a q.1 j q.2) hca
  obtain ⟨cb, bb⟩ := hKL.exists_bound_of_continuousOn hcb
  obtain ⟨CaD, hCaD, baD⟩ := compact_family_norm_bound hKL
    (fun (j : Fin 4 × Fin 4) q => fderiv ℝ (a q.1 j.2) q.2 (e j.1)) (fun j => haD j.1 j.2)
  obtain ⟨CbD, hCbD, bbD⟩ := compact_family_norm_bound hKL
    (fun j q => fderiv ℝ (b q.1) q.2 (e j)) hbD
  have hCB : 0 ≤ max CB 0 := le_max_right _ _
  have hCb : 0 ≤ max cb 0 := le_max_right _ _
  let C := CA + max CB 0 + ca + max cb 0 + CaD + CbD + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCA, hCB, hCa, hCb, hCaD, hCbD]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let M := 45 * C ^ 2
  refine ⟨M, mul_nonneg (by norm_num) (sq_nonneg C), ?_⟩
  intro y hy x hx f hf r hr h0 h1
  have hq : (y, x) ∈ K ×ˢ L := ⟨hy, hx⟩
  have hA' (j : Fin 4) : ‖A y j x‖ ≤ C :=
    (bA j (y, x) hq).trans (by dsimp only [C]; linarith only [hCB, hCa, hCb, hCaD, hCbD])
  have hB' : ‖B y x‖ ≤ C :=
    ((bB (y, x) hq).trans (le_max_left _ _)).trans
      (by dsimp only [C]; linarith only [hCA, hCa, hCb, hCaD, hCbD])
  have ha' (j : Fin 4) : ‖a y j x‖ ≤ C :=
    (ba j (y, x) hq).trans (by dsimp only [C]; linarith only [hCA, hCB, hCb, hCaD, hCbD])
  have hb' : ‖b y x‖ ≤ C :=
    ((bb (y, x) hq).trans (le_max_left _ _)).trans
      (by dsimp only [C]; linarith only [hCA, hCB, hCa, hCaD, hCbD])
  have haD' (j k : Fin 4) : ‖fderiv ℝ (a y k) x (e j)‖ ≤ C :=
    (baD (j, k) (y, x) hq).trans (by dsimp only [C]; linarith only [hCA, hCB, hCa, hCb, hCbD])
  have hbD' (j : Fin 4) : ‖fderiv ℝ (b y) x (e j)‖ ≤ C :=
    (bbD j (y, x) hq).trans (by dsimp only [C]; linarith only [hCA, hCB, hCa, hCb, hCaD])
  have hApply (T : Fibre →L[ℝ] Fibre) (v : Fibre) (hT : ‖T‖ ≤ C) (hv : ‖v‖ ≤ r) :
      ‖T v‖ ≤ C * r :=
    (T.le_opNorm v).trans (mul_le_mul hT hv (norm_nonneg _) hC₀)
  let m := C ^ 2 * r
  have hApply₂ (T P : Fibre →L[ℝ] Fibre) (v : Fibre)
      (hT : ‖T‖ ≤ C) (hP : ‖P‖ ≤ C) (hv : ‖v‖ ≤ r) : ‖T (P v)‖ ≤ m := by
    calc
      _ ≤ ‖T‖ * ‖P v‖ := T.le_opNorm _
      _ ≤ C * (C * r) := mul_le_mul hT (hApply P v hP hv) (norm_nonneg _) hC₀
      _ = m := by dsimp only [m]; ring
  constructor
  · change ‖b y x (f x) + ∑ j, a y j x (slotD j f x)‖ ≤ M * r
    have hSum := norm_four_sum_le (fun j => a y j x (slotD j f x)) (C * r)
      (fun j => hApply (a y j x) _ (ha' j) (h1 j))
    have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_nonneg hC₀ (sub_nonneg.mpr hC)]
    have hM : 5 * C ≤ M := by dsimp only [M]; nlinarith only [hC₂, sq_nonneg C]
    calc
      _ ≤ ‖b y x (f x)‖ + ‖∑ j, a y j x (slotD j f x)‖ := norm_add_le _ _
      _ ≤ C * r + 4 * (C * r) := add_le_add (hApply (b y x) _ hb' h0) hSum
      _ = 5 * C * r := by ring
      _ ≤ M * r := mul_le_mul_of_nonneg_right hM hr
  · intro h2
    rw [operate_operate (A y) (B y) (a y) (b y) U hu (ha y hy) (hb y hy) f hf.contDiffOn x (hlu hx)]
    let z₀ := B y x (b y x (f x)) + ∑ j, A y j x (fderiv ℝ (b y) x (e j) (f x))
    let z₁ := ∑ k, (B y x (a y k x (slotD k f x)) + A y k x (b y x (slotD k f x)) +
      ∑ j, A y j x (fderiv ℝ (a y k) x (e j) (slotD k f x)))
    let z₂ := ∑ j, ∑ k, A y j x (a y k x (slotD j (slotD k f) x))
    have hz₀ : ‖z₀‖ ≤ 5 * m := by
      have hSum := norm_four_sum_le (fun j => A y j x (fderiv ℝ (b y) x (e j) (f x))) m
        (fun j => hApply₂ (A y j x) _ _ (hA' j) (hbD' j) h0)
      calc
        _ ≤ ‖B y x (b y x (f x))‖ + ‖∑ j, A y j x (fderiv ℝ (b y) x (e j) (f x))‖ :=
          norm_add_le _ _
        _ ≤ m + 4 * m := add_le_add (hApply₂ (B y x) (b y x) _ hB' hb' h0) hSum
        _ = _ := by ring
    have hz₁ : ‖z₁‖ ≤ 24 * m := by
      refine (norm_four_sum_le _ (6 * m) (fun k => ?_)).trans_eq (by ring)
      have hSum := norm_four_sum_le (fun j => A y j x (fderiv ℝ (a y k) x (e j) (slotD k f x))) m
        (fun j => hApply₂ (A y j x) _ _ (hA' j) (haD' j k) (h1 k))
      have hLeft := hApply₂ (B y x) (a y k x) _ hB' (ha' k) (h1 k)
      have hRight := hApply₂ (A y k x) (b y x) _ (hA' k) hb' (h1 k)
      exact (norm_add_three_le _ _ _).trans
        ((add_le_add (add_le_add hLeft hRight) hSum).trans_eq (by ring))
    have hz₂ : ‖z₂‖ ≤ 16 * m := by
      refine (norm_four_sum_le _ (4 * m) (fun j => ?_)).trans_eq (by ring)
      exact norm_four_sum_le _ m (fun k =>
        hApply₂ (A y j x) (a y k x) _ (hA' j) (ha' k) (h2 j k))
    change ‖z₀ + z₁ + z₂‖ ≤ M * r
    exact (norm_add_three_le z₀ z₁ z₂).trans
      ((add_le_add (add_le_add hz₀ hz₁) hz₂).trans_eq (by dsimp only [M, m]; ring))

#print axioms square_bound

end Knot036.Chart
end
