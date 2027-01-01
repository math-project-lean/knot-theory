import LocalPair
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Function Knot036.Chart
open KnotHolonomy.FullContracts20261013 ASDGeometry
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms

/- A change of frame with orthonormal columns preserves the sum of
   squares of any linear probe, including complex-valued probes viewed
   as maps into a real inner product space. -/
private theorem row_square {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : Fin 4 → ℝ) (z : Fin 4 → V) :
    ‖∑ j, c j • z j‖ ^ 2 =
      ∑ j, ∑ k, (c j * c k) * inner ℝ (z j) (z k) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

private theorem column_contraction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : ∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)
    (z : Fin 4 → V) (j : Fin 4) :
    (∑ i, ∑ k, (R i j * R i k) * inner ℝ (z j) (z k)) = ‖z j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hR]
  simp [ite_mul]

private theorem probe_square {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i, f i = ∑ j, R i j • e j)
    (hR : ∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)
    (L : Plane →ₗ[ℝ] V) :
    (∑ i, ‖L (f i)‖ ^ 2) = ∑ i, ‖L (e i)‖ ^ 2 := by
  have step (i : Fin 4) :
      ‖L (f i)‖ ^ 2 = ∑ j, ∑ k, (R i j * R i k) * inner ℝ (L (e j)) (L (e k)) := by
    rw [hf, map_sum]
    simp only [map_smul]
    exact row_square (R i) (fun j => L (e j))
  simp_rw [step]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => column_contraction R hR (fun i => L (e i)) j

/- Exchange slots only after taking the norm square. This keeps all
   signs in the alternating identities, outside the Parseval step. -/
private theorem pair_total (e f : Fin 4 → Plane) (h : Plane → Plane → ℝ)
    (hs : ∀ x y, h x y = h y x)
    (hr : ∀ x, (∑ i, h x (f i)) = ∑ i, h x (e i)) :
    (∑ i, ∑ j, h (f i) (f j)) = ∑ i, ∑ j, h (e i) (e j) := by
  calc
    _ = ∑ i, ∑ j, h (f i) (e j) := Finset.sum_congr rfl fun i _ => hr (f i)
    _ = ∑ j, ∑ i, h (e j) (f i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hs _ _
    _ = _ := Finset.sum_congr rfl fun j _ => hr (e j)

private theorem triple_total (e f : Fin 4 → Plane) (h : Plane → Plane → Plane → ℝ)
    (hs : ∀ x y z, h x y z = h y x z)
    (ht : ∀ x y z, h x y z = h x z y)
    (hr : ∀ x y, (∑ i, h x y (f i)) = ∑ i, h x y (e i)) :
    (∑ i, ∑ j, ∑ k, h (f i) (f j) (f k)) = ∑ i, ∑ j, ∑ k, h (e i) (e j) (e k) := by
  have first (y z : Plane) : (∑ i, h (f i) y z) = ∑ i, h (e i) y z := by
    have rot (x : Plane) : h x y z = h y z x := (hs x y z).trans (ht y x z)
    simp_rw [rot]
    exact hr y z
  calc
    _ = ∑ i, ∑ j, ∑ k, h (f i) (e j) (e k) :=
      Finset.sum_congr rfl fun i _ => pair_total e f (h (f i)) (ht _) (hr _)
    _ = ∑ i, ∑ j, ∑ k, h (e i) (e j) (e k) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ∑ k, h (e i) (e j) (e k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => h (e i) (e j) (e k))]
      exact Finset.sum_congr rfl fun k _ => first (e j) (e k)

/- In the native order the fifth coordinate is 31, not 13. -/
private theorem ordered_sum (h : Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 6, h (pairFirst k) (pairSecond k)) =
      h 0 1 + h 0 2 + h 0 3 + h 2 3 + h 3 1 + h 1 2 := by
  rw [Fin.sum_univ_six]
  rfl

private theorem symmetric_sum (h : Fin 4 → Fin 4 → ℝ)
    (diag : ∀ i, h i i = 0) (symm : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j, h i j) = 2 * ∑ k : Fin 6, h (pairFirst k) (pairSecond k) := by
  rw [ordered_sum]
  simp only [Fin.sum_univ_four, diag]
  rw [symm 1 0, symm 2 0, symm 3 0, symm 2 1, symm 1 3, symm 3 2]
  simp only [zero_add, add_zero]
  rw [two_mul]
  ac_rfl

private theorem pair_symmetric (B : Plane [⋀^Fin 2]→L[ℝ] ℝ) (x y : Plane) :
    ‖B ![x,y]‖ ^ 2 = ‖B ![y,x]‖ ^ 2 := by
  have swap : (![x,y] : Fin 2 → Plane) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  have neg : B ![y,x] = -B ![x,y] := by
    rw [← swap]
    exact B.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)
  rw [neg, norm_neg]

private theorem pair_probe (B : Plane [⋀^Fin 2]→L[ℝ] ℝ) (x : Plane) :
    ∃ L : Plane →ₗ[ℝ] ℝ, ∀ y, L y = B ![x,y] := by
  let C := B.toContinuousMultilinearMap.toMultilinearMap
  refine ⟨C.toLinearMap ![x,0] 1, ?_⟩
  intro y
  have h : Function.update (![x,0] : Fin 2 → Plane) 1 y = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change B (Function.update (![x,0] : Fin 2 → Plane) 1 y) = _
  rw [h]

private theorem pair_count (B : Plane [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → Plane) :
    (∑ i, ∑ j, ‖B ![e i,e j]‖ ^ 2) =
      2 * ∑ k : Fin 6, ‖B ![e (pairFirst k),e (pairSecond k)]‖ ^ 2 := by
  refine symmetric_sum (fun i j => ‖B ![e i,e j]‖ ^ 2) ?_ (fun i j => pair_symmetric B _ _)
  intro i
  have h : B ![e i,e i] = 0 :=
    B.map_eq_zero_of_eq ![e i,e i] (i := 0) (j := 1) rfl (by decide)
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/- Taking the real part after subtraction is definitionally the
   difference of the two real coordinates. The norm here is the
   Euclidean norm on the actual six entries, with no scale factor. -/
private theorem pair_difference (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    let r := fun a : Plane [⋀^Fin 2]→L[ℝ] ℂ =>
      (WithLp.toLp 2 (fun k => (a ![e (pairFirst k),e (pairSecond k)]).re) :
        EuclideanSpace ℝ (Fin 6))
    let B := Complex.reCLM.compContinuousAlternatingMap (b - b')
    (∑ i, ∑ j, ‖B ![e i,e j]‖ ^ 2) = 2 * ‖r b - r b'‖ ^ 2 := by
  intro r B
  rw [pair_count, EuclideanSpace.norm_sq_eq]
  congr 1

private theorem first_exchange (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (x y z : Plane) :
    ‖d ![x,y,z]‖ ^ 2 = ‖d ![y,x,z]‖ ^ 2 := by
  have swap : (![x,y,z] : Fin 3 → Plane) ∘ Equiv.swap 0 1 = ![y,x,z] := by
    funext i
    fin_cases i <;> rfl
  have neg : d ![y,x,z] = -d ![x,y,z] := by
    rw [← swap]
    exact d.map_swap (v := ![x,y,z]) (i := 0) (j := 1) (by decide)
  rw [neg, norm_neg]

private theorem last_exchange (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (x y z : Plane) :
    ‖d ![x,y,z]‖ ^ 2 = ‖d ![x,z,y]‖ ^ 2 := by
  have swap : (![x,y,z] : Fin 3 → Plane) ∘ Equiv.swap 1 2 = ![x,z,y] := by
    funext i
    fin_cases i <;> rfl
  have neg : d ![x,z,y] = -d ![x,y,z] := by
    rw [← swap]
    exact d.map_swap (v := ![x,y,z]) (i := 1) (j := 2) (by decide)
  rw [neg, norm_neg]

private theorem triple_probe (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (x y : Plane) :
    ∃ L : Plane →ₗ[ℝ] ℂ, ∀ z, L z = d ![x,y,z] := by
  let C := d.toContinuousMultilinearMap.toMultilinearMap
  refine ⟨C.toLinearMap ![x,y,0] 2, ?_⟩
  intro z
  have h : Function.update (![x,y,0] : Fin 3 → Plane) 2 z = ![x,y,z] := by
    funext i
    fin_cases i <;> simp
  change d (Function.update (![x,y,0] : Fin 3 → Plane) 2 z) = _
  rw [h]

/- Once the first pair has been counted, each increasing triple has
   three choices for the remaining argument. -/
private theorem triple_multiplicity (h : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (diag₁ : ∀ i k, h i i k = 0)
    (diag₂ : ∀ i j, h i j i = 0)
    (diag₃ : ∀ i j, h i j j = 0)
    (hs : ∀ i j k, h i j k = h j i k)
    (ht : ∀ i j k, h i j k = h i k j) :
    (∑ i, ∑ j, ∑ k, h i j k) = 6 * (h 1 2 3 + h 0 2 3 + h 0 1 3 + h 0 1 2) := by
  have count := symmetric_sum (fun i j => ∑ k, h i j k)
    (fun i => by simp only [diag₁, Finset.sum_const_zero])
    (fun i j => Finset.sum_congr rfl fun k _ => hs i j k)
  rw [count, ordered_sum (fun i j => ∑ k, h i j k)]
  simp only [Fin.sum_univ_four, diag₂, diag₃, add_zero, zero_add]
  rw [ht 0 2 1, ht 0 3 1, ht 0 3 2,
      ht 2 3 0, hs 2 0 3, ht 2 3 1, hs 2 1 3,
      hs 3 1 0, ht 1 3 0, hs 1 0 3, hs 3 1 2, ht 1 3 2,
      ht 1 2 0, hs 1 0 2]
  ring

/- Fin.removeNth lists the surviving arguments in increasing order.
   We compare the four tuples themselves before applying the form. -/
private theorem omitted_slots (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    (∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2) =
      ‖d ![e 1,e 2,e 3]‖ ^ 2 + ‖d ![e 0,e 2,e 3]‖ ^ 2 +
      ‖d ![e 0,e 1,e 3]‖ ^ 2 + ‖d ![e 0,e 1,e 2]‖ ^ 2 := by
  have a : (0 : Fin 4).removeNth e = ![e 1,e 2,e 3] := by
    funext i
    fin_cases i <;> rfl
  have b : (1 : Fin 4).removeNth e = ![e 0,e 2,e 3] := by
    funext i
    fin_cases i <;> rfl
  have c : (2 : Fin 4).removeNth e = ![e 0,e 1,e 3] := by
    funext i
    fin_cases i <;> rfl
  have t : (3 : Fin 4).removeNth e = ![e 0,e 1,e 2] := by
    funext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_four, a, b, c, t]

private theorem triple_count (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    (∑ i, ∑ j, ∑ k, ‖d ![e i,e j,e k]‖ ^ 2) =
      6 * ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := by
  rw [omitted_slots]
  refine triple_multiplicity (fun i j k => ‖d ![e i,e j,e k]‖ ^ 2) ?_ ?_ ?_
    (fun i j k => first_exchange d _ _ _) (fun i j k => last_exchange d _ _ _)
  · intro i k
    have hz : d ![e i,e i,e k] = 0 :=
      d.map_eq_zero_of_eq ![e i,e i,e k] (i := 0) (j := 1) rfl (by decide)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · intro i j
    have hz : d ![e i,e j,e i] = 0 :=
      d.map_eq_zero_of_eq ![e i,e j,e i] (i := 0) (j := 2) rfl (by decide)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · intro i j
    have hz : d ![e i,e j,e j] = 0 :=
      d.map_eq_zero_of_eq ![e i,e j,e j] (i := 1) (j := 2) rfl (by decide)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

private theorem difference_preserved (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i, f i = ∑ j, R i j • e j)
    (hR : ∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)
    (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) :
    let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (g : Fin 4 → Plane) =>
      (WithLp.toLp 2 (fun k => (a ![g (pairFirst k),g (pairSecond k)]).re) :
        EuclideanSpace ℝ (Fin 6))
    ‖r b f - r b' f‖ ^ 2 = ‖r b e - r b' e‖ ^ 2 := by
  intro r
  let B := Complex.reCLM.compContinuousAlternatingMap (b - b')
  have hr (x : Plane) : (∑ i, ‖B ![x,f i]‖ ^ 2) = ∑ i, ‖B ![x,e i]‖ ^ 2 := by
    obtain ⟨L, hL⟩ := pair_probe B x
    simp_rw [← hL]
    exact probe_square e f R hf hR L
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  exact (pair_difference b b' f).symm.trans
    ((pair_total e f (fun x y => ‖B ![x,y]‖ ^ 2) (pair_symmetric B) hr).trans
      (pair_difference b b' e))

private theorem omitted_preserved (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : ∀ i, f i = ∑ j, R i j • e j)
    (hR : ∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)
    (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) :
    (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := by
  have hr (x y : Plane) : (∑ i, ‖d ![x,y,f i]‖ ^ 2) = ∑ i, ‖d ![x,y,e i]‖ ^ 2 := by
    obtain ⟨L, hL⟩ := triple_probe d x y
    simp_rw [← hL]
    exact probe_square e f R hf hR L
  apply mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)
  exact (triple_count d f).symm.trans
    ((triple_total e f (fun x y z => ‖d ![x,y,z]‖ ^ 2)
      (first_exchange d) (last_exchange d) hr).trans (triple_count d e))

theorem two_and_three_form_readings_preserve_their_squared_norms :
  ∀ (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i, f i = ∑ j, R i j • e j) →
    (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0) →
    let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (g : Fin 4 → Plane) =>
      (WithLp.toLp 2 (fun k => (a ![g (pairFirst k),g (pairSecond k)]).re) :
        EuclideanSpace ℝ (Fin 6))
    ∀ (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ),
      ‖r b f - r b' f‖ ^ 2 = ‖r b e - r b' e‖ ^ 2 ∧
      (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := by
  intro e f R hf hR r b b' d
  exact ⟨difference_preserved e f R hf hR b b', omitted_preserved e f R hf hR d⟩

private theorem checkedExpected :
  ∀ (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i, f i = ∑ j, R i j • e j) →
    (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0) →
    let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (g : Fin 4 → Plane) =>
      (WithLp.toLp 2 (fun k => (a ![g (pairFirst k),g (pairSecond k)]).re) :
        EuclideanSpace ℝ (Fin 6))
    ∀ (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ),
      ‖r b f - r b' f‖ ^ 2 = ‖r b e - r b' e‖ ^ 2 ∧
      (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := two_and_three_form_readings_preserve_their_squared_norms

end KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms
