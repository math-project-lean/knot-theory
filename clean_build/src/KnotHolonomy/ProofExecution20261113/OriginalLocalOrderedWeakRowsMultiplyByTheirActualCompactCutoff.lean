import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff

universe u

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)

def ExpectedActualLocalOrderedWeakRowsMultiplyByTheirSameCompactCutoff : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (O : Set E4) (m : ℕ) (χ : E4 → ℝ) (J : List (Fin 4) → E4 → V),
    let μ := (volume : Measure E4).restrict O
    let δ := fun (w : List (Fin 4)) (f : E4 → ℝ) =>
      w.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let splits := fun (w : List (Fin 4)) =>
      w.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
        (s.map (fun p => (i :: p.1, p.2))) ++ (s.map (fun p => (p.1, i :: p.2)))) [([], [])]
    let A := fun w x => ((splits w).map (fun p => δ p.1 χ x • J p.2 x)).sum
    IsOpen O → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    (∀ w, w.length ≤ m → MemLp (J w) 2 μ) →
    (∀ w i, w.length < m → weakSixLocalDirection O (J w) (J (i :: w)) i) →
    (∀ w, w.length ≤ m → Function.support (A w) ⊆ tsupport χ ∧ MemLp (A w) 2 volume) ∧
    (∀ w i, w.length < m → weakSixLocalDirection Set.univ (A w) (A (i :: w)) i) ∧
    (∀ w x, (χ =ᶠ[𝓝 x] (fun _ => 1)) → A w x = J w x)

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open private smooth_direction compact_direction support_direction_subset direction_zero_on_open_of_eq_const from
  KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

local notation "Word" => List (Fin 4)

private def orderedDirection (w : Word) (f : E4 → ℝ) : E4 → ℝ :=
  w.foldr (fun i g => D g i) f

private def orderedSplits (w : Word) : List (Word × Word) :=
  w.foldr (fun i s =>
    (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])]

private theorem split_length {w : Word} {p : Word × Word} (h : p ∈ orderedSplits w) :
    p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    have hp : p = ([], []) := by simpa [orderedSplits] using h
    simp [hp]
  | cons i w ih =>
    change p ∈ (orderedSplits w).map (fun q => (i :: q.1, q.2)) ++
      (orderedSplits w).map (fun q => (q.1, i :: q.2)) at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hLength := ih hq
      simp only [List.length_cons]
      omega
    · have hLength := ih hq
      simp only [List.length_cons]
      omega

private theorem ordered_direction_support {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (w : Word) :
    ContDiff ℝ ∞ (orderedDirection w χ) ∧ HasCompactSupport (orderedDirection w χ) ∧
      tsupport (orderedDirection w χ) ⊆ tsupport χ := by
  induction w with
  | nil => exact ⟨hχ, hχc, Subset.rfl⟩
  | cons i w ih =>
    refine ⟨smooth_direction ih.1 i, compact_direction ih.2.1 i, ?_⟩
    exact (support_direction_subset (orderedDirection w χ) i).trans ih.2.2

private theorem ordered_direction_on_constant {U : Set E4} {χ : E4 → ℝ} {c : ℝ}
    (hU : IsOpen U) (hχ : ∀ x ∈ U, χ x = c) (w : Word) :
    ∀ x ∈ U, orderedDirection w χ x = if w = [] then c else 0 := by
  induction w with
  | nil => simpa [orderedDirection] using hχ
  | cons i w ih =>
    intro x hx
    simpa only [orderedDirection, List.foldr_cons, List.cons_ne_nil, ite_false] using
      direction_zero_on_open_of_eq_const hU ih i x hx

private theorem sum_on_empty_left {V : Type u} [AddCommMonoid V] (F : Word → V)
    (w : Word) :
    ((orderedSplits w).map fun p => if p.1 = [] then F p.2 else 0).sum = F w := by
  induction w generalizing F with
  | nil => simp [orderedSplits]
  | cons i w ih =>
    change (((orderedSplits w).map (fun q => (i :: q.1, q.2)) ++
      (orderedSplits w).map (fun q => (q.1, i :: q.2))).map
        (fun p => if p.1 = [] then F p.2 else 0)).sum = F (i :: w)
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.cons_ne_nil, ite_false, List.sum_map_zero, zero_add]
    exact ih (fun v => F (i :: v))

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem supported_scalar_memLp {O : Set E4} {χ : E4 → ℝ} {f : E4 → V}
    (hO : IsOpen O) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hf : MemLp f 2 (volume.restrict O)) :
    MemLp (fun x => χ x • f x) 2 volume := by
  have hProduct : MemLp (fun x => χ x • f x) 2 (volume.restrict O) :=
    (hχ.memLp_top_of_hasCompactSupport hχc _).smul hf
  have hIndicator := (memLp_indicator_iff_restrict hO.measurableSet).mpr hProduct
  have hEq : O.indicator (fun x => χ x • f x) = fun x => χ x • f x := by
    funext x
    by_cases hx : x ∈ O
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)), zero_smul]
  rwa [hEq] at hIndicator

private theorem test_smul_integrable {φ : E4 → ℝ} {f : E4 → V}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hf : MemLp f 2 volume) :
    Integrable (fun x => φ x • f x) volume :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hφc

private theorem weak_compact_scalar_product {O : Set E4} {χ : E4 → ℝ} {f g : E4 → V}
    {i : Fin 4} (hO : IsOpen O) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hf : MemLp f 2 (volume.restrict O))
    (hg : MemLp g 2 (volume.restrict O)) (hWeak : weakSixLocalDirection O f g i) :
    weakSixLocalDirection Set.univ (fun x => χ x • f x)
      (fun x => D χ i x • f x + χ x • g x) i := by
  intro φ hφ hφc _
  let ν : Measure E4 := volume.restrict O
  let A : E4 → V := fun x => φ x • (D χ i x • f x)
  let B : E4 → V := fun x => φ x • (χ x • g x)
  let C : E4 → V := fun x => D φ i x • (χ x • f x)
  have hDχO := (support_direction_subset χ i).trans hχO
  have hA : Integrable A ν :=
    (test_smul_integrable hφ.continuous hφc
      (supported_scalar_memLp hO (smooth_direction hχ i).continuous
        (compact_direction hχc i) hDχO hf)).mono_measure Measure.restrict_le_self
  have hB : Integrable B ν :=
    (test_smul_integrable hφ.continuous hφc
      (supported_scalar_memLp hO hχ.continuous hχc hχO hg)).mono_measure Measure.restrict_le_self
  have hC : Integrable C ν :=
    (test_smul_integrable (smooth_direction hφ i).continuous (compact_direction hφc i)
      (supported_scalar_memLp hO hχ.continuous hχc hχO hf)).mono_measure Measure.restrict_le_self
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hTest : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hχO
  have hEq := hWeak ψ (hχ.mul hφ) hχc.mul_right hTest
  have hLeft : (fun x => ψ x • g x) = B := by
    funext x
    dsimp [ψ, B]
    rw [mul_comm, mul_smul]
  have hRight : (fun x => D ψ i x • f x) = fun x => C x + A x := by
    funext x
    change fderiv ℝ (fun y => χ y * φ y) x (S4StereographicMetric.basis i) • f x = _
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, add_smul]
    dsimp [A, C, D]
    rw [smul_smul, smul_smul, mul_comm (χ x)]
  change (∫ x, ψ x • g x ∂ν) = -(∫ x, D ψ i x • f x ∂ν) at hEq
  rw [hLeft, hRight, integral_add hC hA] at hEq
  have hZero (x : E4) (hx : x ∉ O) : χ x = 0 ∧ D χ i x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hDχO h))⟩
  have hLeftRestrict : (∫ x, A x + B x ∂ν) = ∫ x, A x + B x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [A, B, (hZero x hx).1, (hZero x hx).2])
  have hRightRestrict : (∫ x, C x ∂ν) = ∫ x, C x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [C, (hZero x hx).1])
  simpa only [Measure.restrict_univ, smul_add] using (show
      (∫ x, A x + B x) = -(∫ x, C x) by
    rw [← hLeftRestrict, ← hRightRestrict, integral_add hA hB, hEq]
    abel)

private theorem add_whole_weak_rows {a b c d : E4 → V} {i : Fin 4}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hc : MemLp c 2 volume) (hd : MemLp d 2 volume)
    (hab : weakSixLocalDirection Set.univ a b i) (hcd : weakSixLocalDirection Set.univ c d i) :
    weakSixLocalDirection Set.univ (fun x => a x + c x) (fun x => b x + d x) i := by
  intro φ hφ hφc hφU
  have hAB := hab φ hφ hφc hφU
  have hCD := hcd φ hφ hφc hφU
  simp only [Measure.restrict_univ] at hAB hCD ⊢
  simp only [smul_add]
  rw [integral_add (test_smul_integrable hφ.continuous hφc hb)
      (test_smul_integrable hφ.continuous hφc hd),
    integral_add
      (test_smul_integrable (smooth_direction hφ i).continuous (compact_direction hφc i) ha)
      (test_smul_integrable (smooth_direction hφ i).continuous (compact_direction hφc i) hc),
    hAB, hCD, neg_add]

omit [NormedSpace ℝ V] in
private theorem memLp_list_rows {ι : Type*} (s : List ι) (F : ι → E4 → V)
    (h : ∀ a ∈ s, MemLp (F a) 2 volume) :
    MemLp (fun x => (s.map (fun a => F a x)).sum) 2 volume := by
  induction s with
  | nil => simp
  | cons a s ih =>
    exact (h a List.mem_cons_self).add (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem weak_list_rows {ι : Type*} (s : List ι) (F G : ι → E4 → V) (i : Fin 4)
    (h : ∀ a ∈ s,
      MemLp (F a) 2 volume ∧ MemLp (G a) 2 volume ∧ weakSixLocalDirection Set.univ (F a) (G a) i) :
    weakSixLocalDirection Set.univ (fun x => (s.map (fun a => F a x)).sum)
      (fun x => (s.map (fun a => G a x)).sum) i := by
  induction s with
  | nil => simp [weakSixLocalDirection]
  | cons a s ih =>
    have hA := h a List.mem_cons_self
    have hTail b hb := h b (List.mem_cons_of_mem a hb)
    exact add_whole_weak_rows hA.1 hA.2.1
      (memLp_list_rows s F (fun b hb => (hTail b hb).1))
      (memLp_list_rows s G (fun b hb => (hTail b hb).2.1))
      hA.2.2 (ih hTail)

theorem the_actual_local_ordered_weak_rows_multiply_by_their_same_compact_cutoff :
    ExpectedActualLocalOrderedWeakRowsMultiplyByTheirSameCompactCutoff.{u} := by
  intro V _ _ _ O m χ J μ δ splits A hO hχ hχc hχO hLp hWeak
  have hCut (w : Word) := ordered_direction_support hχ hχc w
  let F : Word × Word → E4 → V := fun p x => orderedDirection p.1 χ x • J p.2 x
  have hTerm (p : Word × Word) (hp : p.2.length ≤ m) : MemLp (F p) 2 volume :=
    supported_scalar_memLp hO (hCut p.1).1.continuous (hCut p.1).2.1
      ((hCut p.1).2.2.trans hχO) (hLp p.2 hp)
  refine ⟨fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    by_contra hxχ
    apply hx
    have ht (p : Word × Word) : orderedDirection p.1 χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hp => hxχ ((hCut p.1).2.2 hp))
    change ((orderedSplits w).map (fun p => orderedDirection p.1 χ x • J p.2 x)).sum = 0
    simp [ht]
  · exact memLp_list_rows (orderedSplits w) F (fun p hp => hTerm p (by
      have hLength := split_length hp
      omega))
  · intro w i hw
    let G : Word × Word → E4 → V := fun p x =>
      D (orderedDirection p.1 χ) i x • J p.2 x + orderedDirection p.1 χ x • J (i :: p.2) x
    have hPair (p : Word × Word) (hp : p ∈ orderedSplits w) :
        MemLp (F p) 2 volume ∧ MemLp (G p) 2 volume ∧ weakSixLocalDirection Set.univ (F p) (G p) i := by
      have hLength := split_length hp
      have hp' : p.2.length < m := by omega
      have hp'' : (i :: p.2).length ≤ m := by simp only [List.length_cons]; omega
      have hf := hLp p.2 hp'.le
      have hg := hLp (i :: p.2) hp''
      have hχ₀ := hCut p.1
      have hχ₁ := hCut (i :: p.1)
      have hχ₀O := hχ₀.2.2.trans hχO
      have hχ₁O := hχ₁.2.2.trans hχO
      refine ⟨hTerm p hp'.le, ?_, ?_⟩
      · exact (supported_scalar_memLp hO hχ₁.1.continuous hχ₁.2.1 hχ₁O hf).add
          (supported_scalar_memLp hO hχ₀.1.continuous hχ₀.2.1 hχ₀O hg)
      · exact weak_compact_scalar_product hO hχ₀.1 hχ₀.2.1 hχ₀O hf hg (hWeak p.2 i hp')
    have hNext : (fun x => ((orderedSplits w).map (fun p => G p x)).sum) = A (i :: w) := by
      funext x
      change ((orderedSplits w).map (fun p =>
        orderedDirection (i :: p.1) χ x • J p.2 x +
          orderedDirection p.1 χ x • J (i :: p.2) x)).sum =
        ((((orderedSplits w).map (fun p => (i :: p.1, p.2))) ++
          ((orderedSplits w).map (fun p => (p.1, i :: p.2)))).map
            (fun p => orderedDirection p.1 χ x • J p.2 x)).sum
      simp only [List.sum_map_add, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    exact hNext ▸ weak_list_rows (orderedSplits w) F G i hPair
  · intro w x hGerm
    have hOneGerm : {y : E4 | χ y = 1} ∈ 𝓝 x := hGerm
    obtain ⟨U, hUχ, hU, hx⟩ := mem_nhds_iff.mp hOneGerm
    have hχOne (y : E4) (hy : y ∈ U) : χ y = 1 := hUχ hy
    have hAt (v : Word) : orderedDirection v χ x = if v = [] then 1 else 0 :=
      ordered_direction_on_constant hU hχOne v x hx
    have hReplace (p : Word × Word) :
        orderedDirection p.1 χ x • J p.2 x = if p.1 = [] then J p.2 x else 0 := by
      rw [hAt p.1]
      split <;> simp_all
    change ((orderedSplits w).map (fun p => orderedDirection p.1 χ x • J p.2 x)).sum = J w x
    simp_rw [hReplace]
    exact sum_on_empty_left (fun v => J v x) w

end KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff
