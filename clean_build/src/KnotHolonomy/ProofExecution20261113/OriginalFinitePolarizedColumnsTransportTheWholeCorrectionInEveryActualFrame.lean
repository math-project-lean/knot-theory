import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open scoped ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePolarizedColumnsTransportTheWholeCorrectionInEveryActualFrame

universe u

private theorem polarizedTargets
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (pairs : List (Y × Y))
    (hp : ∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) :
    ∃ (n : ℕ) (a b : Fin n → X),
      (∀ i, P (a i) = 0) ∧
      {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2} ⊆
        Set.range (fun i => B (a i) (b i)) := by
  let s : Finset Y := pairs.toFinset.image Prod.fst ∪ pairs.toFinset.image Prod.snd
  have hs : ∀ y : Y, y ∈ s ↔ ∃ p ∈ pairs, y = p.1 ∨ y = p.2 := by
    intro y
    simp only [s, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩)
      · exact ⟨p, hp', Or.inl rfl⟩
      · exact ⟨p, hp', Or.inr rfl⟩
    · rintro ⟨p, hp', h | h⟩
      · exact Or.inl ⟨p, hp', h.symm⟩
      · exact Or.inr ⟨p, hp', h.symm⟩
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  have splitTarget (i : Fin n) : ∃ a b : X, P a = 0 ∧ B a b = (e i).val := by
    obtain ⟨p, hmem, hy⟩ := (hs _).mp (e i).property
    obtain ⟨a, z, ha, rfl⟩ := hp p hmem
    rcases hy with h | h
    · refine ⟨a, -(J z), ha, ?_⟩
      rw [map_neg]
      exact h.symm
    · exact ⟨a, P z, ha, h.symm⟩
  let a := fun i => (splitTarget i).choose
  let b := fun i => (splitTarget i).choose_spec.choose
  have hab (i : Fin n) : P (a i) = 0 ∧ B (a i) (b i) = (e i).val :=
    (splitTarget i).choose_spec.choose_spec
  refine ⟨n, a, b, fun i => (hab i).1, ?_⟩
  intro y hy
  let w : ↥s := ⟨y, (hs y).mpr hy⟩
  refine ⟨e.symm w, (hab _).2.trans ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply w)

private theorem synthesisRange
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (w : Fin n → Y) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] Y,
      (∀ r, T r = ∑ i, r i • w i) ∧
      Submodule.span ℝ (Set.range w) ≤ LinearMap.range T := by
  let T : (Fin n → ℝ) →ₗ[ℝ] Y :=
    { toFun := fun r => ∑ i, r i • w i
      map_add' := by
        intro r s
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro t r
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  refine ⟨T, fun _ => rfl, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) • w j) = w i
  simp [ite_smul]

private theorem continuousCoordinates
    {E Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (w : Fin n → Y) (L : E →L[ℝ] Y)
    (hL : ∀ v, L v ∈ Submodule.span ℝ (Set.range w)) :
    ∃ c : Fin n → E →L[ℝ] ℝ, ∀ v, L v = ∑ i, c i v • w i := by
  obtain ⟨T, hT, hr⟩ := synthesisRange w
  let R : E →L[ℝ] LinearMap.range T :=
    L.codRestrict (LinearMap.range T) (fun v => hr (hL v))
  obtain ⟨S, hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have sectionEq : Function.LeftInverse T.rangeRestrict S := LinearMap.congr_fun hS
  let F : E →L[ℝ] (Fin n → ℝ) := (LinearMap.toContinuousLinearMap S).comp R
  let c : Fin n → E →L[ℝ] ℝ := fun i => (ContinuousLinearMap.proj i).comp F
  refine ⟨c, fun v => ?_⟩
  calc
    L v = T (F v) := (congrArg Subtype.val (sectionEq (R v))).symm
    _ = ∑ i, c i v • w i := hT (F v)

private theorem transportColumns
    {X Y E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : X →L[ℝ] X →L[ℝ] Y) (L : E →L[ℝ] Y)
    {n : ℕ} (a b : Fin n → X) (c : Fin n → E →L[ℝ] ℝ)
    (hc : ∀ v, L v = ∑ i, c i v • B (a i) (b i))
    (U : X →ₗ[ℝ] X) (V : Y →ₗ[ℝ] Y)
    (hV : ∀ x z, V (B x z) = B (U x) (U z)) (t : ℝ) (v : E) :
    V (t • L v) = ∑ i, (t * c i v) • B (U (a i)) (U (b i)) := by
  rw [hc v, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hV, smul_smul]

theorem finite_polarized_columns_transport_the_whole_correction_in_every_actual_frame :
∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    (∀ (U : X →ₗ[ℝ] X) (V : Y →ₗ[ℝ] Y),
      (∀ x z, V (B x z) = B (U x) (U z)) →
      ∀ (t : ℝ) v, V (t • L v) = ∑ i, (t * c i v) • B (U (a i)) (U (b i))) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (f : D → WithLp 2 (X × ℝ)) (h : D → ℝ) (A C : Fin n → D → X),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, ContDiff ℝ ∞ (C i)) →
      ContDiff ℝ ∞ (fun x => ∑ i, (h x * c i (f x)) • B (A i x) (C i x)) := by
  intro X Y _ _ _ _ B P J L pairs hp hL
  obtain ⟨n, a, b, ha, hs⟩ := polarizedTargets B P J pairs hp
  obtain ⟨c, hc⟩ := continuousCoordinates (fun i => B (a i) (b i)) L
    (fun v => (Submodule.span_mono hs) (hL v))
  refine ⟨n, a, b, c, ha, hc, transportColumns B L a b c hc, ?_⟩
  intro D _ _ f h A C hf hh hA hC
  refine ContDiff.sum (f := fun i x => (h x * c i (f x)) • B (A i x) (C i x)) ?_
  intro i _
  exact (hh.mul ((c i).contDiff.comp hf)).smul
    ((B.contDiff.comp (hA i)).clm_apply (hC i))

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    (∀ (U : X →ₗ[ℝ] X) (V : Y →ₗ[ℝ] Y),
      (∀ x z, V (B x z) = B (U x) (U z)) →
      ∀ (t : ℝ) v, V (t • L v) = ∑ i, (t * c i v) • B (U (a i)) (U (b i))) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (f : D → WithLp 2 (X × ℝ)) (h : D → ℝ) (A C : Fin n → D → X),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, ContDiff ℝ ∞ (C i)) →
      ContDiff ℝ ∞ (fun x => ∑ i, (h x * c i (f x)) • B (A i x) (C i x)) := finite_polarized_columns_transport_the_whole_correction_in_every_actual_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFinitePolarizedColumnsTransportTheWholeCorrectionInEveryActualFrame
