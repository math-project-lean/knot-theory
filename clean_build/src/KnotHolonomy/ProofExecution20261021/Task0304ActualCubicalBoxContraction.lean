import KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Matrix.Notation
import Lean.Elab.Tactic.Omega

/-! Actual Type0 integer cubical box contraction. ONE M720 boundary package is
retained. The finite signed paths work on both sides of each anchor; the
support assertion uses the SAME box for every upper endpoint. Source draft:
verification and original singular realization are separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace M723CubicalBoxAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private def d1 (D : Fin 3 → Module.End ℚ V) (e : Fin 3 → V) : V :=
  D 0 (e 0) + D 1 (e 1) + D 2 (e 2)

private def d2 (D : Fin 3 → Module.End ℚ V) (f : Fin 3 → V) : Fin 3 → V :=
  ![-D 2 (f 1) - D 1 (f 2), -D 2 (f 0) + D 0 (f 2), D 1 (f 0) + D 0 (f 1)]

private def d3 (D : Fin 3 → Module.End ℚ V) (c : V) : Fin 3 → V :=
  ![D 0 c, -D 1 c, D 2 c]

private def H0 (S P : Fin 3 → Module.End ℚ V) (c : V) : Fin 3 → V :=
  ![S 0 c, P 0 (S 1 c), P 0 (P 1 (S 2 c))]

private def H1 (S P : Fin 3 → Module.End ℚ V) (e : Fin 3 → V) : Fin 3 → V :=
  ![P 0 (S 1 (e 2)), S 0 (e 2), S 0 (e 1)]

private def H2 (S : Fin 3 → Module.End ℚ V) (f : Fin 3 → V) : V :=
  S 0 (f 0)

private theorem cubical_contraction_identities
    (D S P : Fin 3 → Module.End ℚ V)
    (hDS : ∀ i : Fin 3, D i * S i = 1 - P i)
    (hSD : ∀ i : Fin 3, S i * D i = 1)
    (hPD : ∀ i : Fin 3, P i * D i = 0)
    (hDSoff : ∀ i j : Fin 3, i ≠ j → D i * S j = S j * D i)
    (hDPoff : ∀ i j : Fin 3, i ≠ j → D i * P j = P j * D i) :
    (∀ c : V, d1 D (H0 S P c) = c - P 0 (P 1 (P 2 c))) ∧
    (∀ e : Fin 3 → V, d2 D (H1 S P e) + H0 S P (d1 D e) = e) ∧
    (∀ f : Fin 3 → V, d3 D (H2 S f) + H1 S P (d2 D f) = f) ∧
    (∀ c : V, H2 S (d3 D c) = c) := by
  have ds (i : Fin 3) (x : V) : D i (S i x) = x - P i x := by
    have h := congrArg (fun T : Module.End ℚ V => T x) (hDS i)
    simpa only [Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply] using h
  have sd (i : Fin 3) (x : V) : S i (D i x) = x := by
    have h := congrArg (fun T : Module.End ℚ V => T x) (hSD i)
    simpa only [Module.End.mul_apply, Module.End.one_apply] using h
  have pd (i : Fin 3) (x : V) : P i (D i x) = 0 := by
    have h := congrArg (fun T : Module.End ℚ V => T x) (hPD i)
    simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h
  have dsOff (i j : Fin 3) (hij : i ≠ j) (x : V) :
      D i (S j x) = S j (D i x) := by
    have h := congrArg (fun T : Module.End ℚ V => T x) (hDSoff i j hij)
    simpa only [Module.End.mul_apply] using h
  have dpOff (i j : Fin 3) (hij : i ≠ j) (x : V) :
      D i (P j x) = P j (D i x) := by
    have h := congrArg (fun T : Module.End ℚ V => T x) (hDPoff i j hij)
    simpa only [Module.End.mul_apply] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    change D 0 (S 0 c) + D 1 (P 0 (S 1 c)) +
      D 2 (P 0 (P 1 (S 2 c))) = c - P 0 (P 1 (P 2 c))
    rw [ds 0 c, dpOff 1 0 (by decide) (S 1 c),
      dpOff 2 0 (by decide) (P 1 (S 2 c)), dpOff 2 1 (by decide) (S 2 c),
      ds 1 c, ds 2 c]
    simp only [map_sub]
    abel
  · intro e
    funext k
    fin_cases k
    · change (-D 2 (S 0 (e 2)) - D 1 (S 0 (e 1))) +
        S 0 (D 0 (e 0) + D 1 (e 1) + D 2 (e 2)) = e 0
      rw [dsOff 2 0 (by decide) (e 2), dsOff 1 0 (by decide) (e 1)]
      simp only [map_add]
      rw [sd 0 (e 0)]
      abel
    · change (-D 2 (P 0 (S 1 (e 2))) + D 0 (S 0 (e 1))) +
        P 0 (S 1 (D 0 (e 0) + D 1 (e 1) + D 2 (e 2))) = e 1
      simp only [map_add]
      rw [dpOff 2 0 (by decide) (S 1 (e 2)), dsOff 2 1 (by decide) (e 2),
        ds 0 (e 1), ← dsOff 0 1 (by decide) (e 0), pd 0 (S 1 (e 0)),
        sd 1 (e 1)]
      abel
    · change (D 1 (P 0 (S 1 (e 2))) + D 0 (S 0 (e 2))) +
        P 0 (P 1 (S 2 (D 0 (e 0) + D 1 (e 1) + D 2 (e 2)))) = e 2
      have hz0 : P 0 (P 1 (S 2 (D 0 (e 0)))) = 0 := by
        rw [← dsOff 0 2 (by decide) (e 0),
          ← dpOff 0 1 (by decide) (S 2 (e 0)), pd 0 (P 1 (S 2 (e 0)))]
      have hz1 : P 0 (P 1 (S 2 (D 1 (e 1)))) = 0 := by
        rw [← dsOff 1 2 (by decide) (e 1), pd 1 (S 2 (e 1)), map_zero]
      simp only [map_add]
      rw [dpOff 1 0 (by decide) (S 1 (e 2)), ds 1 (e 2), ds 0 (e 2),
        hz0, hz1, sd 2 (e 2)]
      simp only [map_sub]
      abel
  · intro f
    funext k
    fin_cases k
    · change D 0 (S 0 (f 0)) + P 0 (S 1 (D 1 (f 0) + D 0 (f 1))) = f 0
      simp only [map_add]
      rw [ds 0 (f 0), sd 1 (f 0), ← dsOff 0 1 (by decide) (f 1),
        pd 0 (S 1 (f 1))]
      abel
    · change -D 1 (S 0 (f 0)) + S 0 (D 1 (f 0) + D 0 (f 1)) = f 1
      simp only [map_add]
      rw [dsOff 1 0 (by decide) (f 0), sd 0 (f 1)]
      abel
    · change D 2 (S 0 (f 0)) + S 0 (-D 2 (f 0) + D 0 (f 2)) = f 2
      simp only [map_add, map_neg]
      rw [dsOff 2 0 (by decide) (f 0), sd 0 (f 2)]
      abel
  · intro c
    change S 0 (D 0 c) = c
    exact sd 0 c


end M723CubicalBoxAlgebra

namespace M723SupportTransport

/-- A linear map whose allowed unit generators have allowed output support
preserves the support predicate for every finite linear combination. -/
private theorem finsupp_support_transport
    {R : Type*} [Semiring R] {I : Type*} {J : Type*}
    (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (P : I → Prop) (T : J → Prop)
    (hgen : ∀ i, P i →
      ∀ j ∈ (f (Finsupp.single i (1 : R))).support, T j)
    (c : I →₀ R) (hc : ∀ i ∈ c.support, P i) :
    ∀ j ∈ (f c).support, T j := by
  have hspan :
      Submodule.span R ((fun i : I => Finsupp.single i (1 : R)) '' {i | P i}) ≤
        (Finsupp.supported R R {j | T j}).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    change f (Finsupp.single i (1 : R)) ∈ Finsupp.supported R R {j | T j}
    apply (Finsupp.mem_supported R (f (Finsupp.single i (1 : R)))).2
    intro j hj
    exact hgen i hi j hj
  have hcSupported : c ∈ Finsupp.supported R R {i | P i} := by
    apply (Finsupp.mem_supported R c).2
    intro i hi
    exact hc i hi
  have hcSpan :
      c ∈ Submodule.span R ((fun i : I => Finsupp.single i (1 : R)) '' {i | P i}) := by
    rw [← Finsupp.supported_eq_span_single R {i | P i}]
    exact hcSupported
  have hfc : f c ∈ Finsupp.supported R R {j | T j} := hspan hcSpan
  intro j hj
  exact ((Finsupp.mem_supported R (f c)).1 hfc) hj


end M723SupportTransport

namespace M723CubicalBoxInternal

private def segment (a b : ℤ) : ℤ →₀ ℚ :=
  ∑ t ∈ Finset.Ico a b, Finsupp.single t (1 : ℚ)

/-- The signed finite integer interval, including negative orientation and
coincident endpoints. -/
private def path (a b : ℤ) : ℤ →₀ ℚ := segment a b - segment b a

private theorem segment_apply (a b t : ℤ) :
    segment a b t = if a ≤ t ∧ t < b then (1 : ℚ) else 0 := by
  classical
  simp [segment, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.mem_Ico]

/-- This infinite threshold is only an ordinary scalar function used to prove
coefficients.  It is never declared to be a Finsupp or an infinite chain. -/
private def threshold (b t : ℤ) : ℚ := if t < b then 1 else 0

private theorem path_apply_step (a b t : ℤ) :
    path a b t = threshold b t - threshold a t := by
  by_cases ha : t < a
  · by_cases hb : t < b
    · simp [path, segment_apply, threshold, ha, hb, not_le.mpr ha, not_le.mpr hb]
    · simp [path, segment_apply, threshold, ha, hb, not_le.mpr ha, le_of_not_gt hb]
  · by_cases hb : t < b
    · simp [path, segment_apply, threshold, ha, hb, le_of_not_gt ha, not_le.mpr hb]
    · simp [path, segment_apply, threshold, ha, hb, le_of_not_gt ha, le_of_not_gt hb]

private theorem step_pred_eq_succ (b t : ℤ) : threshold b (t - 1) = threshold (b + 1) t := by
  have h : (t - 1 < b) ↔ (t < b + 1) := by omega
  simp only [threshold, h]

private theorem step_succ_sub (b t : ℤ) :
    threshold (b + 1) t - threshold b t = Finsupp.single b (1 : ℚ) t := by
  rcases lt_trichotomy t b with h | h | h
  · have hnext : t < b + 1 := by omega
    simp [threshold, h, hnext, Finsupp.single_apply, (ne_of_lt h).symm]
  · subst t
    have hnext : b < b + 1 := by omega
    simp [threshold, hnext, Finsupp.single_apply]
  · have hnot : ¬t < b := by omega
    have hnext : ¬t < b + 1 := by omega
    simp [threshold, hnot, hnext, Finsupp.single_apply, ne_of_lt h]

/-- Push-forward by the actual positive unit shift, evaluated at t. -/
private theorem shift_apply (f : ℤ →₀ ℚ) (t : ℤ) :
    Finsupp.mapDomain (fun u : ℤ => u + 1) f t = f (t - 1) := by
  have hinj : Function.Injective (fun u : ℤ => u + 1) := by
    intro u v huv
    exact add_right_cancel huv
  simpa only [sub_add_cancel] using
    Finsupp.mapDomain_apply_of_injective hinj f (t - 1)

private theorem path_boundary (a b : ℤ) :
    Finsupp.mapDomain (fun t : ℤ => t + 1) (path a b) - path a b =
      Finsupp.single b (1 : ℚ) - Finsupp.single a (1 : ℚ) := by
  ext t
  change Finsupp.mapDomain (fun u : ℤ => u + 1) (path a b) t - path a b t =
    Finsupp.single b (1 : ℚ) t - Finsupp.single a (1 : ℚ) t
  rw [shift_apply, path_apply_step, path_apply_step, step_pred_eq_succ,
    step_pred_eq_succ]
  calc
    (threshold (b + 1) t - threshold (a + 1) t) - (threshold b t - threshold a t) =
        (threshold (b + 1) t - threshold b t) - (threshold (a + 1) t - threshold a t) := by abel
    _ = Finsupp.single b (1 : ℚ) t - Finsupp.single a (1 : ℚ) t := by
      rw [step_succ_sub, step_succ_sub]

private theorem path_succ (a b : ℤ) :
    path a (b + 1) - path a b = Finsupp.single b (1 : ℚ) := by
  ext t
  change path a (b + 1) t - path a b t = Finsupp.single b (1 : ℚ) t
  rw [path_apply_step, path_apply_step]
  calc
    (threshold (b + 1) t - threshold a t) - (threshold b t - threshold a t) =
        threshold (b + 1) t - threshold b t := by abel
    _ = Finsupp.single b (1 : ℚ) t := step_succ_sub b t

private theorem path_support (a b t : ℤ) (ht : t ∈ (path a b).support) :
    min a b ≤ t ∧ t < max a b := by
  have hne : path a b t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hinter : (a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a) := by
    by_contra h
    have hforward : ¬(a ≤ t ∧ t < b) := fun hf => h (Or.inl hf)
    have hreverse : ¬(b ≤ t ∧ t < a) := fun hr => h (Or.inr hr)
    apply hne
    simp [path, segment_apply, hforward, hreverse]
  rcases hinter with hforward | hreverse
  · exact ⟨(min_le_left a b).trans hforward.1,
      hforward.2.trans_le (le_max_right a b)⟩
  · exact ⟨(min_le_right a b).trans hreverse.1,
      hreverse.2.trans_le (le_max_left a b)⟩

private theorem path_support_of_le (a b t : ℤ) (hab : a ≤ b)
    (ht : t ∈ (path a b).support) : a ≤ t ∧ t < b := by
  simpa only [min_eq_left hab, max_eq_right hab] using path_support a b t ht

private theorem path_refl (a : ℤ) : path a a = 0 := by simp [path]

private theorem path_reverse (a b : ℤ) : path b a = -path a b := by
  unfold path
  abel


-- M723 AUTHOR construction fragment; inline after the signed path helpers.
-- Source-only and unelaborated. No native/probe execution.
private abbrev L := Fin 3 → ℤ
private abbrev V := L →₀ ℚ
private abbrev F := (Fin 3 × L) →₀ ℚ
private def step (i : Fin 3) : L := Pi.single i 1
private def put (i : Fin 3) (k : L) (t : ℤ) : L := Function.update k i t
private def shift (i : Fin 3) : Module.End ℚ V :=
  Finsupp.lmapDomain ℚ ℚ (fun k : L => k + step i)
private def D (i : Fin 3) : Module.End ℚ V := shift i - LinearMap.id
private def collapse (a : L) (i : Fin 3) : Module.End ℚ V :=
  Finsupp.lmapDomain ℚ ℚ (fun k : L => put i k (a i))
private def lineMap (i : Fin 3) (k : L) : (ℤ →₀ ℚ) →ₗ[ℚ] V :=
  Finsupp.lmapDomain ℚ ℚ (put i k)
private def sweep (a : L) (i : Fin 3) : Module.End ℚ V :=
  Finsupp.linearCombination ℚ (fun k : L => lineMap i k (path (a i) (k i)))

private theorem linear_ext_unit {I M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : (I →₀ ℚ) →ₗ[ℚ] M}
    (h : ∀ i : I, f (Finsupp.single i (1 : ℚ)) = g (Finsupp.single i (1 : ℚ))) : f = g := by
  apply Finsupp.lhom_ext
  intro i q
  have he : Finsupp.single i q = q • Finsupp.single i (1 : ℚ) := by simp
  rw [he, map_smul, map_smul, h i]

private theorem put_self (i : Fin 3) (k : L) : put i k (k i) = k := by
  funext j
  by_cases h : j = i <;> simp [put, Function.update_apply, h]

private theorem put_succ (i : Fin 3) (k : L) (t : ℤ) :
    put i k (t + 1) = put i k t + step i := by
  funext j
  by_cases h : j = i <;> simp [put, step, Function.update_apply, Pi.single_apply, h]

private theorem put_shift_same (i : Fin 3) (k : L) (t : ℤ) :
    put i (k + step i) t = put i k t := by
  funext j
  by_cases h : j = i <;> simp [put, step, Function.update_apply, Pi.single_apply, h]

private theorem put_shift_ne (i j : Fin 3) (hij : i ≠ j) (k : L) (t : ℤ) :
    put j (k + step i) t = put j k t + step i := by
  funext l
  by_cases hl : l = j
  · subst l
    simp [put, step, Function.update_apply, Pi.single_apply, hij, Ne.symm hij]
  · simp [put, step, Function.update_apply, Pi.single_apply, hl]

private theorem lineMap_shift (i : Fin 3) (k : L) :
    (shift i).comp (lineMap i k) =
      (lineMap i k).comp (Finsupp.lmapDomain ℚ ℚ (fun t : ℤ => t + 1)) := by
  apply Finsupp.lhom_ext
  intro t q
  simp only [LinearMap.comp_apply, shift, lineMap, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rw [put_succ]

private theorem lineMap_shift_same (i : Fin 3) (k : L) :
    lineMap i (k + step i) = lineMap i k := by
  apply Finsupp.lhom_ext
  intro t q
  simp only [lineMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    put_shift_same]

private theorem lineMap_shift_ne (i j : Fin 3) (hij : i ≠ j) (k : L) :
    lineMap j (k + step i) = (shift i).comp (lineMap j k) := by
  apply Finsupp.lhom_ext
  intro t q
  simp only [LinearMap.comp_apply, shift, lineMap, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rw [put_shift_ne i j hij]

private theorem sweep_single (a : L) (i : Fin 3) (k : L) (q : ℚ) :
    sweep a i (Finsupp.single k q) = q • lineMap i k (path (a i) (k i)) := by
  simp only [sweep, Finsupp.linearCombination_single]

private theorem line_boundary (a : L) (i : Fin 3) (k : L) :
    D i (lineMap i k (path (a i) (k i))) =
      Finsupp.single k (1 : ℚ) - Finsupp.single (put i k (a i)) (1 : ℚ) := by
  have hm := LinearMap.congr_fun (lineMap_shift i k) (path (a i) (k i))
  simp only [LinearMap.comp_apply] at hm
  change shift i (lineMap i k (path (a i) (k i))) - lineMap i k (path (a i) (k i)) = _
  rw [hm, ← map_sub]
  change lineMap i k (Finsupp.mapDomain (fun t : ℤ => t + 1) (path (a i) (k i)) - path (a i) (k i)) = _
  rw [path_boundary, map_sub]
  simp only [lineMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, put_self]

private theorem D_sweep (a : L) (i : Fin 3) :
    (D i).comp (sweep a i) = LinearMap.id - collapse a i := by
  apply linear_ext_unit
  intro k
  simp only [LinearMap.comp_apply, sweep_single, one_smul]
  rw [line_boundary]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, collapse,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem sweep_D (a : L) (i : Fin 3) :
    (sweep a i).comp (D i) = LinearMap.id := by
  apply linear_ext_unit
  intro k
  simp only [LinearMap.comp_apply, D, LinearMap.sub_apply, shift,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.id_apply,
    map_sub, sweep_single, one_smul]
  have hk : (k + step i) i = k i + 1 := by simp [step]
  rw [hk, lineMap_shift_same, ← map_sub, path_succ]
  simp only [lineMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, put_self]

private theorem collapse_D (a : L) (i : Fin 3) :
    (collapse a i).comp (D i) = 0 := by
  apply linear_ext_unit
  intro k
  simp only [LinearMap.comp_apply, D, LinearMap.sub_apply, LinearMap.id_apply,
    shift, collapse, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_sub, put_shift_same, sub_self, LinearMap.zero_apply]

private theorem D_sweep_ne (a : L) (i j : Fin 3) (hij : i ≠ j) :
    (D i).comp (sweep a j) = (sweep a j).comp (D i) := by
  apply linear_ext_unit
  intro k
  have hk : (k + step i) j = k j := by simp [step, Ne.symm hij]
  simp only [LinearMap.comp_apply, D, LinearMap.sub_apply, LinearMap.id_apply,
    shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_sub, sweep_single, one_smul]
  rw [hk, lineMap_shift_ne i j hij]
  rfl

private theorem D_collapse_ne (a : L) (i j : Fin 3) (hij : i ≠ j) :
    (D i).comp (collapse a j) = (collapse a j).comp (D i) := by
  apply linear_ext_unit
  intro k
  simp only [LinearMap.comp_apply, D, LinearMap.sub_apply, LinearMap.id_apply,
    shift, collapse, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub,
    put_shift_ne i j hij]

private def projection (i : Fin 3) : F →ₗ[ℚ] V :=
  Finsupp.lcomapDomain (R := ℚ) (M := ℚ) (fun k : L => (i, k))
    (by intro k l h; exact congrArg Prod.snd h)
private def insertion (i : Fin 3) : V →ₗ[ℚ] F :=
  Finsupp.lmapDomain ℚ ℚ (fun k : L => (i, k))

private theorem insertion_coefficient (i j : Fin 3) (c : V) (k : L) :
    insertion i c (j, k) = if i = j then c k else 0 := by
  classical
  change Finsupp.mapDomain (fun l : L => (i, l)) c (j, k) = _
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact Finsupp.mapDomain_apply_of_injective
      (fun _ _ h => congrArg Prod.snd h) c k
  · rw [if_neg hij]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    exact hij (congrArg Prod.fst hl)

private theorem projection_insertion (i j : Fin 3) (c : V) :
    projection i (insertion j c) = if i = j then c else 0 := by
  ext k
  change insertion j c (i, k) = (if i = j then c else 0) k
  rw [insertion_coefficient]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

private theorem shift_coefficient (i : Fin 3) (c : V) (k : L) :
    shift i c k = c (k - step i) := by
  change Finsupp.mapDomain (fun l : L => l + step i) c k = _
  simpa only [sub_add_cancel] using
    (Finsupp.mapDomain_apply_of_injective
      (f := fun l : L => l + step i) (fun _ _ h => add_right_cancel h) c (k - step i))

private def H0 (a : L) : V →ₗ[ℚ] F :=
  (insertion 0).comp (sweep a 0) +
  (insertion 1).comp ((collapse a 0).comp (sweep a 1)) +
  (insertion 2).comp ((collapse a 0).comp ((collapse a 1).comp (sweep a 2)))
private def H1 (a : L) : F →ₗ[ℚ] F :=
  (insertion 0).comp ((collapse a 0).comp ((sweep a 1).comp (projection 2))) +
  (insertion 1).comp ((sweep a 0).comp (projection 2)) +
  (insertion 2).comp ((sweep a 0).comp (projection 1))
private def H2 (a : L) : F →ₗ[ℚ] V :=
  (sweep a 0).comp (projection 0)

-- Actual SAME-parent boundary identification and the closed contraction laws.
private def components : F →ₗ[ℚ] (Fin 3 → V) where
  toFun c i := projection i c
  map_add' c d := by funext i; exact (projection i).map_add c d
  map_smul' q c := by funext i; exact (projection i).map_smul q c

private theorem components_injective : Function.Injective components := by
  intro c d h
  ext k
  exact congrArg (fun f : Fin 3 → V => f k.1 k.2) h

private theorem components_H0 (a : L) (c : V) :
    components (H0 a c) = M723CubicalBoxAlgebra.H0 (sweep a) (collapse a) c := by
  funext i
  fin_cases i <;>
    simp [components, H0, M723CubicalBoxAlgebra.H0, projection_insertion]

private theorem components_H1 (a : L) (e : F) :
    components (H1 a e) = M723CubicalBoxAlgebra.H1 (sweep a) (collapse a) (components e) := by
  funext i
  fin_cases i <;>
    simp [components, H1, M723CubicalBoxAlgebra.H1, projection_insertion]

private theorem H2_components (a : L) (f : F) :
    H2 a f = M723CubicalBoxAlgebra.H2 (sweep a) (components f) := rfl

private theorem same_boundary1
    (d1 : F →ₗ[ℚ] V)
    (h1 : ∀ (e : F) (k : L),
      d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k)))
    (e : F) : d1 e = M723CubicalBoxAlgebra.d1 D (components e) := by
  ext k
  rw [h1]
  simp [M723CubicalBoxAlgebra.d1, components, projection, D,
    shift_coefficient, step, Fin.sum_univ_succ] <;> abel

private theorem same_boundary2
    (d2 : F →ₗ[ℚ] F)
    (h20 : ∀ (f : F) (k : L), d2 f (0, k) =
      -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k)))
    (h21 : ∀ (f : F) (k : L), d2 f (1, k) =
      -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k)))
    (h22 : ∀ (f : F) (k : L), d2 f (2, k) =
      (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k)))
    (f : F) : components (d2 f) = M723CubicalBoxAlgebra.d2 D (components f) := by
  funext i
  fin_cases i <;> ext k
  · simpa [M723CubicalBoxAlgebra.d2, components, projection, D,
      shift_coefficient, step] using h20 f k
  · simpa [M723CubicalBoxAlgebra.d2, components, projection, D,
      shift_coefficient, step] using h21 f k
  · simpa [M723CubicalBoxAlgebra.d2, components, projection, D,
      shift_coefficient, step] using h22 f k

private theorem same_boundary3
    (d3 : V →ₗ[ℚ] F)
    (h3 : ∀ (c : V) (i : Fin 3) (k : L),
      d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k))
    (c : V) : components (d3 c) = M723CubicalBoxAlgebra.d3 D c := by
  funext i
  fin_cases i <;> ext k
  · simpa [M723CubicalBoxAlgebra.d3, components, projection, D,
      shift_coefficient, step] using h3 c 0 k
  · simpa [M723CubicalBoxAlgebra.d3, components, projection, D,
      shift_coefficient, step] using h3 c 1 k
  · simpa [M723CubicalBoxAlgebra.d3, components, projection, D,
      shift_coefficient, step] using h3 c 2 k

private def augmentation (a : L) : Module.End ℚ V :=
  Finsupp.linearCombination ℚ (fun _ : L => Finsupp.single a (1 : ℚ))

private theorem collapse_all (a : L) :
    (collapse a 0).comp ((collapse a 1).comp (collapse a 2)) = augmentation a := by
  apply linear_ext_unit
  intro k
  have hp : put 0 (put 1 (put 2 k (a 2)) (a 1)) (a 0) = a := by
    funext j
    fin_cases j <;> simp [put]
  simp only [LinearMap.comp_apply, collapse, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, augmentation, Finsupp.linearCombination_single,
    one_smul, hp]

private theorem augmentation_apply (a : L) (c : V) :
    augmentation a c = (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ) := by
  classical
  ext k
  by_cases h : a = k <;>
    simp [augmentation, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, h]

private theorem contraction_laws
    (d3 : V →ₗ[ℚ] F)
    (h3 : ∀ (c : V) (i : Fin 3) (k : L),
      d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k))
    (d2 : F →ₗ[ℚ] F)
    (h20 : ∀ (f : F) (k : L), d2 f (0, k) =
      -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k)))
    (h21 : ∀ (f : F) (k : L), d2 f (1, k) =
      -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k)))
    (h22 : ∀ (f : F) (k : L), d2 f (2, k) =
      (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k)))
    (d1 : F →ₗ[ℚ] V)
    (h1 : ∀ (e : F) (k : L),
      d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k)))
    (a : L) :
    (∀ c : V, d1 (H0 a c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)) ∧
    d2.comp (H1 a) + (H0 a).comp d1 = LinearMap.id ∧
    d3.comp (H2 a) + (H1 a).comp d2 = LinearMap.id ∧
    (H2 a).comp d3 = LinearMap.id := by
  obtain ⟨h0, h01, h12, h23⟩ := M723CubicalBoxAlgebra.cubical_contraction_identities
    D (sweep a) (collapse a) (D_sweep a) (sweep_D a) (collapse_D a)
    (D_sweep_ne a) (D_collapse_ne a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [same_boundary1 d1 h1, components_H0]
    have hp := LinearMap.congr_fun (collapse_all a) c
    simpa only [LinearMap.comp_apply, augmentation_apply] using (h0 c).trans
      (congrArg (fun v : V => c - v) hp)
  · apply LinearMap.ext
    intro e
    apply components_injective
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add]
    rw [same_boundary2 d2 h20 h21 h22, components_H1, components_H0, same_boundary1 d1 h1]
    exact h01 (components e)
  · apply LinearMap.ext
    intro f
    apply components_injective
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add]
    rw [same_boundary3 d3 h3, H2_components, components_H1, same_boundary2 d2 h20 h21 h22]
    exact h12 (components f)
  · apply LinearMap.ext
    intro c
    rw [LinearMap.comp_apply, H2_components, same_boundary3 d3 h3]
    exact h23 c

-- Literal same-box support; no support/acyclicity provider is assumed.
private def HasSupport {I : Type*} (P : I → Prop) (c : I →₀ ℚ) : Prop :=
  ∀ i ∈ c.support, P i
private def box (a b ext k : L) : Prop :=
  ∀ j : Fin 3, a j ≤ k j ∧ k j + ext j ≤ b j
private def edgeExtent (i : Fin 3) : L := fun j => if j = i then 1 else 0
private def faceExtent (i : Fin 3) : L := fun j => if j ≠ i then 1 else 0
private def edgeBox (a b : L) (e : Fin 3 × L) : Prop := box a b (edgeExtent e.1) e.2
private def faceBox (a b : L) (f : Fin 3 × L) : Prop := box a b (faceExtent f.1) f.2

private theorem support_add {I : Type*} (P : I → Prop) {c d : I →₀ ℚ}
    (hc : HasSupport P c) (hd : HasSupport P d) : HasSupport P (c + d) := by
  intro i hi
  by_cases hci : c i = 0
  · have hdi : d i ≠ 0 := by
      intro hz
      exact (Finsupp.mem_support_iff.mp hi) (by simp [hci, hz])
    exact hd i (Finsupp.mem_support_iff.mpr hdi)
  · exact hc i (Finsupp.mem_support_iff.mpr hci)

private theorem sweep_supported (a b ext : L) (i : Fin 3) (hi : ext i = 0)
    (c : V) (hc : HasSupport (box a b ext) c) :
    HasSupport (box a b (Function.update ext i 1)) (sweep a i c) := by
  apply M723SupportTransport.finsupp_support_transport
    (sweep a i) (box a b ext) (box a b (Function.update ext i 1)) ?_ c hc
  intro k hk l hl
  rw [sweep_single, one_smul] at hl
  change l ∈ (Finsupp.mapDomain (put i k) (path (a i) (k i))).support at hl
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl)
  have hti := path_support_of_le (a i) (k i) t (hk i).1 ht
  intro j
  by_cases hji : j = i
  · subst j
    have htupper : t + 1 ≤ k i := by omega
    simpa [put, Function.update_apply, hi] using
      (show a i ≤ t ∧ t + 1 ≤ b i from
        ⟨hti.1, htupper.trans (by simpa [hi] using (hk i).2)⟩)
  · simpa [put, Function.update_apply, hji] using hk j

private theorem collapse_supported (a b ext : L) (i : Fin 3)
    (hab : ∀ j : Fin 3, a j ≤ b j) (hi : ext i = 0)
    (c : V) (hc : HasSupport (box a b ext) c) :
    HasSupport (box a b ext) (collapse a i c) := by
  apply M723SupportTransport.finsupp_support_transport
    (collapse a i) (box a b ext) (box a b ext) ?_ c hc
  intro k hk l hl
  have hlk : l = put i k (a i) := by
    by_contra h
    have hne := Finsupp.mem_support_iff.mp hl
    apply hne
    simp [collapse, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.single_apply, h, Ne.symm h]
  subst l
  intro j
  by_cases hji : j = i
  · subst j
    simpa [put, hi] using (show a i ≤ a i ∧ a i ≤ b i from ⟨le_rfl, hab i⟩)
  · simpa [put, Function.update_apply, hji] using hk j

private theorem projection_supported (P : Fin 3 × L → Prop) (i : Fin 3)
    (c : F) (hc : HasSupport P c) : HasSupport (fun k => P (i, k)) (projection i c) := by
  intro k hk
  have hne : projection i c k ≠ 0 := Finsupp.mem_support_iff.mp hk
  change c (i, k) ≠ 0 at hne
  exact hc (i, k) (Finsupp.mem_support_iff.mpr hne)

private theorem insertion_supported (P : Fin 3 × L → Prop) (i : Fin 3)
    (c : V) (hc : HasSupport (fun k => P (i, k)) c) : HasSupport P (insertion i c) := by
  intro e he
  change e ∈ (Finsupp.mapDomain (fun k : L => (i, k)) c).support at he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  exact hc k hk

private theorem update_zero_extent (i : Fin 3) :
    Function.update (fun _ : Fin 3 => (0 : ℤ)) i 1 = edgeExtent i := by
  funext j
  by_cases h : j = i <;> simp [edgeExtent, Function.update_apply, h]

private theorem H0_supported (a b : L) (hab : ∀ j : Fin 3, a j ≤ b j)
    (c : V) (hc : HasSupport (box a b (fun _ => 0)) c) :
    HasSupport (edgeBox a b) (H0 a c) := by
  have hs (i : Fin 3) : HasSupport (box a b (edgeExtent i)) (sweep a i c) := by
    have h := sweep_supported a b (fun _ => 0) i rfl c hc
    rw [update_zero_extent] at h
    exact h
  have hc1 := collapse_supported a b (edgeExtent 1) 0 hab (by decide) (sweep a 1 c) (hs 1)
  have hc21 := collapse_supported a b (edgeExtent 2) 1 hab (by decide) (sweep a 2 c) (hs 2)
  have hc20 := collapse_supported a b (edgeExtent 2) 0 hab (by decide)
    (collapse a 1 (sweep a 2 c)) hc21
  change HasSupport (edgeBox a b)
    (insertion 0 (sweep a 0 c) + insertion 1 (collapse a 0 (sweep a 1 c)) +
      insertion 2 (collapse a 0 (collapse a 1 (sweep a 2 c))))
  exact support_add _ (support_add _ (insertion_supported _ 0 _ (hs 0))
    (insertion_supported _ 1 _ hc1)) (insertion_supported _ 2 _ hc20)

private theorem H1_supported (a b : L) (hab : ∀ j : Fin 3, a j ≤ b j)
    (e : F) (he : HasSupport (edgeBox a b) e) : HasSupport (faceBox a b) (H1 a e) := by
  have he1 := projection_supported (edgeBox a b) 1 e he
  have he2 := projection_supported (edgeBox a b) 2 e he
  have hs02 := sweep_supported a b (edgeExtent 2) 0 (by decide) (projection 2 e) he2
  have hs12 := sweep_supported a b (edgeExtent 2) 1 (by decide) (projection 2 e) he2
  have hs01 := sweep_supported a b (edgeExtent 1) 0 (by decide) (projection 1 e) he1
  have hu02 : Function.update (edgeExtent 2) 0 1 = faceExtent 1 := by decide
  have hu12 : Function.update (edgeExtent 2) 1 1 = faceExtent 0 := by decide
  have hu01 : Function.update (edgeExtent 1) 0 1 = faceExtent 2 := by decide
  rw [hu02] at hs02
  rw [hu12] at hs12
  rw [hu01] at hs01
  have hp0 := collapse_supported a b (faceExtent 0) 0 hab (by decide)
    (sweep a 1 (projection 2 e)) hs12
  change HasSupport (faceBox a b)
    (insertion 0 (collapse a 0 (sweep a 1 (projection 2 e))) +
      insertion 1 (sweep a 0 (projection 2 e)) + insertion 2 (sweep a 0 (projection 1 e)))
  exact support_add _ (support_add _ (insertion_supported _ 0 _ hp0)
    (insertion_supported _ 1 _ hs02)) (insertion_supported _ 2 _ hs01)

private theorem H2_supported (a b : L) (_hab : ∀ j : Fin 3, a j ≤ b j)
    (f : F) (hf : HasSupport (faceBox a b) f) :
    HasSupport (box a b (fun _ => 1)) (H2 a f) := by
  have hp := projection_supported (faceBox a b) 0 f hf
  have hs := sweep_supported a b (faceExtent 0) 0 (by decide) (projection 0 f) hp
  have hu : Function.update (faceExtent 0) 0 1 = (fun _ : Fin 3 => (1 : ℤ)) := by decide
  rw [hu] at hs
  exact hs

end M723CubicalBoxInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoxContraction
open M723CubicalBoxInternal

/-- SAME actual finite cubical boundary complex with a signed coordinate
contraction preserving every anchor-based box, including degenerate boxes. -/
theorem actual_cubical_box_contraction :
let L := Fin 3 → ℤ
∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
  (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val *
      (c (k - Pi.single i 1) - c k)) ∧
  Function.Injective d3 ∧
  ∃ d2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))) ∧
    ∃ d1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ),
      (∀ (e : (Fin 3 × L) →₀ ℚ) (k : L),
        d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))) ∧
      d2.comp d3 = 0 ∧ d1.comp d2 = 0 ∧
      ∀ a : L,
      ∃ (H0 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ)),
        (∀ c : L →₀ ℚ,
          d1 (H0 c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)) ∧
        d2.comp H1 + H0.comp d1 = LinearMap.id ∧
        d3.comp H2 + H1.comp d2 = LinearMap.id ∧
        H2.comp d3 = LinearMap.id ∧
        ∀ b : L, (∀ j : Fin 3, a j ≤ b j) →
          (∀ c : L →₀ ℚ,
            (∀ k ∈ c.support, ∀ j : Fin 3, a j ≤ k j ∧ k j ≤ b j) →
            ∀ e ∈ (H0 c).support, ∀ j : Fin 3,
              a j ≤ e.2 j ∧ e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ e : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ e.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j = k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ f ∈ (H1 e).support, ∀ j : Fin 3,
              a j ≤ f.2 j ∧ f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ f : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ f.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j ≠ k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ k ∈ (H2 f).support, ∀ j : Fin 3,
              a j ≤ k j ∧ k j + 1 ≤ b j)
 := by
  dsimp only
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex.actual_cubical_boundary_complex
  dsimp only at hPackage
  obtain ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h21zero, h10zero⟩ := hPackage
  refine ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h21zero, h10zero, ?_⟩
  intro a
  obtain ⟨hh0, hh1, hh2, hh3⟩ := contraction_laws d3 h3 d2 h20 h21 h22 d1 h1 a
  refine ⟨H0 a, H1 a, H2 a, hh0, hh1, hh2, hh3, ?_⟩
  intro b hab
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hs := H0_supported a b hab c (by
      simpa only [HasSupport, box, add_zero] using hc)
    simpa only [HasSupport, edgeBox, box, edgeExtent] using hs
  · intro e he
    have hs := H1_supported a b hab e he
    simpa only [HasSupport, faceBox, box, faceExtent] using hs
  · intro f hf
    have hs := H2_supported a b hab f hf
    exact hs

end KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoxContraction
