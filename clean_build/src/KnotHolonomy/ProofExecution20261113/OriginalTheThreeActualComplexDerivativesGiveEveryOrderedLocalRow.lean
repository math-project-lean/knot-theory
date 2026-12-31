import KnotHolonomy.ProofExecution20261113.OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open private pair_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow

private abbrev Word := List (Fin 4)

-- The global complex test is in the first slot. The real ordered test
-- will occupy the second slot after taking the real part.
private theorem local_real_pair
    {O : Set E4} {v φ : E4 → C4}
    (hv : MemLp v 2 volume) (hφ : MemLp φ 2 volume)
    (hs : tsupport φ ⊆ O)
    {a : Lp C4 2 (volume.restrict O)}
    (ha : ⇑a =ᵐ[volume.restrict O] v) :
    letI : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
    (∫ x in O, inner ℝ (a x) (φ x)) =
      (∫ x, inner ℂ (φ x) (v x)).re := by
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  have hp := pair_integrable hφ hv
  calc
    _ = ∫ x in O, inner ℝ (φ x) (v x) := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx, real_inner_comm]
    _ = ∫ x, inner ℝ (φ x) (v x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : φ x = 0 := by
        by_contra hn
        exact hx (hs (subset_tsupport φ hn))
      rw [hz, inner_zero_left]
    _ = _ := Complex.reCLM.integral_comp_comm hp

private abbrev partialTest (φ : E4 → C4) (i : Fin 4) (x : E4) :=
  fderiv ℝ φ x (S4StereographicMetric.basis i)

private theorem test_derivative
    {O : Set E4} {φ : E4 → C4} (i : Fin 4)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) :
    MemLp (partialTest φ i) 2 volume ∧
      tsupport (partialTest φ i) ⊆ O := by
  have hd : ContDiff ℝ ∞ (partialTest φ i) :=
    (ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis i)).contDiff.comp
      (hφ.fderiv_right (by simp))
  have hk : HasCompactSupport (partialTest φ i) :=
    hc.fderiv_apply (𝕜 := ℝ) (S4StereographicMetric.basis i)
  refine ⟨hd.continuous.memLp_of_hasCompactSupport hk, ?_⟩
  exact (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans hs

-- Localize an actual pair of successive rows. Neither row needs to
-- vanish off O. Both support conditions belong to the test.
private theorem localized_edge
    {O : Set E4} {v u : E4 → C4} {i : Fin 4}
    (hv : MemLp v 2 volume) (hu : MemLp u 2 volume)
    (hweak : firstWeakJet v u i)
    {a b : Lp C4 2 (volume.restrict O)}
    (ha : ⇑a =ᵐ[volume.restrict O] v)
    (hb : ⇑b =ᵐ[volume.restrict O] u)
    (φ : E4 → C4) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    letI : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
    (∫ x in O, inner ℝ (b x) (φ x)) =
      -(∫ x in O, inner ℝ (a x) (partialTest φ i x)) := by
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  have ht : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨hd, hs'⟩ := test_derivative i hφ hc hs
  calc
    _ = (∫ x, inner ℂ (φ x) (u x)).re :=
      local_real_pair hu ht hs hb
    _ = (-(∫ x, inner ℂ (partialTest φ i x) (v x))).re :=
      congrArg Complex.re (hweak φ hφ hc)
    _ = -(∫ x, inner ℂ (partialTest φ i x) (v x)).re := rfl
    _ = _ := congrArg Neg.neg (local_real_pair hv hd hs' ha).symm

-- Rows indexed past the third derivative are never tested.
-- Assigning them zero makes the L² family total on lists.
private def row
    (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) :
    Word → E4 → C4
  | [] => v
  | [j] => U j
  | [k, j] => D j k
  | [i, k, j] => Q j k i
  | _ :: _ :: _ :: _ :: _ => 0

private theorem row_bound
    (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (B : ℝ) (hB : 0 ≤ B)
    (hv : MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B)
    (hU : ∀ j, MemLp (U j) 2 volume ∧ (eLpNorm (U j) 2 volume).toReal ≤ B)
    (hD : ∀ j k, MemLp (D j k) 2 volume ∧ (eLpNorm (D j k) 2 volume).toReal ≤ B)
    (hQ : ∀ j k i, MemLp (Q j k i) 2 volume ∧
      (eLpNorm (Q j k i) 2 volume).toReal ≤ B)
    (w : Word) :
    MemLp (row v U D Q w) 2 volume ∧
      (eLpNorm (row v U D Q w) 2 volume).toReal ≤ B := by
  cases w with
  | nil => exact hv
  | cons i tail =>
    cases tail with
    | nil => exact hU i
    | cons k tail =>
      cases tail with
      | nil => exact hD k i
      | cons j tail =>
        cases tail with
        | nil => exact hQ j k i
        | cons l t =>
          change MemLp (0 : E4 → C4) 2 volume ∧
            (eLpNorm (0 : E4 → C4) 2 volume).toReal ≤ B
          exact ⟨MemLp.zero, by simpa only [eLpNorm_zero, ENNReal.toReal_zero] using hB⟩

private theorem row_edge
    (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (hU : ∀ j, firstWeakJet v (U j) j)
    (hD : ∀ j k, firstWeakJet (U j) (D j k) k)
    (hQ : ∀ j k i, firstWeakJet (D j k) (Q j k i) i)
    (w : Word) (i : Fin 4) (hw : w.length < 3) :
    firstWeakJet (row v U D Q w) (row v U D Q (i :: w)) i := by
  cases w with
  | nil => exact hU i
  | cons k tail =>
    cases tail with
    | nil => exact hD k i
    | cons j tail =>
      cases tail with
      | nil => exact hQ j k i
      | cons l t =>
        simp only [List.length_cons] at hw
        omega

private theorem restrict_rows
    (O : Set E4) (f : Word → E4 → C4) (B : ℝ)
    (hf : ∀ w, MemLp (f w) 2 volume ∧ (eLpNorm (f w) 2 volume).toReal ≤ B) :
    ∃ a : Word → Lp C4 2 (volume.restrict O),
      (∀ w, ⇑(a w) =ᵐ[volume.restrict O] f w) ∧
      (∀ w, ‖a w‖ ≤ B) := by
  have hm (w : Word) : MemLp (f w) 2 (volume.restrict O) :=
    (hf w).1.restrict O
  let a := fun w => (hm w).toLp (f w)
  refine ⟨a, fun w => (hm w).coeFn_toLp, ?_⟩
  intro w
  calc
    ‖a w‖ = (eLpNorm (f w) 2 (volume.restrict O)).toReal :=
      Lp.norm_toLp (f w) (hm w)
    _ ≤ (eLpNorm (f w) 2 volume).toReal :=
      ENNReal.toReal_mono (hf w).1.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure (f w) Measure.restrict_le_self)
    _ ≤ B := (hf w).2

private theorem all_local_edges
    (O : Set E4) (f : Word → E4 → C4)
    (hf : ∀ w, MemLp (f w) 2 volume)
    (he : ∀ w : Word, ∀ i : Fin 4, w.length < 3 →
      firstWeakJet (f w) (f (i :: w)) i)
    (a : Word → Lp C4 2 (volume.restrict O))
    (ha : ∀ w, ⇑(a w) =ᵐ[volume.restrict O] f w) :
    letI : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
    OrderedWeakJets O 3 a := by
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  change OrderedWeakJets O 3 a
  intro w i hw φ hφ hc hs
  exact localized_edge (hf w) (hf (i :: w)) (he w i hw)
    (ha w) (ha (i :: w)) φ hφ hc hs

-- Work with the same representatives for the weak identity, the norm
-- bound and the values of the fixed read, including the zero word.
private theorem read_values
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : C4 →L[ℝ] F)
    {O : Set E4} {f : Word → E4 → C4}
    {a : Word → Lp C4 2 (volume.restrict O)}
    (ha : ∀ w, ⇑(a w) =ᵐ[volume.restrict O] f w)
    (w : Word) :
    ⇑(L.compLpL 2 (volume.restrict O) (a w)) =ᵐ[volume.restrict O]
      fun x => L (f w x) := by
  filter_upwards [L.coeFn_compLpL (a w), ha w] with x hx hy
  exact hx.trans (congrArg L hy)

private theorem read_norm
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : C4 →L[ℝ] F)
    {O : Set E4} {B : ℝ}
    {a : Word → Lp C4 2 (volume.restrict O)}
    (ha : ∀ w, ‖a w‖ ≤ B)
    (w : Word) :
    ‖L.compLpL 2 (volume.restrict O) (a w)‖ ≤ ‖L‖ * B := by
  calc
    _ ≤ ‖L.compLpL 2 (volume.restrict O)‖ * ‖a w‖ :=
      (L.compLpL 2 (volume.restrict O)).le_opNorm (a w)
    _ ≤ ‖L‖ * ‖a w‖ :=
      mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _)
    _ ≤ ‖L‖ * B :=
      mul_le_mul_of_nonneg_left (ha w) (norm_nonneg _)

private theorem fixed_read
    (O : Set E4) (f : Word → E4 → C4) (B : ℝ)
    (hf : ∀ w, MemLp (f w) 2 volume ∧ (eLpNorm (f w) 2 volume).toReal ≤ B)
    (he : ∀ w : Word, ∀ i : Fin 4, w.length < 3 →
      firstWeakJet (f w) (f (i :: w)) i)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : C4 →L[ℝ] F) :
    ∃ b : Word → Lp F 2 (volume.restrict O),
      OrderedWeakJets O 3 b ∧
      (∀ w, ⇑(b w) =ᵐ[volume.restrict O] fun x => L (f w x)) ∧
      (∀ w, ‖b w‖ ≤ ‖L‖ * B) := by
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  obtain ⟨a, ha, hnorm⟩ := restrict_rows O f B hf
  have hw : OrderedWeakJets O 3 a :=
    all_local_edges O f (fun w => (hf w).1) he a ha
  let b := fun w => L.compLpL 2 (volume.restrict O) (a w)
  have hw' : OrderedWeakJets O 3 b :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet L O 3 a hw
  exact ⟨b, hw', read_values L ha, read_norm L hnorm⟩

/-- Prepending a direction records the next actual weak derivative.
In particular the third row at [i,k,j] is read from Q j k i, with no
exchange of mixed derivatives and with the same bound as the base row. -/
theorem the_three_actual_complex_derivatives_give_every_ordered_local_row :
∀ (O : Set E4), IsOpen O →
  ∀ (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (B : ℝ), 0 ≤ B →
  (MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B) →
  (∀ j, MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
    (eLpNorm (U j) 2 volume).toReal ≤ B) →
  (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
    (eLpNorm (D j k) 2 volume).toReal ≤ B) →
  (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
    (eLpNorm (Q j k i) 2 volume).toReal ≤ B) →
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : C4 →L[ℝ] F),
  ∃ a : List (Fin 4) → Lp F 2 (volume.restrict O),
    OrderedWeakJets O 3 a ∧
    ⇑(a []) =ᵐ[volume.restrict O] (fun x => L (v x)) ∧
    (∀ w : List (Fin 4), w.length ≤ 3 → ‖a w‖ ≤ ‖L‖ * B) ∧
    (∀ j, ⇑(a [j]) =ᵐ[volume.restrict O] (fun x => L (U j x))) ∧
    (∀ j k, ⇑(a [k, j]) =ᵐ[volume.restrict O] (fun x => L (D j k x))) ∧
    (∀ j k i, ⇑(a [i, k, j]) =ᵐ[volume.restrict O] (fun x => L (Q j k i x))) := by
  intro O _hO v U D Q B hB hv hU hD hQ F _ _ _ L
  let f := row v U D Q
  have hf : ∀ w, MemLp (f w) 2 volume ∧ (eLpNorm (f w) 2 volume).toReal ≤ B :=
    row_bound v U D Q B hB hv
      (fun j => ⟨(hU j).1, (hU j).2.2⟩)
      (fun j k => ⟨(hD j k).1, (hD j k).2.2⟩)
      (fun j k i => ⟨(hQ j k i).1, (hQ j k i).2.2⟩)
  have he : ∀ w : Word, ∀ i : Fin 4, w.length < 3 →
      firstWeakJet (f w) (f (i :: w)) i :=
    row_edge v U D Q
      (fun j => (hU j).2.1)
      (fun j k => (hD j k).2.1)
      (fun j k i => (hQ j k i).2.1)
  obtain ⟨a, hw, ha, hn⟩ := fixed_read O f B hf he L
  exact ⟨a, hw, ha [], fun w _ => hn w,
    fun j => ha [j],
    fun j k => ha [k, j],
    fun j k i => ha [i, k, j]⟩

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O →
  ∀ (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (B : ℝ), 0 ≤ B →
  (MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B) →
  (∀ j, MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
    (eLpNorm (U j) 2 volume).toReal ≤ B) →
  (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
    (eLpNorm (D j k) 2 volume).toReal ≤ B) →
  (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
    (eLpNorm (Q j k i) 2 volume).toReal ≤ B) →
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : C4 →L[ℝ] F),
  ∃ a : List (Fin 4) → Lp F 2 (volume.restrict O),
    OrderedWeakJets O 3 a ∧
    ⇑(a []) =ᵐ[volume.restrict O] (fun x => L (v x)) ∧
    (∀ w : List (Fin 4), w.length ≤ 3 → ‖a w‖ ≤ ‖L‖ * B) ∧
    (∀ j, ⇑(a [j]) =ᵐ[volume.restrict O] (fun x => L (U j x))) ∧
    (∀ j k, ⇑(a [k, j]) =ᵐ[volume.restrict O] (fun x => L (D j k x))) ∧
    (∀ j k i, ⇑(a [i, k, j]) =ᵐ[volume.restrict O] (fun x => L (Q j k i x))) := the_three_actual_complex_derivatives_give_every_ordered_local_row

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow
