import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Actual smooth two-strand twist boxes with exact straight collars

This file constructs open spatial tangles, not closed knots. The two strands
are concrete coordinate curves in real three-space. Every phase gives two
disjoint smooth graph embeddings. The finite half-twist schedule uses smooth
steps that are constant on both sides of each unit cell, including at every
integer seam.

The plane of projection is coordinates 0 and 1, with larger coordinate 2
interpreted as over. A decreasing phase has the rising diagonal over at a
crossing, as in Tran arXiv:1911.03798v6 Figure 1's crossing glyph. Consequently
both boxes of C(2m,-2m) use `fullPhase m`: each schedule contains m *pairs* of
negative half-turns, total angle -2*pi*m. Their opposite Conway labels come
from Tran's opposite sign conventions for the two boxes. No closed C-family
identification, crossing count, crossing-change path, or unknotting bound is
claimed in this file.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators

namespace KnotHolonomy.Family.SmoothTwistBox

abbrev Space := Fin 3 → ℝ

/-- The labels of the two opposite points on each circular cross-section. -/
def strandSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

@[simp] theorem strandSign_zero : strandSign 0 = 1 := by simp [strandSign]
@[simp] theorem strandSign_one : strandSign 1 = -1 := by simp [strandSign]

theorem strandSign_injective : Injective strandSign := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [strandSign] at h

theorem strandSign_sq (i : Fin 2) : strandSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [strandSign]

/-- Concrete opposite strands around the first coordinate axis. -/
def strand (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) : Space :=
  ![s, strandSign i * Real.cos (φ s), strandSign i * Real.sin (φ s)]

@[simp] theorem strand_axial (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    strand φ i s 0 = s := rfl

/-- Both strands lie on the radius-one cylinder, independently of the phase. -/
theorem strand_radius (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    (strand φ i s 1) ^ 2 + (strand φ i s 2) ^ 2 = 1 := by
  dsimp [strand]
  rw [mul_pow, mul_pow, strandSign_sq]
  simpa only [one_mul] using Real.cos_sq_add_sin_sq (φ s)

/-- This is a smooth coordinate curve whenever its phase is smooth. -/
theorem strand_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    ContDiff ℝ ∞ (strand φ i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_id
  · exact contDiff_const.mul (Real.contDiff_cos.comp hφ)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hφ)

/-- All source points on both strands are distinct in actual three-space.
The statement is stronger than separate injectivity of the two strands. -/
theorem strand_union_injective (φ : ℝ → ℝ) :
    Injective (fun p : Fin 2 × ℝ => strand φ p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hst : s = t := congrFun h 0
  subst t
  have hc := congrFun h 1
  have hs := congrFun h 2
  change strandSign i * Real.cos (φ s) = strandSign j * Real.cos (φ s) at hc
  change strandSign i * Real.sin (φ s) = strandSign j * Real.sin (φ s) at hs
  have hij : strandSign i = strandSign j := by
    calc
      strandSign i = strandSign i *
          (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq]; ring
      _ = (strandSign i * Real.cos (φ s)) * Real.cos (φ s) +
          (strandSign i * Real.sin (φ s)) * Real.sin (φ s) := by ring
      _ = (strandSign j * Real.cos (φ s)) * Real.cos (φ s) +
          (strandSign j * Real.sin (φ s)) * Real.sin (φ s) := by rw [hc, hs]
      _ = strandSign j * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by ring
      _ = strandSign j := by rw [Real.cos_sq_add_sin_sq]; ring
  exact Prod.ext (strandSign_injective hij) rfl

/-- A strand has the first coordinate as an actual continuous left inverse. -/
theorem strand_isEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    IsEmbedding (strand φ i) := by
  apply Function.LeftInverse.isEmbedding (f := fun p : Space => p 0)
      (g := strand φ i) (fun _ => rfl)
  · exact continuous_apply 0
  · exact (strand_smooth hφ i).continuous

/-- Its ordinary velocity has axial coordinate one everywhere. -/
def velocity (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) : Space :=
  ![1, strandSign i * (-Real.sin (φ s) * deriv φ s),
    strandSign i * (Real.cos (φ s) * deriv φ s)]

theorem strand_hasDerivAt {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 2) (s : ℝ) : HasDerivAt (strand φ i) (velocity φ i s) s := by
  have hd := (hφ.differentiable (by simp) s).hasDerivAt
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasDerivAt_id s
  · exact ((Real.hasDerivAt_cos (φ s)).comp s hd).const_mul (strandSign i)
  · exact ((Real.hasDerivAt_sin (φ s)).comp s hd).const_mul (strandSign i)

theorem velocity_ne_zero (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    velocity φ i s ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [velocity] at h0

/-- The actual Frechet differential is injective; no regularity is assumed. -/
theorem strand_fderiv_injective {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 2) (s : ℝ) : Injective (fderiv ℝ (strand φ i) s) := by
  intro u v huv
  rw [(strand_hasDerivAt hφ i s).hasFDerivAt.fderiv] at huv
  have h0 := congrFun huv 0
  simpa [velocity, ContinuousLinearMap.toSpanSingleton_apply] using h0

/-- A genuine chart-normal-form immersion, obtained using the proved
finite-dimensional inverse-function construction. -/
theorem strand_isImmersion {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ (strand φ i) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro s
  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    (strand_smooth hφ i) s (strand_fderiv_injective hφ i s)

/-- Bundle the concrete coordinates as an actual smooth graph embedding. -/
def strandEmbedding {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ ℝ Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (strand φ i)
    ⟨strand_isImmersion hφ i, strand_isEmbedding hφ i⟩

@[simp] theorem strandEmbedding_apply {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 2) (s : ℝ) : strandEmbedding hφ i s = strand φ i s := rfl

/-- Each pair occupies two consecutive unit cells. `a` and `b` count
signed half-turns in the first and second cells respectively. -/
def pairPhase (m : ℕ) (a b : ℝ) (s : ℝ) : ℝ :=
  Real.pi * ∑ k : Fin m,
    (a * Real.smoothTransition (s - 2 * (k.val : ℝ)) +
     b * Real.smoothTransition (s - (2 * (k.val : ℝ) + 1)))

theorem pairPhase_smooth (m : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (pairPhase m a b) := by
  unfold pairPhase
  apply contDiff_const.mul
  apply ContDiff.sum
  intro k _
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)))

/-- An entire half-line collar is straight before the first cell. -/
theorem pairPhase_left_collar (m : ℕ) (a b : ℝ) {s : ℝ} (hs : s ≤ 0) :
    pairPhase m a b s = 0 := by
  unfold pairPhase
  have h₁ : ∀ k : Fin m, Real.smoothTransition (s - 2 * (k.val : ℝ)) = 0 := by
    intro k
    apply Real.smoothTransition.zero_of_nonpos
    have hk : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    linarith
  have h₂ : ∀ k : Fin m,
      Real.smoothTransition (s - (2 * (k.val : ℝ) + 1)) = 0 := by
    intro k
    apply Real.smoothTransition.zero_of_nonpos
    have hk : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [h₁, h₂, mul_zero, zero_add, Finset.sum_const_zero]

/-- The phase is exactly the sum of the prescribed half-turns after
all cells, on a whole half-line rather than at a single endpoint. -/
theorem pairPhase_right_collar (m : ℕ) (a b : ℝ) {s : ℝ} (hs : 2 * (m : ℝ) ≤ s) :
    pairPhase m a b s = Real.pi * (m : ℝ) * (a + b) := by
  unfold pairPhase
  have h₁ : ∀ k : Fin m, Real.smoothTransition (s - 2 * (k.val : ℝ)) = 1 := by
    intro k
    apply Real.smoothTransition.one_of_one_le
    have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    linarith
  have h₂ : ∀ k : Fin m,
      Real.smoothTransition (s - (2 * (k.val : ℝ) + 1)) = 1 := by
    intro k
    apply Real.smoothTransition.one_of_one_le
    have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    linarith
  simp only [h₁, h₂, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ring

/-- The glyph convention needed in both boxes of Tran's C(2m,-2m).
There are m pairs of negative half-turns, total angle -2*pi*m. -/
def fullPhase (m : ℕ) : ℝ → ℝ := pairPhase m (-1) (-1)

/-- Flip the height of the second half-turn in each pair. Its total
phase is zero; identifying the resulting planar curve is a separate theorem. -/
def cancelledPhase (m : ℕ) : ℝ → ℝ := pairPhase m (-1) 1

/-- The two phases share the exact initial straight collar. -/
theorem full_strand_left_collar (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ≤ 0) :
    strand (fullPhase m) i s = ![s, strandSign i, 0] := by
  simp [strand, fullPhase, pairPhase_left_collar m (-1) (-1) hs]

/-- An even number 2m of half-turns preserves the endpoint labels. -/
theorem full_strand_right_collar (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : 2 * (m : ℝ) ≤ s) : strand (fullPhase m) i s = ![s, strandSign i, 0] := by
  have hp : fullPhase m s = -((m : ℝ) * (2 * Real.pi)) := by
    rw [fullPhase, pairPhase_right_collar m (-1) (-1) hs]
    ring
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 m
  simp [strand, hp, Real.cos_nat_mul_two_pi, hsin]

/-- The cancelled schedule has the same exact straight collars. -/
theorem cancelled_strand_collar (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : s ≤ 0 ∨ 2 * (m : ℝ) ≤ s) :
    strand (cancelledPhase m) i s = ![s, strandSign i, 0] := by
  have hp : cancelledPhase m s = 0 := by
    rcases hs with hs | hs
    · exact pairPhase_left_collar m (-1) 1 hs
    · rw [cancelledPhase, pairPhase_right_collar m (-1) 1 hs]
      ring
  simp [strand, hp]




/-- The finite cell constructor genuinely appends a pair of half-turns. -/
theorem pairPhase_succ (m : ℕ) (a b s : ℝ) :
    pairPhase (m + 1) a b s = pairPhase m a b s + Real.pi *
      (a * Real.smoothTransition (s - 2 * (m : ℝ)) +
       b * Real.smoothTransition (s - (2 * (m : ℝ) + 1))) := by
  simp only [pairPhase, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  ring

private theorem cos_pair_cancel (u : ℝ) :
    Real.cos (-Real.pi * (Real.smoothTransition u + Real.smoothTransition (u - 1))) =
      Real.cos (-Real.pi * Real.smoothTransition u +
        Real.pi * Real.smoothTransition (u - 1)) := by
  by_cases hu : u ≤ 1
  · have hz : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hz]
  · have ho : Real.smoothTransition u = 1 :=
      Real.smoothTransition.one_of_one_le (le_of_lt (not_le.mp hu))
    rw [ho]
    rw [show -Real.pi * (1 + Real.smoothTransition (u - 1)) =
        -(Real.pi + Real.pi * Real.smoothTransition (u - 1)) by ring]
    rw [show -Real.pi * 1 + Real.pi * Real.smoothTransition (u - 1) =
        -(Real.pi - Real.pi * Real.smoothTransition (u - 1)) by ring]
    simp [Real.cos_add]

/-- Reversing the second half-turn of every pair retains the entire
actual planar projection, including every attachment collar. -/
theorem cos_fullPhase_eq_cancelledPhase (m : ℕ) (s : ℝ) :
    Real.cos (fullPhase m s) = Real.cos (cancelledPhase m s) := by
  induction m with
  | zero => simp [fullPhase, cancelledPhase, pairPhase]
  | succ m ihm =>
    have hfull := pairPhase_succ m (-1) (-1) s
    have hcancel := pairPhase_succ m (-1) 1 s
    change fullPhase (m + 1) s = fullPhase m s + Real.pi *
      ((-1) * Real.smoothTransition (s - 2 * (m : ℝ)) +
       (-1) * Real.smoothTransition (s - (2 * (m : ℝ) + 1))) at hfull
    change cancelledPhase (m + 1) s = cancelledPhase m s + Real.pi *
      ((-1) * Real.smoothTransition (s - 2 * (m : ℝ)) +
       1 * Real.smoothTransition (s - (2 * (m : ℝ) + 1))) at hcancel
    rw [hfull, hcancel]
    by_cases hs : s ≤ 2 * (m : ℝ)
    · have h₀ : Real.smoothTransition (s - 2 * (m : ℝ)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have h₁ : Real.smoothTransition (s - (2 * (m : ℝ) + 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simpa [h₀, h₁] using ihm
    · have hs' : 2 * (m : ℝ) ≤ s := le_of_lt (not_le.mp hs)
      have hp : fullPhase m s = -((m : ℝ) * (2 * Real.pi)) := by
        rw [fullPhase, pairPhase_right_collar m (-1) (-1) hs']
        ring
      have hq : cancelledPhase m s = 0 := by
        rw [cancelledPhase, pairPhase_right_collar m (-1) 1 hs']
        ring
      rw [hp, hq, zero_add]
      rw [show -((m : ℝ) * (2 * Real.pi)) + Real.pi *
          ((-1) * Real.smoothTransition (s - 2 * (m : ℝ)) +
           (-1) * Real.smoothTransition (s - (2 * (m : ℝ) + 1))) =
          -Real.pi * (Real.smoothTransition (s - 2 * (m : ℝ)) +
            Real.smoothTransition (s - (2 * (m : ℝ) + 1))) -
          (m : ℝ) * (2 * Real.pi) by ring]
      rw [Real.cos_sub_nat_mul_two_pi]
      have he : s - (2 * (m : ℝ) + 1) = (s - 2 * (m : ℝ)) - 1 := by ring
      rw [he]
      convert cos_pair_cancel (s - 2 * (m : ℝ)) using 1
      congr 1
      ring

/-- The coordinate-plane projection of one concrete spatial strand. -/
def planarStrand (φ : ℝ → ℝ) (i : Fin 2) (s : ℝ) :
    KnotHolonomy.Unknotting.DiagramEquivalence.Plane :=
  ![s, strandSign i * Real.cos (φ s)]

/-- Projection equality is an actual equality of coordinate functions. -/
theorem full_planarStrand_eq_cancelled (m : ℕ) (i : Fin 2) :
    planarStrand (fullPhase m) i = planarStrand (cancelledPhase m) i := by
  funext s
  simp only [planarStrand, cos_fullPhase_eq_cancelledPhase]

/-- The explicit phase-shrinking movie for the zero-total-phase tangle.
An ambient extension and the closure are still separate geometric tasks. -/
def cancelledMovie (m : ℕ) (t : ℝ) (i : Fin 2) (s : ℝ) : Space :=
  strand (fun u => (1 - t) * cancelledPhase m u) i s

/-- Smoothness is joint in movie time and strand position. -/
theorem cancelledMovie_joint_smooth (m : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cancelledMovie m p.1 i p.2) := by
  have hphase : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 - p.1) * cancelledPhase m p.2) :=
    (contDiff_const.sub contDiff_fst).mul ((pairPhase_smooth m (-1) 1).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_snd
  · exact contDiff_const.mul (Real.contDiff_cos.comp hphase)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hphase)

/-- Every movie frame consists of two actual disjoint strands. -/
theorem cancelledMovie_union_injective (m : ℕ) (t : ℝ) :
    Injective (fun p : Fin 2 × ℝ => cancelledMovie m t p.1 p.2) :=
  strand_union_injective _

/-- Every frame is a genuine smooth embedding of each real strand. -/
def cancelledMovieEmbedding (m : ℕ) (t : ℝ) (i : Fin 2) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ ℝ Space :=
  strandEmbedding (φ := fun u => (1 - t) * cancelledPhase m u)
    (contDiff_const.mul (pairPhase_smooth m (-1) 1)) i

@[simp] theorem cancelledMovie_zero (m : ℕ) (i : Fin 2) (s : ℝ) :
    cancelledMovie m 0 i s = strand (cancelledPhase m) i s := by
  simp [cancelledMovie]

@[simp] theorem cancelledMovie_one (m : ℕ) (i : Fin 2) (s : ℝ) :
    cancelledMovie m 1 i s = ![s, strandSign i, 0] := by
  simp [cancelledMovie, strand]

/-- The whole movie is constant on exact exterior collars. -/
theorem cancelledMovie_collar (m : ℕ) (t : ℝ) (i : Fin 2) {s : ℝ}
    (hs : s ≤ 0 ∨ 2 * (m : ℝ) ≤ s) :
    cancelledMovie m t i s = ![s, strandSign i, 0] := by
  have hp : cancelledPhase m s = 0 := by
    rcases hs with hs | hs
    · exact pairPhase_left_collar m (-1) 1 hs
    · rw [cancelledPhase, pairPhase_right_collar m (-1) 1 hs]
      ring
  simp [cancelledMovie, strand, hp]



/-- Each projected strand is a smooth graph without a self-crossing. -/
theorem planarStrand_injective (φ : ℝ → ℝ) (i : Fin 2) :
    Injective (planarStrand φ i) := by
  intro s t h
  exact congrFun h 0

/-- All crossings of the projected tangle are exactly the zeros of its
cosine phase. This is a coordinate theorem, with no crossing list supplied. -/
theorem planarStrand_crossing_iff (φ : ℝ → ℝ) (i j : Fin 2) (hij : i ≠ j)
    (s t : ℝ) : planarStrand φ i s = planarStrand φ j t ↔
      s = t ∧ Real.cos (φ s) = 0 := by
  constructor
  · intro h
    have hst : s = t := congrFun h 0
    subst t
    refine ⟨rfl, ?_⟩
    have hc := congrFun h 1
    change strandSign i * Real.cos (φ s) = strandSign j * Real.cos (φ s) at hc
    have hsign : strandSign i - strandSign j ≠ 0 := by
      intro hz
      exact hij (strandSign_injective (sub_eq_zero.mp hz))
    have hprod : (strandSign i - strandSign j) * Real.cos (φ s) = 0 := by
      calc
        _ = strandSign i * Real.cos (φ s) - strandSign j * Real.cos (φ s) := by ring
        _ = 0 := sub_eq_zero.mpr hc
    exact (mul_eq_zero.mp hprod).resolve_left hsign
  · rintro ⟨rfl, hc⟩
    simp [planarStrand, hc]

@[simp] theorem cancelledMovieEmbedding_apply (m : ℕ) (t : ℝ) (i : Fin 2) (s : ℝ) :
    cancelledMovieEmbedding m t i s = cancelledMovie m t i s := rfl

end KnotHolonomy.Family.SmoothTwistBox

