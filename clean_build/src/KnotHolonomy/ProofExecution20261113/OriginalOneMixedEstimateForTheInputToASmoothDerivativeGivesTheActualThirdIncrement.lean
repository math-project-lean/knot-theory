import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
import KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxHeartbeats 46000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113
open private smooth_on_compact_convex from KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
open private translated_domain translated_derivative exact_rectangle from KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 460000000
set_option maxRecDepth 106000
set_option synthInstance.maxHeartbeats 3700000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement

section

variable {A G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Replace the last reading by the one on the parallelogram, charging
-- the change of that single reading to the first derivative bound.
private theorem corrected_rectangle {S : Set A} (hc : Convex ℝ S)
    {P : A → G} {C : ℝ} (hC : 0 < C)
    (hd : ∀ z ∈ S, HasFDerivAt P (fderiv ℝ P z) z)
    (hi : ∀ z ∈ S, ∀ t ∈ S, ‖P z - P t‖ ≤ C * ‖z - t‖)
    (hj : ∀ z ∈ S, ∀ t ∈ S, ‖fderiv ℝ P z - fderiv ℝ P t‖ ≤ C * ‖z - t‖)
    {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S)
    (hd' : d ∈ S) (he : c + (b - a) ∈ S)
    {L D r s : ℝ} (hh : ‖b - a‖ ≤ D * s) (hk : ‖c - a‖ ≤ D * r)
    (herr : ‖d - (c + (b - a))‖ ≤ L * (r * s)) :
    ‖(P d - P c) - (P b - P a)‖ ≤ (C * L + C * D * D) * s * r := by
  have hji : ∀ z ∈ S, ∀ t ∈ S,
      ‖fderiv ℝ P z - fderiv ℝ P t‖ ≤ C * dist z t ^ (1 : ℝ) := by
    intro z hz t ht
    rw [Real.rpow_one, dist_eq_norm]
    exact hj z hz t ht
  have hba : a + (b - a) = b := by abel
  have hca : a + (c - a) = c := by abel
  have hr := exact_rectangle (h := b - a) (k := c - a) hc hd hji ha
    (by rwa [hba]) (by rwa [hca]) (by rwa [hca])
  rw [hba, hca, Real.rpow_one] at hr
  calc
    _ = ‖(P d - P (c + (b - a))) +
        ((P (c + (b - a)) - P c) - (P b - P a))‖ := by congr 1; abel
    _ ≤ ‖P d - P (c + (b - a))‖ +
        ‖(P (c + (b - a)) - P c) - (P b - P a)‖ := norm_add_le _ _
    _ ≤ C * (L * (r * s)) + C * ((D * s) * (D * r)) :=
      add_le_add ((hi d hd' _ he).trans (mul_le_mul_of_nonneg_left herr hC.le))
        (hr.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hh hk (norm_nonneg _) ((norm_nonneg _).trans hh)) hC.le))
    _ = _ := by ring

-- A first derivative estimate for the shifted difference suffices on
-- the intersection, even if the intersection has empty interior.
private theorem shifted_rectangle {K : Set A} (hc : Convex ℝ K)
    {f : A → G} {T : A → A →L[ℝ] G}
    (hf : ∀ z ∈ K, HasFDerivAt f (T z) z)
    {x y h v : A} {B : ℝ}
    (hi : ∀ a ∈ K, ∀ b ∈ K, a + v ∈ K → b + v ∈ K →
      ‖(T (a+v) - T a) - (T (b+v) - T b)‖ ≤ B * dist a b)
    (hx : x ∈ K) (hy : y ∈ K) (hxh : x+h ∈ K) (hyh : y+h ∈ K)
    (hxv : x+v ∈ K) (hyv : y+v ∈ K) (hxvh : x+v+h ∈ K) (hyvh : y+v+h ∈ K) :
    ‖((f (x+v+h) - f (x+v)) - (f (y+v+h) - f (y+v))) -
      ((f (x+h) - f x) - (f (y+h) - f y))‖ ≤ B * (‖h‖ * dist x y) := by
  let S := {z : A | z ∈ K ∧ z + v ∈ K}
  let g := fun z => f (z + v) - f z
  have hd : ∀ z ∈ K, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z hz => (hf z hz).differentiableAt.hasFDerivAt
  have hg : ∀ z ∈ S, HasFDerivAt g (fderiv ℝ g z) z ∧
      fderiv ℝ g z = T (z + v) - T z := by
    intro z hz
    have ht := translated_derivative (k := v) (hd z hz.1) (hd _ hz.2)
    refine ⟨ht.differentiableAt.hasFDerivAt, ?_⟩
    exact ht.fderiv.trans (by rw [(hf _ hz.2).fderiv, (hf _ hz.1).fderiv])
  have hj : ∀ a ∈ S, ∀ b ∈ S,
      ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B * dist a b ^ (1 : ℝ) := by
    intro a ha b hb
    rw [(hg a ha).2, (hg b hb).2, Real.rpow_one]
    exact hi a ha.1 b hb.1 ha.2 hb.2
  have hyx : y + (x - y) = x := by abel
  have hr := exact_rectangle (h := h) (k := x-y) (u := g)
    (translated_domain hc v) (fun z hz => (hg z hz).1) hj
    (show y ∈ S from ⟨hy, hyv⟩) ⟨hyh, by rwa [add_right_comm y h v]⟩
    (by rw [hyx]; exact ⟨hx, hxv⟩)
    (by rw [hyx]; exact ⟨hxh, by rwa [add_right_comm x h v]⟩)
  rw [hyx, Real.rpow_one, ← dist_eq_norm x y] at hr
  refine le_trans (le_of_eq ?_) hr
  dsimp only [g]
  rw [add_right_comm x h v, add_right_comm y h v]
  congr 1
  abel

end

theorem a_smooth_read_of_values_with_bounded_rectangles_as_the_true_derivative_gives_uniform_translated_increments :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ P : E × F → E →L[ℝ] H, ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ L : ℝ, 0 ≤ L →
    let input := fun (w : E → F) =>
      (∀ x ∈ K, ‖w x‖ ≤ L) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖w x - w y‖ ≤ L * dist x y) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ v : E, ‖v‖ ≤ 1 → x+v ∈ K → y+v ∈ K →
        ‖(w (x+v) - w x) - (w (y+v) - w y)‖ ≤ L * (dist x y * ‖v‖ ^ (1/4 : ℝ))
    let diff := fun (f : E → H) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → H) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → F, input w →
      ∀ f : E → H, (∀ x ∈ K, HasFDerivAt f (P (x,w x)) x) → third C f := by
  intro E F H _ _ _ _ _ _ _ Ω K ho hk hv hs P hP L hL
  let : ProperSpace F := FiniteDimensional.proper_real F
  let S := K ×ˢ Metric.closedBall (0 : F) (3 * L)
  let U := Ω ×ˢ (Set.univ : Set F)
  have hopen : IsOpen U := ho.prod isOpen_univ
  have hcompact : IsCompact S := hk.prod (isCompact_closedBall (0 : F) (3 * L))
  have hconv : Convex ℝ S := hv.prod (convex_closedBall (0 : F) (3 * L))
  have hsub : S ⊆ U := fun _ hz => ⟨hs hz.1, Set.mem_univ _⟩
  obtain ⟨C, hC, _, _, hi, hj⟩ :=
    smooth_on_compact_convex hopen hcompact hconv hsub hP
  have hd : ∀ z ∈ S, HasFDerivAt P (fderiv ℝ P z) z := by
    intro z hz
    exact ((hP.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds (hsub hz))).hasFDerivAt
  let D := max 1 L
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  intro input diff third
  refine ⟨C * L + C * D * D, by positivity, ?_⟩
  intro w hw f hf
  let a : E → E × F := fun z => (z,w z)
  have ha : ∀ z ∈ K, a z ∈ S := by
    intro z hz
    refine ⟨hz, ?_⟩
    change dist (w z) 0 ≤ 3 * L
    rw [dist_zero_right]
    exact (hw.1 z hz).trans (by linarith)
  have hlip : ∀ z ∈ K, ∀ t ∈ K, ‖a z - a t‖ ≤ D * dist z t := by
    intro z hz t ht
    change max ‖z - t‖ ‖w z - w t‖ ≤ D * dist z t
    rw [← dist_eq_norm]
    exact max_le (le_mul_of_one_le_left dist_nonneg hD)
      ((hw.2.1 z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  intro x hx y hy h v hv1 hxh hyh hxv hyv hxvh hyvh
  have hpow : ‖v‖ ≤ ‖v‖ ^ (1/4 : ℝ) := by
    have he := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg v) hv1
      (show (0 : ℝ) ≤ 1/4 by norm_num) (show (1/4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at he
  let B := (C * L + C * D * D) * ‖v‖ ^ (1/4 : ℝ)
  have hm : ∀ z ∈ K, ∀ t ∈ K, z+v ∈ K → t+v ∈ K →
      ‖(P (a (z+v)) - P (a z)) - (P (a (t+v)) - P (a t))‖ ≤ B * dist z t := by
    intro z hz t ht hzv htv
    have he : a z + (a (t+v) - a t) ∈ S := by
      constructor
      · change z + (t + v - t) ∈ K
        rwa [show t + v - t = v by abel]
      · change dist (w z + (w (t+v) - w t)) 0 ≤ 3 * L
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans
          ((add_le_add (hw.1 z hz) ((norm_sub_le _ _).trans
            (add_le_add (hw.1 _ htv) (hw.1 t ht)))).trans (by linarith))
    have hh : ‖a (t+v) - a t‖ ≤ D * ‖v‖ ^ (1/4 : ℝ) := by
      have hb := hlip _ htv _ ht
      rw [dist_eq_norm, show t + v - t = v by abel] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hpow hD'.le)
    have herr : ‖a (z+v) - (a z + (a (t+v) - a t))‖ ≤
        L * (dist z t * ‖v‖ ^ (1/4 : ℝ)) := by
      change max ‖z + v - (z + (t + v - t))‖
        ‖w (z+v) - (w z + (w (t+v) - w t))‖ ≤ _
      rw [show z + v - (z + (t + v - t)) = 0 by abel,
        norm_zero, max_eq_right (norm_nonneg _), show w (z+v) - (w z + (w (t+v) - w t)) =
          (w (z+v) - w z) - (w (t+v) - w t) by abel]
      exact hw.2.2 z hz t ht v hv1 hzv htv
    exact corrected_rectangle hconv hC hd hi hj (ha t ht) (ha _ htv)
      (ha z hz) (ha _ hzv) he hh (hlip z hz t ht) herr
  refine (shifted_rectangle (T := fun z => P (a z)) hv hf hm hx hy hxh hyh
    hxv hyv hxvh hyvh).trans (le_of_eq ?_)
  dsimp only [B]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement
