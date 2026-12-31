import KnotHolonomy.ProofExecution20261113.OriginalEightCornerIncrementsOfTheCompleteUnitaryTransportWithAllItsFrameChanges
import KnotHolonomy.ProofExecution20261113.OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalEightCornerIncrementsOfTheCompleteUnitaryTransportWithAllItsFrameChanges OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges
set_option maxHeartbeats 655000000
set_option maxRecDepth 132000
set_option synthInstance.maxHeartbeats 5500000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueCoreLimitsInTheMovingFramesInheritTheTranslatedRectangularEstimateOnEveryTimePiece

private abbrev Box (E : Type) := Bool → Bool → Bool → E

private def mixed (W : Box Matrix2) :=
  ((W true true true - W false true true) - (W true false true - W false false true)) -
  ((W true true false - W false true false) - (W true false false - W false false false))

private def rectBound (L r s : ℝ) (P Q R S : Matrix2) : Prop :=
  ‖Q - P‖ ≤ L * r ∧ ‖S - R‖ ≤ L * r ∧
  ‖R - P‖ ≤ L * s ∧ ‖S - Q‖ ≤ L * s ∧
  ‖(S - R) - (Q - P)‖ ≤ L * (r*s)

private def boxBound (L r s t : ℝ) (W : Box Matrix2) : Prop :=
  (∀ c, rectBound L r s (W false false c) (W true false c) (W false true c) (W true true c)) ∧
  (∀ b, rectBound L r t (W false b false) (W true b false) (W false b true) (W true b true)) ∧
  (∀ a, rectBound L s t (W a false false) (W a true false) (W a false true) (W a true true)) ∧
  ‖mixed W‖ ≤ L * (r*s*t)

private theorem subClose {a b c d : Matrix2} {e : ℝ}
    (h : ‖a - b‖ ≤ e) (k : ‖c - d‖ ≤ e) :
    ‖(a-c) - (b-d)‖ ≤ e+e := by
  rw [show a-c-(b-d) = a-b-(c-d) by abel]
  exact (norm_sub_le _ _).trans (add_le_add h k)

private theorem enlargeByError {a b : Matrix2} {L u e : ℝ}
    (ha : ‖a - b‖ ≤ e) (hb : ‖b‖ ≤ L*u) (he : e ≤ 8*u) :
    ‖a‖ ≤ (L+8)*u := by
  rw [add_mul, add_comm (L*u)]
  exact (norm_le_norm_sub_add a b).trans (add_le_add (ha.trans he) hb)

variable {E : Type} [NormedAddCommGroup E]

private def regularTwo (K : Set E) (L : ℝ) (f : E → Matrix2) : Prop :=
  (∀ x ∈ K, ∀ h : E, x+h ∈ K → ‖f (x+h) - f x‖ ≤ L * ‖h‖) ∧
  (∀ x ∈ K, ∀ h k : E, x+h ∈ K → x+k ∈ K → x+k+h ∈ K →
    ‖(f (x+k+h) - f (x+k)) - (f (x+h) - f x)‖ ≤ L * (‖h‖ * ‖k‖))

private theorem oneFace {K : Set E} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (f F : E → Matrix2) (hf : regularTwo K L f)
    (hF : ∀ z ∈ K, ‖F z - f z‖ ≤ e)
    {r s : ℝ} (hr : e ≤ r) (hs : e ≤ s) (hrs : e ≤ r*s)
    {h k : E} (hh : ‖h‖ ≤ r) (hk : ‖k‖ ≤ s)
    {P Q R S : E} (hp : P ∈ K) (hq : Q ∈ K) (hu : R ∈ K) (hw : S ∈ K)
    (eq : Q = P+h) (eu : R = P+k) (ew : S = R+h) :
    rectBound (L+8) r s (F P) (F Q) (F R) (F S) := by
  subst Q
  subst S
  subst R
  have edge : ∀ (x d : E) (u : ℝ), x ∈ K → x+d ∈ K → ‖d‖ ≤ u → e ≤ u →
      ‖F (x+d) - F x‖ ≤ (L+8)*u := by
    intro x d u hx hxd hd he'
    exact enlargeByError (subClose (hF _ hxd) (hF _ hx))
      ((hf.1 x hx d hxd).trans (mul_le_mul_of_nonneg_left hd hL)) (by linarith only [he, he'])
  refine ⟨edge P h r hp hq hh hr, edge (P+k) h r hu hw hh hr,
    edge P k s hp hu hk hs, ?_, ?_⟩
  · rw [add_right_comm P k h]
    exact edge (P+h) k s hq (by rwa [add_right_comm P h k]) hk hs
  · have hscale := mul_le_mul hh hk (norm_nonneg k) (he.trans hr)
    exact enlargeByError
      (subClose (subClose (hF _ hw) (hF _ hu)) (subClose (hF _ hq) (hF _ hp)))
      ((hf.2 P hp h k hq hu hw).trans (mul_le_mul_of_nonneg_left hscale hL))
      (by linarith only [he, hrs])

private theorem allFaces {K : Set E} {L e r s t : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hr : e ≤ r) (hs : e ≤ s) (ht : e ≤ t)
    (hrs : e ≤ r*s) (hrt : e ≤ r*t) (hst : e ≤ s*t) (hrst : e ≤ r*s*t)
    (p : Box E) (hp : ∀ a b c, p a b c ∈ K)
    {h k v : E} (hh : ‖h‖ ≤ r) (hk : ‖k‖ ≤ s) (hv : ‖v‖ ≤ t)
    (da : ∀ b c, p true b c = p false b c + h)
    (db : ∀ a c, p a true c = p a false c + k)
    (dc : ∀ a b, p a b true = p a b false + v)
    (f F : E → Matrix2) (hf : regularTwo K L f)
    (hm : ‖mixed (fun a b c => f (p a b c))‖ ≤ L * (r*s*t))
    (hF : ∀ z ∈ K, ‖F z - f z‖ ≤ e) :
    boxBound (L+8) r s t (fun a b c => F (p a b c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    exact oneFace hL he f F hf hF hr hs hrs hh hk (hp false false c) (hp true false c)
      (hp false true c) (hp true true c) (da false c) (db false c) (da true c)
  · intro b
    exact oneFace hL he f F hf hF hr ht hrt hh hv (hp false b false) (hp true b false)
      (hp false b true) (hp true b true) (da b false) (dc false b) (da b true)
  · intro a
    exact oneFace hL he f F hf hF hs ht hst hk hv (hp a false false) (hp a true false)
      (hp a false true) (hp a true true) (db a false) (dc a false) (db a true)
  · have d := fun b c => subClose (hF _ (hp true b c)) (hF _ (hp false b c))
    have d₂ := fun c => subClose (d true c) (d false c)
    exact enlargeByError (subClose (d₂ true) (d₂ false)) hm (by linarith only [hrst])

theorem the_limit_in_the_two_actual_frames_has_the_third_increment_of_the_local_coefficients_and_jumps :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ K : Set E,
    ∀ t : ℕ → ℝ,
    let I₀ := Icc (0 : ℝ) 1
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
    ∀ (B D : E → SU2) (F : ℕ → E → ℝ → SU2)
      (R : E → ℝ → Matrix2) (A : ℕ → E → ℝ → Matrix2),
    let g := fun j x r => (F j x r : Matrix2)
    let Q := fun x => g 0 x 0 * star (B x : Matrix2)
    let G := fun j x => (if j < N then g (j+1) x 0 else (D x : Matrix2)) * star (g j x 1)
    (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, HasDerivWithinAt (g j x)
      (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r) →
    ∀ (δ : ℕ → ℝ) (P U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P n x r * U n x r)) I₀ r) →
    (∀ n, ∀ x ∈ K, ∀ r ∈ I₀, ‖P n x r - R x r‖ ≤ δ n) →
    let Y := fun n x => (D x : Matrix2) * U n x 1 * star (B x : Matrix2)
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let reg := fun (f : E → Matrix2) =>
      (∀ x ∈ K, ∀ h : E, x+h ∈ K → ‖f (x+h) - f x‖ ≤ L * ‖h‖) ∧
      (∀ x ∈ K, ∀ h k : E, x+h ∈ K → x+k ∈ K → x+k+h ∈ K →
        ‖diff f (x+k) x h‖ ≤ L * (‖h‖ * ‖k‖)) ∧ third L f
    reg Q → (∀ j ≤ N, reg (G j)) →
    (∀ j ≤ N, ∀ r ∈ I₀, reg (fun x => A j x r)) →
    ∀ f : E → Matrix2, (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) →
      third C f := by
  intro E instE instR N L hL
  obtain ⟨C, hC, bound⟩ :=
    the_six_rectangular_estimates_and_one_cubic_identity_propagate_the_third_difference_across_the_entire_transport
      N (L+8) (by positivity)
  obtain ⟨M, hM, piece⟩ :=
    the_true_rescaled_transport_has_the_actual_jumps_and_one_error_bound_for_every_corrected_coefficient
      (E := E) N
  refine ⟨C, hC, ?_⟩
  intro K t I₀ speed s hstart hend ht B D F R A g Q G dg δ P U hδ lim sol err
    Y diff third reg hQ hG hA f hf x hx y hy h v hv hxh hyh hxv hyv hxvh hyvh
  by_cases hzero : h = 0
  · subst h
    simp [diff]
  by_cases hxy : x = y
  · subst y
    simp [diff]
  by_cases vzero : v = 0
  · subst v
    simp [diff]
  let r := ‖h‖
  let d := dist x y
  let u := ‖v‖ ^ (1/4 : ℝ)
  have hr : 0 < r := norm_pos_iff.mpr hzero
  have hd : 0 < d := dist_pos.mpr hxy
  have hvp := norm_pos_iff.mpr vzero
  have hu : 0 < u := Real.rpow_pos_of_pos hvp _
  have hvu : ‖v‖ ≤ u := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hvp hv (show (1/4 : ℝ) ≤ 1 by norm_num))
  have hkd : ‖x-y‖ ≤ d := (dist_eq_norm x y).symm.le
  let p : Box E := fun a b c =>
    ((if b then x else y) + (if c then v else 0)) + (if a then h else 0)
  have hp : ∀ a b c, p a b c ∈ K := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp only [p, ite_true, Bool.false_eq_true,
      ite_false, add_zero] <;> assumption
  have da : ∀ b c, p true b c = p false b c + h := by intros; simp [p]
  have db : ∀ a c, p a true c = p a false c + (x-y) := by
    intros
    simp only [p, ite_true, Bool.false_eq_true, ite_false]
    abel
  have dc : ∀ a b, p a b true = p a b false + v := by
    intros
    simp only [p, ite_true, Bool.false_eq_true, ite_false, add_zero]
    abel
  have identify : ∀ w : E → Matrix2, mixed (fun a b c => w (p a b c)) =
      diff w (x+v) (y+v) h - diff w x y h := by
    intro w
    simp [mixed, p, diff]
  have hlim : Tendsto (fun n => ‖mixed (fun a b c => Y n (p a b c))‖)
      atTop (𝓝 ‖mixed (fun a b c => f (p a b c))‖) := by
    have de := fun b c => (hf _ (hp true b c)).sub (hf _ (hp false b c))
    have df := fun c => (de true c).sub (de false c)
    exact ((df true).sub (df false)).norm
  rw [← identify f]
  apply le_of_tendsto hlim
  have herr : Tendsto (fun n => M * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul M
  have small : ∀ w : ℝ, 0 < w → ∀ᶠ n in atTop, M * δ n ≤ w :=
    fun w hw => (herr.eventually (gt_mem_nhds hw)).mono (fun _ hlt => hlt.le)
  filter_upwards [small r hr, small d hd, small u hu,
    small (r*d) (mul_pos hr hd), small (r*u) (mul_pos hr hu),
    small (d*u) (mul_pos hd hu), small (r*d*u) (mul_pos (mul_pos hr hd) hu)]
    with n er ed eu erd eru edu erdu
  have approx : ∀ w W : E → Matrix2, reg w →
      (∀ z ∈ K, ‖W z - w z‖ ≤ M * δ n) →
      boxBound (L+8) r d u (fun a b c => W (p a b c)) := by
    intro w W hw hW
    refine allFaces hL (mul_nonneg hM.le (hδ n)) er ed eu erd eru edu erdu p hp
      (show ‖h‖ ≤ r from le_rfl) hkd hvu da db dc w W ⟨hw.1, hw.2.1⟩ ?_ hW
    rw [identify w]
    exact hw.2.2 x hx y hy h v hv hxh hyh hxv hyv hxvh hyvh
  have exactBox : ∀ w : E → Matrix2, reg w →
      boxBound (L+8) r d u (fun a b c => w (p a b c)) := by
    intro w hw
    apply approx w w hw
    intro z hz
    rw [sub_self, norm_zero]
    exact mul_nonneg hM.le (hδ n)
  let V := fun j z a => g j z a * U n z (s j a) * star (B z : Matrix2)
  let H := fun j z a => A j z a +
    g j z a * (speed j • (P n z (s j a) - R z (s j a))) * star (g j z a)
  have result := piece K t hstart hend ht B D F R A dg (δ n) (hδ n)
    (P n) (U n) (sol n) (err n)
  have atP := fun a b c => result.2 _ (hp a b c)
  have first : (fun a b c => V 0 (p a b c) 0) = (fun a b c => Q (p a b c)) := by
    funext a b c
    exact (atP a b c).2.1
  have last : (fun a b c => Y n (p a b c)) =
      (fun a b c => G N (p a b c) * V N (p a b c) 1) := by
    funext a b c
    exact (atP a b c).2.2.2
  rw [last]
  refine bound r d u hr.le hd.le hu.le
    (fun j a b c => V j (p a b c)) (fun j a b c => H j (p a b c))
    (fun j a b c => G j (p a b c)) ?_ ?_ ?_
  · intro j hj
    refine ⟨fun a b c => ((atP a b c).1 j hj).1, ?_,
      fun a b c => ((atP a b c).1 j hj).2, exactBox (G j) (hG j hj)⟩
    intro z hz
    exact approx (fun w => A j w z) (fun w => H j w z) (hA j hj z hz)
      (fun w hw => result.1 j hj w hw z hz)
  · have init := exactBox Q hQ
    rw [← first] at init
    exact init
  · intro j hj a b c
    exact (atP a b c).2.2.1 j hj

end KnotHolonomy.ProofExecution20261113.OriginalTrueCoreLimitsInTheMovingFramesInheritTheTranslatedRectangularEstimateOnEveryTimePiece
