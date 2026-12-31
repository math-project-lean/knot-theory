import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

open Set Filter NormedSpace
open scoped Topology Quaternion
set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section
namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrors

universe u v

private theorem almost_fit {K : Type u} {S : Type v} (r : K → S → ℝ) (f : ℝ) (hf : 0 < f)
    (hb : ∃ k d, 0 ≤ d ∧ ∀ s, r k s ≤ d) :
    ∃ k δ, 0 ≤ δ ∧ (∀ s, r k s ≤ δ) ∧
      ∀ j d, 0 ≤ d → (∀ s, r j s ≤ d) → δ ≤ d + f := by
  let D : Set ℝ := {d | 0 ≤ d ∧ ∃ k, ∀ s, r k s ≤ d}
  obtain ⟨k₀,d₀,hd₀,h₀⟩ := hb
  have hD : D.Nonempty := ⟨d₀,hd₀,k₀,h₀⟩
  have hL : BddBelow D := ⟨0,fun _ ha => ha.1⟩
  obtain ⟨δ,⟨hδ,k,hk⟩,hδ'⟩ :=
    exists_lt_of_csInf_lt hD (lt_add_of_pos_right (sInf D) hf)
  refine ⟨k,δ,hδ,hk,?_⟩
  intro j d hd hj
  linarith [csInf_le hL (show d ∈ D from ⟨hd,j,hj⟩)]

private theorem lower (t : ℝ) (b : ℍ) (hb : b.re = 0) : 1 ≤ ‖1 - t • b‖ := by
  let x : ℍ := 1 - t • b
  have h : x.re = 1 := by simp [x,hb]
  have hx : ‖x‖ * ‖x‖ =
      x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 :=
    (Quaternion.normSq_eq_norm_mul_self x).symm.trans (Quaternion.normSq_def' x)
  rw [h] at hx
  change 1 ≤ ‖x‖
  nlinarith [norm_nonneg x, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

private theorem normal (x y : ℍ) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 * ‖x - y‖ := by
  have hu : ‖NormedSpace.normalize y‖ = 1 := norm_normalize (norm_pos_iff.mp (by linarith))
  have he : ‖x‖ • (NormedSpace.normalize x - NormedSpace.normalize y) =
      (x - y) + (‖y‖ - ‖x‖) • NormedSpace.normalize y := by
    rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize]
    abel
  calc
    _ ≤ ‖‖x‖ • (NormedSpace.normalize x - NormedSpace.normalize y)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg x)]
      exact le_mul_of_one_le_left (norm_nonneg _) hx
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • NormedSpace.normalize y‖ := by rw [he]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • NormedSpace.normalize y‖ := norm_add_le _ _
    _ ≤ 2 * ‖x - y‖ := by
      rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_sub_comm]
      linarith [abs_norm_sub_norm_le x y]

private def turn (t : ℝ) (b : ℍ) : ℍ := NormedSpace.normalize (1 - t • b)

private theorem turn_unit (t : ℝ) (b : ℍ) (hb : b.re = 0) : ‖turn t b‖ = 1 :=
  norm_normalize (norm_pos_iff.mp (zero_lt_one.trans_le (lower t b hb)))

private theorem descent (t : ℝ) (ht : 0 < t) (r H a b : ℍ)
    (hr : ‖r‖ = 1) (hH : ‖H‖ = 1) (ha : a.re = 0) (hb : b.re = 0) :
    ‖turn t a * r - H * turn t b‖ ≤
      2 * (t * ‖t⁻¹ • (r - H) - (a * r - H * b)‖) := by
  let x := (1 - t • a) * r
  let y := H * (1 - t • b)
  have hx : ‖x‖ = ‖1 - t • a‖ := by simp [x,norm_mul,hr]
  have hy : ‖y‖ = ‖1 - t • b‖ := by simp [y,norm_mul,hH]
  have h₁ : turn t a * r = NormedSpace.normalize x := by
    rw [turn,NormedSpace.normalize,NormedSpace.normalize,hx,smul_mul_assoc]
  have h₂ : H * turn t b = NormedSpace.normalize y := by
    rw [turn,NormedSpace.normalize,NormedSpace.normalize,hy,mul_smul_comm]
  have he : x - y = t • (t⁻¹ • (r - H) - (a * r - H * b)) := by
    dsimp only [x,y]
    rw [sub_mul,one_mul,smul_mul_assoc,mul_sub,mul_one,mul_smul_comm,
      smul_sub,smul_inv_smul₀ ht.ne',smul_sub]
    abel
  rw [h₁,h₂]
  have h := normal x y ((lower t a ha).trans_eq hx.symm) ((lower t b hb).trans_eq hy.symm)
  rw [he,norm_smul,Real.norm_of_nonneg ht.le] at h
  exact h

private structure Atlas (P : Type u) (S : Type v) where
  x : S → P
  W : S → Set P
  cover : ∀ p, ∃ s, p ∈ W s
  L : S → P → ℍ ≃ₗᵢ[ℝ] ℍ
  T : P → P → P → Prop

namespace Atlas
variable {P : Type u} {S : Type v} (A : Atlas P S)

private def Valid (g : P → ℍ) : Prop :=
  (∀ p, ‖g p‖ = 1) ∧
  (∀ p q r, A.T p q r → g p * g q = g r)

private def Osc (g : P → ℍ) (ε : ℝ) : Prop :=
  ∀ s, ∀ p ∈ A.W s, ‖g p - A.L s p (g (A.x s))‖ ≤ ε

private def Parallel (g : P → ℍ) : Prop :=
  ∀ s, ∀ p ∈ A.W s, g p = A.L s p (g (A.x s))

private def Exact (g : P → ℍ) := A.Valid g ∧ A.Parallel g

private def Tangent (H R : P → ℍ) : Prop :=
  A.Parallel R ∧
  (∀ p, R p * star (H p) + H p * star (R p) = 0) ∧
  (∀ p q r, A.T p q r → R p * H q + H p * R q = R r)

/-- Derive this for the actual flat model by a single nearby smooth
    transition system, one flat relative primitive and parallel turns. -/
private def Removes (Adm : (P → ℍ) → Prop) : Prop :=
  ∀ H, A.Exact H →
    (∃ h, Adm h ∧ ∀ p, ‖h p - H p‖ < 1/2) →
    ∀ R, A.Tangent H R →
    ∃ a b : S → ℍ, (∀ s, (a s).re = 0) ∧ (∀ s, (b s).re = 0) ∧
      (∀ s, R (A.x s) = a s * H (A.x s) - H (A.x s) * b s) ∧
      ∀ G, A.Exact G → ∀ t : ℝ, ∃ G', A.Exact G' ∧
        ∀ s, G' (A.x s) = star (turn t (a s)) * G (A.x s) * turn t (b s)

private def Uniform (g : ℕ → P → ℍ) (H : P → ℍ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, ‖g n p - H p‖ < ε

private theorem pointwise {g : ℕ → P → ℍ} {H : P → ℍ} (h : Uniform g H) (p : P) :
    Tendsto (fun n => g n p) atTop (𝓝 (H p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact (dist_eq_norm _ _).trans_lt (hn p)

private theorem pin_to_point {h H : P → ℍ} {f : ℝ}
    (h₀ : A.Osc h f) (h₁ : A.Parallel H) {s : S} {p : P} (hp : p ∈ A.W s) :
    ‖h p - H p‖ ≤ f + ‖h (A.x s) - H (A.x s)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.L s p (h (A.x s))) _).trans ?_
  rw [h₁ s p hp, ← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (h₀ s p hp) le_rfl

private theorem at_pin {f : ℕ → ℝ} {g : ℕ → P → ℍ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ n, A.Osc (g n) (f n))
    (s : S) (p : P) (hp : p ∈ A.W s) (z : ℍ)
    (hz : Tendsto (fun n => g n (A.x s)) atTop (𝓝 z)) :
    Tendsto (fun n => g n p) atTop (𝓝 (A.L s p z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf.eventually (Iio_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hz (ε/2) (half_pos hε)] with n hn hz'
  change f n < ε/2 at hn
  rw [dist_eq_norm] at hz' ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.L s p (g n (A.x s))) _).trans_lt ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  linarith [hg n s p hp]

private theorem extract [Fintype S] (f : ℕ → ℝ) (g : ℕ → P → ℍ)
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ n, A.Osc (g n) (f n))
    (hb : ∀ n s, ‖g n (A.x s)‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (H : P → ℍ), StrictMono φ ∧ A.Parallel H ∧ Uniform (g ∘ φ) H := by
  let z : ℕ → S → ℍ := fun n s => g n (A.x s)
  let _ : ProperSpace (S → ℍ) := FiniteDimensional.proper ℝ _
  have hball : ∀ n, z n ∈ Metric.closedBall 0 1 := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hb n)
  obtain ⟨y,_,φ,hφ,hφy⟩ := (isCompact_closedBall (0 : S → ℍ) 1).tendsto_subseq hball
  have hf' : Tendsto (f ∘ φ) atTop (𝓝 0) := hf.comp hφ.tendsto_atTop
  have hg' : ∀ n, A.Osc ((g ∘ φ) n) ((f ∘ φ) n) := fun n => hg (φ n)
  have he (p : P) : ∃ q, Tendsto (fun n => g (φ n) p) atTop (𝓝 q) := by
    obtain ⟨s,hp⟩ := A.cover p
    exact ⟨_, A.at_pin hf' hg' s p hp (y s) (tendsto_pi_nhds.mp hφy s)⟩
  choose H hH using he
  have hpar : A.Parallel H := by
    intro s p hp
    exact tendsto_nhds_unique (hH p) (A.at_pin hf' hg' s p hp _ (hH (A.x s)))
  refine ⟨φ,H,hφ,hpar,?_⟩
  intro ε hε
  have hu : ∀ s, ∀ᶠ n in atTop, ‖g (φ n) (A.x s) - H (A.x s)‖ < ε/2 := by
    intro s
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp (hH (A.x s)) (ε/2) (half_pos hε)
  filter_upwards [hf'.eventually (Iio_mem_nhds (half_pos hε)),
    Filter.eventually_all.mpr hu] with n hn hn'
  intro p
  obtain ⟨s,hp⟩ := A.cover p
  change f (φ n) < ε/2 at hn
  exact (A.pin_to_point (hg (φ n)) hpar hp).trans_lt (by linarith [hn' s])

private theorem limit_valid {g : ℕ → P → ℍ} {H : P → ℍ}
    (hg : ∀ n, A.Valid (g n)) (hH : Uniform g H) : A.Valid H := by
  constructor
  · intro p
    exact tendsto_nhds_unique (pointwise hH p).norm
      (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => ((hg n).1 p).symm)
  · intro p q r h
    exact tendsto_nhds_unique ((pointwise hH p).mul (pointwise hH q))
      ((pointwise hH r).congr' <| Eventually.of_forall fun n => ((hg n).2 p q r h).symm)

private theorem unit_star (x : ℍ) (h : ‖x‖ = 1) : x * star x = 1 := by
  rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,h]
  simp

private def diff (g G : P → ℍ) (δ : ℝ) : P → ℍ := fun p => δ⁻¹ • (g p - G p)

private theorem diff_osc {g G : P → ℍ} {δ f : ℝ} (hd : 0 < δ)
    (hg : A.Osc g f) (hG : A.Parallel G) :
    A.Osc (diff g G δ) (f/δ) := by
  intro s p hp
  simp only [diff,map_smul,map_sub,← smul_sub]
  rw [hG s p hp,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hg s p hp) (by positivity)

private theorem diff_identity (g G : P → ℍ) (δ : ℝ) (hg : A.Valid g) (hG : A.Valid G) :
    let D := diff g G δ
    (∀ p, D p * star (g p) + G p * star (D p) = 0) ∧
    (∀ p q r, A.T p q r → D p * g q + G p * D q = D r) := by
  intro D
  constructor
  · intro p
    dsimp only [D,diff]
    rw [Quaternion.star_smul,star_sub,smul_mul_assoc,mul_smul_comm,
      ← smul_add,sub_mul,mul_sub,sub_add_sub_cancel,unit_star _ (hg.1 p),
      unit_star _ (hG.1 p),sub_self,smul_zero]
  · intro p q r h
    simp only [D,diff,smul_mul_assoc,mul_smul_comm,← smul_add,sub_mul,mul_sub,
      sub_add_sub_cancel,hg.2 p q r h,hG.2 p q r h]

private theorem limit_tangent {g G : ℕ → P → ℍ} {δ : ℕ → ℝ} {H R : P → ℍ}
    (hg : ∀ n, A.Valid (g n)) (hG : ∀ n, A.Valid (G n))
    (hH : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (H p)))
    (hH' : ∀ p, Tendsto (fun n => G n p) atTop (𝓝 (H p)))
    (hR : Uniform (fun n => diff (g n) (G n) (δ n)) R)
    (hpar : A.Parallel R) : A.Tangent H R := by
  have h := fun n => A.diff_identity (g n) (G n) (δ n) (hg n) (hG n)
  refine ⟨hpar,?_,?_⟩
  · intro p
    have u := ((pointwise hR p).mul (hH p).star).add ((hH' p).mul (pointwise hR p).star)
    exact tendsto_nhds_unique u (tendsto_const_nhds.congr' <|
      Eventually.of_forall fun n => ((h n).1 p).symm)
  · intro p q r hT
    have u := ((pointwise hR p).mul (hH q)).add ((hH' p).mul (pointwise hR q))
    exact tendsto_nhds_unique u ((pointwise hR r).congr' <|
      Eventually.of_forall fun n => ((h n).2 p q r hT).symm)

private theorem fit (H : P → ℍ) (he : A.Exact H) (g : P → ℍ)
    (hg : A.Valid g) (f : ℝ) (hf : 0 < f) :
    ∃ (G : P → ℍ) (δ : ℝ), A.Exact G ∧ 0 ≤ δ ∧
      (∀ s, ‖g (A.x s) - G (A.x s)‖ ≤ δ) ∧
      ∀ F, A.Exact F → ∀ d, 0 ≤ d →
        (∀ s, ‖g (A.x s) - F (A.x s)‖ ≤ d) → δ ≤ d + f := by
  let cost := fun (F : {F : P → ℍ // A.Exact F}) s => ‖g (A.x s) - F.val (A.x s)‖
  have h : ∀ s, cost ⟨H,he⟩ s ≤ 2 := by
    intro s
    refine (norm_sub_le _ _).trans ?_
    change ‖g (A.x s)‖ + ‖H (A.x s)‖ ≤ 2
    rw [hg.1,he.1.1]
    norm_num
  obtain ⟨G,δ,hδ,hG,hmin⟩ := almost_fit cost f hf ⟨⟨H,he⟩,2,by norm_num,h⟩
  exact ⟨G.val,δ,G.property,hδ,hG,fun F hF => hmin ⟨F,hF⟩⟩

private theorem residual_must_drop [Fintype S]
    {g G : ℕ → P → ℍ} {δ : ℕ → ℝ} {H R : P → ℍ}
    (hg : ∀ n, A.Valid (g n)) (hG : ∀ n, A.Exact (G n))
    (hδ : ∀ n, 0 < δ n)
    (hH : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (H p)))
    (hH' : ∀ p, Tendsto (fun n => G n p) atTop (𝓝 (H p)))
    (hR : Uniform (fun n => diff (g n) (G n) (δ n)) R)
    (a b : S → ℍ) (ha : ∀ s, (a s).re = 0) (hb : ∀ s, (b s).re = 0)
    (hr : ∀ s, R (A.x s) = a s * H (A.x s) - H (A.x s) * b s)
    (hadm : ∀ F, A.Exact F → ∀ t : ℝ, ∃ F', A.Exact F' ∧
       ∀ s, F' (A.x s) = star (turn t (a s)) * F (A.x s) * turn t (b s)) :
    ∃ n F, A.Exact F ∧ ∀ s, ‖g n (A.x s) - F (A.x s)‖ ≤ δ n / 2 := by
  have hclose : ∀ s, ∀ᶠ n in atTop,
      ‖diff (g n) (G n) (δ n) (A.x s) -
        (a s * g n (A.x s) - G n (A.x s) * b s)‖ < 1 / 4 := by
    intro s
    have hh := pointwise hR (A.x s)
    rw [hr] at hh
    have hj : Tendsto (fun n => a s * g n (A.x s) - G n (A.x s) * b s) atTop
        (𝓝 (a s * H (A.x s) - H (A.x s) * b s)) :=
      (tendsto_const_nhds.mul (hH _)).sub ((hH' _).mul tendsto_const_nhds)
    have h := (hh.sub hj).norm
    rw [sub_self,norm_zero] at h
    exact h.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr hclose).exists
  obtain ⟨F,hF,hfit⟩ := hadm _ (hG n) (δ n)
  refine ⟨n,F,hF,?_⟩
  intro s
  let k := turn (δ n) (a s)
  have hk : ‖k‖ = 1 := turn_unit _ _ (ha s)
  have hmul : k * F (A.x s) = G n (A.x s) * turn (δ n) (b s) := by
    rw [hfit]
    change k * (star k * _ * _) = _
    rw [← mul_assoc,← mul_assoc,unit_star _ hk,one_mul]
  have eq : ‖g n (A.x s) - F (A.x s)‖ =
      ‖k * g n (A.x s) - G n (A.x s) * turn (δ n) (b s)‖ := by
    rw [← hmul, ← mul_sub,norm_mul,hk,one_mul]
  rw [eq]
  refine (descent _ (hδ n) _ _ _ _ ((hg n).1 _) ((hG n).1.1 _) (ha s) (hb s)).trans ?_
  have hh := mul_lt_mul_of_pos_left (hn s) (hδ n)
  dsimp only [diff] at hh
  linarith

private theorem gap_impossible [Fintype S] (Adm : (P → ℍ) → Prop)
    (hr : A.Removes Adm) (g : ℕ → P → ℍ) (f : ℕ → ℝ)
    (ha : ∀ n, Adm (g n)) (hg : ∀ n, A.Valid (g n)) (hf : ∀ n, 0 < f n)
    (ht : Tendsto f atTop (𝓝 0)) (ho : ∀ n, A.Osc (g n) (f n))
    (H : P → ℍ) (he : A.Exact H) (hu : Uniform g H)
    (hbad : ∀ (n : ℕ) F, A.Exact F → ∃ p, ((n : ℝ) + 6) * f n < ‖g n p - F p‖) :
    False := by
  choose G δ hG hδ hb hmin using fun n => A.fit H he (g n) (hg n) (f n) (hf n)
  have hdist (n : ℕ) (p : P) : ‖g n p - G n p‖ ≤ f n + δ n := by
    obtain ⟨s,hp⟩ := A.cover p
    exact (A.pin_to_point (ho n) (hG n).2 hp).trans (add_le_add le_rfl (hb n s))
  have hlarge (n : ℕ) : ((n : ℝ) + 5) * f n < δ n := by
    obtain ⟨p,hp⟩ := hbad n _ (hG n)
    linarith [hdist n p]
  have hd (n : ℕ) : 0 < δ n :=
    (mul_pos (by positivity : 0 < (n : ℝ) + 5) (hf n)).trans (hlarge n)
  have hratio : Tendsto (fun n => f n / δ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => div_nonneg (hf n).le (hd n).le) ?_
    intro n
    apply (div_le_div_iff₀ (hd n) (by positivity)).mpr
    linarith [hlarge n,hf n]
  have hδt : Tendsto δ atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε),ht.eventually (Iio_mem_nhds (half_pos hε))]
      with n hn hf'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hδ n)]
    exact (hmin n H he (ε/2) (half_pos hε).le (fun s => (hn (A.x s)).le)).trans_lt
      (by change f n < ε/2 at hf'; linarith)
  have hGt (p : P) : Tendsto (fun n => G n p) atTop (𝓝 (H p)) := by
    have htt := ht.add hδt
    rw [zero_add] at htt
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε),htt.eventually (Iio_mem_nhds (half_pos hε))]
      with n hn hb'
    change f n + δ n < ε/2 at hb'
    rw [dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g n p) _).trans_lt ?_
    rw [norm_sub_rev (G n p)]
    linarith [hn p,hdist n p]
  let D := fun n => diff (g n) (G n) (δ n)
  have hbo (n : ℕ) (s : S) : ‖D n (A.x s)‖ ≤ 1 := by
    dsimp only [D,diff]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hd n).le)]
    exact (mul_le_mul_of_nonneg_left (hb n s) (inv_nonneg.mpr (hd n).le)).trans_eq
      (inv_mul_cancel₀ (hd n).ne')
  obtain ⟨φ,R,hφ,hpar,hR⟩ := A.extract _ D hratio
    (fun n => A.diff_osc (hd n) (ho n) (hG n).2) hbo
  have h₁ (p : P) : Tendsto (fun n => g (φ n) p) atTop (𝓝 (H p)) :=
    (pointwise hu p).comp hφ.tendsto_atTop
  have h₂ (p : P) : Tendsto (fun n => G (φ n) p) atTop (𝓝 (H p)) :=
    (hGt p).comp hφ.tendsto_atTop
  have hR' : A.Tangent H R := A.limit_tangent (g := g ∘ φ) (G := G ∘ φ) (δ := δ ∘ φ)
    (fun n => hg (φ n)) (fun n => (hG (φ n)).1) h₁ h₂ hR hpar
  obtain ⟨j,hj⟩ := (hu (1/2) (by norm_num)).exists
  obtain ⟨a,b,ha',hb',hpin,hnew⟩ := hr H he ⟨g j,ha j,hj⟩ R hR'
  obtain ⟨n,F,hF,hdrop⟩ := A.residual_must_drop
    (g := g ∘ φ) (G := G ∘ φ) (δ := δ ∘ φ)
    (fun n => hg (φ n)) (fun n => hG (φ n)) (fun n => hd (φ n))
    h₁ h₂ hR a b ha' hb' hpin hnew
  have hcontra := hmin (φ n) F hF (δ (φ n)/2) (half_pos (hd _)).le hdrop
  have hn : 0 ≤ (φ n : ℝ) * f (φ n) :=
    mul_nonneg (by positivity) (hf _).le
  linarith [hlarge (φ n),hf (φ n)]

private theorem stable [Fintype S] (Adm : (P → ℍ) → Prop)
    (hv : ∀ h, Adm h → A.Valid h) (hr : A.Removes Adm) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → A.Osc h f →
    ∃ H, A.Exact H ∧ ∀ p, ‖h p - H p‖ ≤ C * f := by
  by_contra hno
  push Not at hno
  choose g ha f hf hb ho hbad using fun n : ℕ =>
    hno (1 / ((n : ℝ) + 1)) ((n : ℝ) + 6) (by positivity) (by positivity)
  have ht : Tendsto f atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hf n).le)
    (fun n => (hb n).le)
  have hg (n : ℕ) : A.Valid (g n) := hv _ (ha n)
  obtain ⟨φ,H,hφ,hpar,hU⟩ := A.extract f g ht ho (fun n s => ((hg n).1 (A.x s)).le)
  have hu : A.Exact H := ⟨A.limit_valid (g := g ∘ φ) (fun n => hg (φ n)) hU,hpar⟩
  apply A.gap_impossible Adm hr (g ∘ φ) (f ∘ φ) (fun n => ha (φ n)) (fun n => hg (φ n))
    (fun n => hf (φ n)) (ht.comp hφ.tendsto_atTop) (fun n => ho (φ n)) H hu hU
  intro n F hF
  obtain ⟨p,hp⟩ := hbad (φ n) F hF
  refine ⟨p,lt_of_le_of_lt ?_ hp⟩
  apply mul_le_mul_of_nonneg_right _ (hf (φ n)).le
  have h : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
  linarith

end Atlas

theorem the_same_finite_pins_control_all_transition_errors :
    ∀ {P : Type u} {S : Type v} [Fintype S] (x : S → P) (W : S → Set P),
    (∀ p, ∃ s, p ∈ W s) →
    ∀ (L : S → P → ℍ ≃ₗᵢ[ℝ] ℍ) (T : P → P → P → Prop) (Adm : (P → ℍ) → Prop),
    let validOn := fun g : P → ℍ =>
      (∀ p, ‖g p‖ = 1) ∧ (∀ p q r, T p q r → g p * g q = g r)
    let oscOn := fun (g : P → ℍ) (ε : ℝ) =>
      ∀ s, ∀ p ∈ W s, ‖g p - L s p (g (x s))‖ ≤ ε
    let parallelOn := fun g : P → ℍ =>
      ∀ s, ∀ p ∈ W s, g p = L s p (g (x s))
    let exactOn := fun g : P → ℍ => validOn g ∧ parallelOn g
    let tangentOn := fun H R : P → ℍ =>
      parallelOn R ∧ (∀ p, R p * star (H p) + H p * star (R p) = 0) ∧
      (∀ p q r, T p q r → R p * H q + H p * R q = R r)
    let turn := fun (t : ℝ) (b : ℍ) => NormedSpace.normalize (1 - t • b)
    let removesOn :=
      ∀ H, exactOn H → (∃ h, Adm h ∧ ∀ p, ‖h p - H p‖ < 1/2) →
      ∀ R, tangentOn H R →
      ∃ a b : S → ℍ, (∀ s, (a s).re = 0) ∧ (∀ s, (b s).re = 0) ∧
        (∀ s, R (x s) = a s * H (x s) - H (x s) * b s) ∧
        ∀ G, exactOn G → ∀ t : ℝ, ∃ G', exactOn G' ∧
          ∀ s, G' (x s) = star (turn t (a s)) * G (x s) * turn t (b s)
    (∀ h, Adm h → validOn h) → removesOn →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → oscOn h f →
    ∃ H, exactOn H ∧ ∀ p, ‖h p - H p‖ ≤ C * f := by
  intro P S inst x W cover L T Adm validOn oscOn parallelOn exactOn tangentOn turn removesOn hv hr
  let A : Atlas P S := ⟨x,W,cover,L,T⟩
  exact A.stable Adm hv hr

private theorem checkedExpected :
  ∀ {P : Type u} {S : Type v} [Fintype S] (x : S → P) (W : S → Set P),
    (∀ p, ∃ s, p ∈ W s) →
    ∀ (L : S → P → ℍ ≃ₗᵢ[ℝ] ℍ) (T : P → P → P → Prop) (Adm : (P → ℍ) → Prop),
    let validOn := fun g : P → ℍ =>
      (∀ p, ‖g p‖ = 1) ∧ (∀ p q r, T p q r → g p * g q = g r)
    let oscOn := fun (g : P → ℍ) (ε : ℝ) =>
      ∀ s, ∀ p ∈ W s, ‖g p - L s p (g (x s))‖ ≤ ε
    let parallelOn := fun g : P → ℍ =>
      ∀ s, ∀ p ∈ W s, g p = L s p (g (x s))
    let exactOn := fun g : P → ℍ => validOn g ∧ parallelOn g
    let tangentOn := fun H R : P → ℍ =>
      parallelOn R ∧ (∀ p, R p * star (H p) + H p * star (R p) = 0) ∧
      (∀ p q r, T p q r → R p * H q + H p * R q = R r)
    let turn := fun (t : ℝ) (b : ℍ) => NormedSpace.normalize (1 - t • b)
    let removesOn :=
      ∀ H, exactOn H → (∃ h, Adm h ∧ ∀ p, ‖h p - H p‖ < 1/2) →
      ∀ R, tangentOn H R →
      ∃ a b : S → ℍ, (∀ s, (a s).re = 0) ∧ (∀ s, (b s).re = 0) ∧
        (∀ s, R (x s) = a s * H (x s) - H (x s) * b s) ∧
        ∀ G, exactOn G → ∀ t : ℝ, ∃ G', exactOn G' ∧
          ∀ s, G' (x s) = star (turn t (a s)) * G (x s) * turn t (b s)
    (∀ h, Adm h → validOn h) → removesOn →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → oscOn h f →
    ∃ H, exactOn H ∧ ∀ p, ‖h p - H p‖ ≤ C * f := the_same_finite_pins_control_all_transition_errors.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrors
