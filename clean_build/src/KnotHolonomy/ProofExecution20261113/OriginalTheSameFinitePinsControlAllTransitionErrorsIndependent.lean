import KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrors

open Set Filter NormedSpace
open scoped Topology Quaternion
set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section
namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrorsIndependent

universe u v w

private theorem lower (t : ℝ) (b : ℍ) (hb : b.re = 0) : 1 ≤ ‖1 - t • b‖ := by
  let x : ℍ := 1 - t • b
  have h : x.re = 1 := by simp [x,hb]
  have hx : ‖x‖ * ‖x‖ =
      x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 :=
    (Quaternion.normSq_eq_norm_mul_self x).symm.trans (Quaternion.normSq_def' x)
  rw [h] at hx
  change 1 ≤ ‖x‖
  nlinarith [norm_nonneg x, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

private def turn (t : ℝ) (b : ℍ) : ℍ := NormedSpace.normalize (1 - t • b)

private theorem turn_unit (t : ℝ) (b : ℍ) (hb : b.re = 0) : ‖turn t b‖ = 1 :=
  norm_normalize (norm_pos_iff.mp (zero_lt_one.trans_le (lower t b hb)))

private def spin (a v : ℍ) := a * v * star a

private theorem unitarity {a : ℍ} (ha : ‖a‖ = 1) : star a * a = 1 ∧ a * star a = 1 := by
  rw [Quaternion.self_mul_star,Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self,ha]
  simp

private theorem spin_norm {a : ℍ} (ha : ‖a‖ = 1) (v : ℍ) : ‖spin a v‖ = ‖v‖ := by
  simp [spin,norm_mul,ha]

private theorem spin_star (a v : ℍ) : star (spin a v) = spin a (star v) := by
  simp only [spin,star_mul,star_star,mul_assoc]

private theorem spin_turn {a : ℍ} (ha : ‖a‖ = 1) (v : ℍ) (t : ℝ) :
    turn t (spin a v) = spin a (turn t v) := by
  have h : 1 - t • spin a v = spin a (1 - t • v) := by
    rw [spin,spin,mul_sub,mul_one,sub_mul,(unitarity ha).2,mul_smul_comm,smul_mul_assoc]
  rw [turn,turn,h,NormedSpace.normalize,NormedSpace.normalize,spin_norm ha]
  dsimp only [spin]
  rw [mul_smul_comm,smul_mul_assoc]

private theorem turn_transport (a b k l g : ℍ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    star (spin a k) * (a * g * star b) * spin b l = a * (star k * g * l) * star b := by
  rw [spin_star]
  calc
    _ = a * star k * (star a * a) * g * (star b * b) * l * star b := by
      simp only [spin,mul_assoc]
    _ = _ := by simp only [(unitarity ha).1,(unitarity hb).1,mul_one,mul_assoc]

theorem stable_from_closed :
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
    ∀ {V : Type w} (src dst : P → V),
    (∀ p q r, T p q r → src p = src r ∧ dst p = src q ∧ dst q = dst r) →
    ∀ a b : S → P → ℍ,
    (∀ s p, p ∈ W s → ‖a s p‖ = 1) →
    (∀ s p, p ∈ W s → ‖b s p‖ = 1) →
    (∀ s p, p ∈ W s → ∀ z, L s p z = a s p * z * star (b s p)) →
    let rotate := fun c v : ℍ => c * v * star c
    let closed := fun H X : P → ℍ =>
      (∀ p, (X p).re = 0) ∧
      (∀ p q r, T p q r → X p + rotate (H p) (X q) = X r) ∧
      (∀ s p, p ∈ W s → X p = rotate (a s p) (X (x s)))
    let primitive := fun (H X : P → ℍ) (z : V → ℍ) =>
      (∀ v, (z v).re = 0) ∧
      (∀ p, z (src p) - rotate (H p) (z (dst p)) = X p) ∧
      (∀ s p, p ∈ W s →
        z (src p) = rotate (a s p) (z (src (x s))) ∧
        z (dst p) = rotate (b s p) (z (dst (x s))))
    (∀ h, Adm h → validOn h) →
    (∀ H, exactOn H → (∃ h, Adm h ∧ ∀ p, ‖h p - H p‖ < 1/2) →
      ∀ X, closed H X → ∃ z, primitive H X z) →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → oscOn h f →
    ∃ H, exactOn H ∧ ∀ p, ‖h p - H p‖ ≤ C * f ∧ ‖h p - H p‖ < 1/2 := by
  intro P S inst x W cover L T Adm validOn oscOn parallelOn exactOn
    V src dst triple a b ha hb read rotate closed primitive hv solve
  have stability : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → oscOn h f →
      ∃ H, exactOn H ∧ ∀ p, ‖h p - H p‖ ≤ C * f := by
    apply KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrors.the_same_finite_pins_control_all_transition_errors x W cover L T Adm hv
    intro H hH hclose R hR
    have hc : closed H (fun p => R p * star (H p)) := by
      dsimp only [closed,rotate]
      refine ⟨?_,?_,?_⟩
      · intro p
        have he : R p * star (H p) + star (R p * star (H p)) = 0 := by
          rw [star_mul,star_star]
          exact hR.2.1 p
        have h := congrArg (fun q : ℍ => q.re) he
        simp only [Quaternion.re_add,Quaternion.re_star,Quaternion.re_zero] at h
        linarith
      · intro p q r h
        rw [← hR.2.2 p q r h,← hH.1.2 p q r h,star_mul,add_mul]
        calc
          _ = R p * (H q * star (H q)) * star (H p) +
                spin (H p) (R q * star (H q)) := by rw [(unitarity (hH.1.1 q)).2,mul_one,spin]
          _ = _ := by simp only [spin,mul_assoc]
      · intro s p hp
        rw [hR.1 s p hp,hH.2 s p hp,read s p hp,read s p hp]
        calc
          _ = a s p * R (x s) * (star (b s p) * b s p) *
                star (H (x s)) * star (a s p) := by
            simp only [star_mul,star_star,mul_assoc]
          _ = _ := by simp only [(unitarity (hb s p hp)).1,mul_one,mul_assoc]

    obtain ⟨z,hz⟩ := solve H hH hclose _ hc
    have hpure : ∀ v, (z v).re = 0 := hz.1
    have hdiff (p : P) : R p = z (src p) * H p - H p * z (dst p) := by
      have ht : z (src p) - spin (H p) (z (dst p)) = R p * star (H p) := hz.2.1 p
      have h := congrArg (fun q : ℍ => q * H p) ht
      rw [sub_mul,spin,mul_assoc (H p * z (dst p)) (star (H p)),
        mul_assoc (R p) (star (H p)),(unitarity (hH.1.1 p)).1,mul_one,mul_one] at h
      exact h.symm
    refine ⟨fun s => z (src (x s)), fun s => z (dst (x s)),
      fun _ => hpure _, fun _ => hpure _, fun s => hdiff (x s), ?_⟩
    intro G hG t
    let k := fun v => turn t (z v)
    have hk (v : V) : ‖k v‖ = 1 := turn_unit _ _ (hpure v)
    refine ⟨fun p => star (k (src p)) * G p * k (dst p), ?_, fun _ => rfl⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p
      simp only [norm_mul,norm_star,hG.1.1,hk,one_mul]
    · intro p q r h
      obtain ⟨hi,hj,hl⟩ := triple p q r h
      change (star (k (src p)) * G p * k (dst p)) *
        (star (k (src q)) * G q * k (dst q)) =
        star (k (src r)) * G r * k (dst r)
      rw [hi,hj,hl]
      calc
        _ = star (k (src r)) * (G p * (k (src q) * star (k (src q))) * G q) *
              k (dst r) := by simp only [mul_assoc]
        _ = _ := by rw [(unitarity (hk _)).2,mul_one,hG.1.2 p q r h]
    · intro s p hp
      have hi : z (src p) = spin (a s p) (z (src (x s))) := (hz.2.2 s p hp).1
      have hj : z (dst p) = spin (b s p) (z (dst (x s))) := (hz.2.2 s p hp).2
      dsimp only [k]
      rw [hi,hj,spin_turn (ha s p hp),spin_turn (hb s p hp),hG.2 s p hp,
        read s p hp,read s p hp]
      exact turn_transport _ _ _ _ _ (ha s p hp) (hb s p hp)

  obtain ⟨ε,C,hε,hC,hs⟩ := stability
  refine ⟨min ε (1/(2*C)), C, lt_min hε (by positivity), hC, ?_⟩
  intro h hh f hf hf' ho
  obtain ⟨H,hH,hbound⟩ := hs h hh f hf (lt_min_iff.mp hf').1 ho
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (lt_min_iff.mp hf').2
  exact ⟨H,hH,fun p => ⟨hbound p,(hbound p).trans_lt (by linarith)⟩⟩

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
    ∀ {V : Type w} (src dst : P → V),
    (∀ p q r, T p q r → src p = src r ∧ dst p = src q ∧ dst q = dst r) →
    ∀ a b : S → P → ℍ,
    (∀ s p, p ∈ W s → ‖a s p‖ = 1) →
    (∀ s p, p ∈ W s → ‖b s p‖ = 1) →
    (∀ s p, p ∈ W s → ∀ z, L s p z = a s p * z * star (b s p)) →
    let rotate := fun c v : ℍ => c * v * star c
    let closed := fun H X : P → ℍ =>
      (∀ p, (X p).re = 0) ∧
      (∀ p q r, T p q r → X p + rotate (H p) (X q) = X r) ∧
      (∀ s p, p ∈ W s → X p = rotate (a s p) (X (x s)))
    let primitive := fun (H X : P → ℍ) (z : V → ℍ) =>
      (∀ v, (z v).re = 0) ∧
      (∀ p, z (src p) - rotate (H p) (z (dst p)) = X p) ∧
      (∀ s p, p ∈ W s →
        z (src p) = rotate (a s p) (z (src (x s))) ∧
        z (dst p) = rotate (b s p) (z (dst (x s))))
    (∀ h, Adm h → validOn h) →
    (∀ H, exactOn H → (∃ h, Adm h ∧ ∀ p, ‖h p - H p‖ < 1/2) →
      ∀ X, closed H X → ∃ z, primitive H X z) →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ h, Adm h → ∀ f : ℝ, 0 < f → f < ε → oscOn h f →
    ∃ H, exactOn H ∧ ∀ p, ‖h p - H p‖ ≤ C * f ∧ ‖h p - H p‖ < 1/2 := stable_from_closed.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePinsControlAllTransitionErrorsIndependent
