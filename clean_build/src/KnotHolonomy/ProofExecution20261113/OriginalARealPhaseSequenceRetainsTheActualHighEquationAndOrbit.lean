import KnotHolonomy.ProofExecution20261113.OriginalCenteredCartanExponentialsSupplyCauchyRepresentatives
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalTheFullZeroGaugeOrbitSuppliesBothHighSequences

noncomputable section
open Set Filter _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalTheFullZeroGaugeOrbitSuppliesBothHighSequences
open KnotHolonomy.ProofExecution20261113.OriginalCenteredCartanExponentialsSupplyCauchyRepresentatives
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 46000000

namespace KnotHolonomy.ProofExecution20261113.OriginalARealPhaseSequenceRetainsTheActualHighEquationAndOrbit

universe u v w z yu ku

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {U : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type z}

omit [CompleteSpace E] in
private theorem actual_rotations (incl : E → X) (R : X → X → Prop)
    (P J : E →L[ℝ] E) (ρ : ℂ → E →L[ℝ] E)
    (he : ∀ w : ℂ, ‖w‖ = 1 → ∀ x, R (incl x) (incl (ρ w x)))
    (hr : ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) :
    ∀ s : ℝ, ∀ x, R (incl x) (incl
      ((ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) x)) := by
  intro s x
  let w := Complex.exp ((s:ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I s
  have hsq : w*w = Complex.exp (((2*s : ℝ) : ℂ) * Complex.I) := by
    unfold w
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,← two_mul]
  have hr₀ := hr w hw x
  rw [hsq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hr₀
  have h :
      (ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) x =
        ρ w x := by
    rw [hr₀]
    change x + (Real.cos (2*s)-1) • P x + Real.sin (2*s) • J x = _
    rw [sub_smul,one_smul]
    abel
  rw [h]
  exact he w hw x

omit [CompleteSpace E] in
private theorem dense_cauchy (D : (U × ℝ) →L[ℝ] E →L[ℝ] E)
    (A : U →L[ℝ] U) (Y : (U × ℝ) →L[ℝ] F)
    (z : ℕ → U × ℝ) (hz : ∀ n, A (z n).1 = 0)
    (hy : CauchySeq (fun n => Y (z n)))
    (x : E) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ p : U × ℝ, A p.1 = 0 → ‖D p x‖ ≤ K * ‖Y p‖) :
    CauchySeq (fun n => D (z n) x) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have hpos : 0 < K + 1 := by positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy (ε / (K+1)) (div_pos hε hpos)
  refine ⟨N,?_⟩
  intro i hi j hj
  have h0 : A (z i - z j).1 = 0 := by
    change A ((z i).1 - (z j).1) = 0
    rw [map_sub,hz,hz,sub_self]
  have he := h (z i - z j) h0
  rw [map_sub,map_sub,_root_.sub_apply] at he
  have hd : dist (Y (z i)) (Y (z j)) < ε / (K+1) := hN i hi j hj
  rw [dist_eq_norm] at hd
  rw [dist_eq_norm]
  refine he.trans_lt ?_
  calc
    _ ≤ ‖Y (z i) - Y (z j)‖ * (K+1) := by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ hpos).mp hd

private theorem phase_sequence
    (incl : E → X) (R : X → X → Prop) (htrans : ∀ x y z, R x y → R y z → R x z)
    (P J A : E →L[ℝ] E) (A₀ : U →L[ℝ] U)
    (ρ : ℂ → E →L[ℝ] E)
    (hρ : ∀ w : ℂ, ‖w‖ = 1 → ∀ x, R (incl x) (incl (ρ w x)))
    (hr : ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x)
    (hP : ∀ v, P (P v) = P v)
    (hJP : ∀ v, J (P v) = J v) (hJJ : ∀ v, J (J v) = -P v)
    (hA : ∀ v, A v = (-2:ℝ) • J v)
    (ι : E →L[ℝ] F) (dA : (U × ℝ) →L[ℝ] E) (G : E →L[ℝ] (U × ℝ))
    (L : (U × ℝ) →L[ℝ] E →L[ℝ] E)
    (H : (U × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ))
    (hG : ∀ x, P x = 0 → A₀ (G x).1 = 0 ∧ P (dA (G x)) = 0)
    (hH : ∀ z p, H z p = (L z p.1 - p.2 • dA z, 0))
    (he : ∀ x z, R (incl x) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1)))
    (b : (U × ℝ) →L[ℝ] ℝ) (B : ℝ) (S₀ : Set E)
    (hB : 0 ≤ B) (hS : Dense S₀)
    (hrow : ∀ z : U × ℝ, A₀ z.1 = 0 →
        (∀ x, A x = 0 → L z x = 0) ∧ Commute A (L z) ∧
        (∀ w : U × ℝ, A₀ w.1 = 0 → Commute (L z) (L w)) ∧
        ∀ v : E, |⟪v,(L + b.smulRight A) z v⟫_ℝ| ≤ B * ‖ι (dA z)‖ * ‖v‖^2)
    (hden : ∀ v ∈ S₀, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : U × ℝ, A₀ z.1 = 0 → ‖(L + b.smulRight A) z v‖ ≤ M * ‖ι (dA z)‖)
    (r : ℕ → E) :
    let u := fun n => P (r n)
    let h := fun n => r n - u n
    CauchySeq u →
    CauchySeq (fun n => h n - dA (G (h n))) →
    CauchySeq (fun n => ι (dA (G (h n)))) →
    ∃ a : ℕ → E, (∀ n, R (incl (r n)) (incl (a n))) ∧ CauchySeq a := by
  intro u h hu hh hy
  let z n := G (h n)
  let Y n := dA (z n)
  let D := L + b.smulRight A
  have hp (n : ℕ) : P (h n) = 0 := by
    change P (r n - P (r n)) = 0
    rw [map_sub,hP,sub_self]
  have hz (n : ℕ) : A₀ (z n).1 = 0 := (hG _ (hp n)).1
  have hY (n : ℕ) : P (Y n) = 0 := (hG _ (hp n)).2
  have hrow' (n : ℕ) := hrow (z n) (hz n)
  have hJ (v : E) (hv : P v = 0) : J v = 0 := by
    rw [← hJP v,hv,map_zero]
  have hzero (v : E) (hv : P v = 0) : A v = 0 := by
    rw [hA,hJ v hv,smul_zero]
  have hc (n : ℕ) : Commute J (L (z n)) := by
    show J * L (z n) = L (z n) * J
    apply ContinuousLinearMap.ext
    intro v
    have h' := congrArg (fun f : E →L[ℝ] E => f v) (hrow' n).2.1.eq
    change A (L (z n) v) = L (z n) (A v) at h'
    rw [hA,hA,map_smul] at h'
    exact smul_right_injective E (by norm_num : (-2:ℝ) ≠ 0) h'
  have hD (n : ℕ) : L (z n) - b (z n) • ((2:ℝ) • J) = D (z n) := by
    apply ContinuousLinearMap.ext
    intro v
    change L (z n) v - b (z n) • (2:ℝ) • J v = L (z n) v + b (z n) • A v
    rw [hA,neg_smul,smul_neg,sub_eq_add_neg]
  obtain ⟨M,hM⟩ := hy.norm_bddAbove
  have hEn (n : ℕ) (v : E) : ⟪v,(L (z n) - b (z n) • ((2:ℝ) • J)) v⟫_ℝ ≤
      B * M * ‖v‖^2 := by
    rw [hD]
    exact (le_abs_self _).trans (((hrow' n).2.2.2 v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hM (mem_range_self n)) hB) (sq_nonneg _)))
  have hDs (v : E) (hv : v ∈ S₀) :
      CauchySeq fun n => (L (z n) - b (z n) • ((2:ℝ) • J)) v := by
    simp_rw [hD]
    obtain ⟨K,hK,hv⟩ := hden v hv
    exact dense_cauchy D A₀ (ι.comp dA) z hz hy v K hK hv
  obtain ⟨ha,hlim⟩ := original_centered_cartan_exponentials_supply_cauchy_representatives
    incl R P J (fun n => H (z n)) (fun n => L (z n)) h Y u
    (fun n => b (z n)) (B * M) S₀ htrans (fun n => hH (z n))
    (fun n => (hrow' n).1 _ (hzero _ (hp n))) (fun n => (hrow' n).1 _ (hzero _ (hY n)))
    hc (fun n => hJ _ (by rw [map_sub,hp,hY,sub_self])) hJP hJJ
    (fun n v => he v (z n)) (actual_rotations incl R P J ρ hρ hr)
    (fun i j => (hrow' i).2.2.1 _ (hz j)) hEn hS hDs hu hh
  refine ⟨_,?_,hlim⟩
  intro n
  have h₀ : h n + u n = r n := sub_add_cancel _ _
  simpa only [h₀] using ha n

end

theorem high_representatives :
    ∀ {E : Type u} {U : Type v} {F : Type w} {X : Type z} {V : Type yu} {Y : Type ku}
    {Ω : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (incl : E → Ω)
    (R : Ω → Ω → Prop),
    (∀ x y z, R x y → R y z → R x z) →
    ∀ (j : U →L[ℝ] X)
    (ι : E →L[ℝ] F)
    (P J A : E →L[ℝ] E)
    (A₀ : U →L[ℝ] U)
    (Γ : E →L[ℝ] V)
    (ρ : ℂ → E →L[ℝ] E),
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, R (incl x) (incl (ρ w x))) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ (w₀ : ℂ),
    (‖w₀‖ = 1) →
    (P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - (ρ w₀).comp (ρ w₀))) →
    (∀ v, P (P v) = P v) →
    (∀ v, J (P v) = J v) →
    (∀ v, J (J v) = -P v) →
    (∀ v, A v = (-2:ℝ) • J v) →
    ∀ (dA : (U × ℝ) →L[ℝ] E)
    (G : E →L[ℝ] (U × ℝ))
    (L : (U × ℝ) →L[ℝ] E →L[ℝ] E)
    (H : (U × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ x, P x = 0 → A₀ (G x).1 = 0 ∧ P (dA (G x)) = 0) →
    (∀ z p, H z p = (L z p.1 - p.2 • dA z, 0)) →
    (∀ x z, R (incl x) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1))) →
    ∀ (b : (U × ℝ) →L[ℝ] ℝ)
    (B : ℝ)
    (S₀ : Set E),
    (0 ≤ B) →
    (Dense S₀) →
    (∀ z : U × ℝ, A₀ z.1 = 0 →
        (∀ x, A x = 0 → L z x = 0) ∧ Commute A (L z) ∧
        (∀ w : U × ℝ, A₀ w.1 = 0 → Commute (L z) (L w)) ∧
        ∀ v : E, |⟪v,(L + b.smulRight A) z v⟫_ℝ| ≤ B * ‖ι (dA z)‖ * ‖v‖^2) →
    (∀ v ∈ S₀, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : U × ℝ, A₀ z.1 = 0 → ‖(L + b.smulRight A) z v‖ ≤ M * ‖ι (dA z)‖) →
    (∀ x, Γ (dA (G x)) = Γ x) →
    ∀ (Gw : E →L[ℝ] U)
    (K₀ : U →L[ℝ] F →L[ℝ] F),
    (∀ x, Γ (P (dA (Gw x,0))) = Γ (P x)) →
    (∀ z v, ι (L (z,0) v) = K₀ z (ι v)) →
    ∀ (Cg Cd Ck Cl : ℝ),
    (0 < Cg) →
    (0 < Cd) →
    (0 < Ck) →
    (0 < Cl) →
    (∀ v, ‖j (Gw v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (dA (u,0))‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖L (u,0)‖ ≤ Ck * ‖j u‖) →
    (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (T : E →L[ℝ] Y)
    (Q : E →L[ℝ] E →L[ℝ] Y)
    (σ : V →L[ℝ] Y),
    (∀ x y : E, R (incl x) (incl y) →
       T x + (1/2:ℝ) • Q x x = σ (-Γ x) → T y + (1/2:ℝ) • Q y y = σ (-Γ y)) →
    (∀ u v, Q u v = Q v u) →
    (∀ x, P x = 0 → Q x x = 0) →
    ∀ (P₀ : F →L[ℝ] F),
    (∀ x, ι (P x) = P₀ (ι x)) →
    (T.IsFredholm) →
    (Function.Injective ι) →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ (C : F →L[ℝ] E →L[ℝ] Y),
    (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, Q p = C (ι p)) →
    ∀ (a : ℕ → E),
    (CauchySeq (fun n => ι (a n))) →
    (∀ n, T (a n) + (1/2:ℝ) • Q (a n) (a n) = σ (-Γ (a n))) →
    ∃ (N : ℕ) (y : ℕ → E), (∀ n, R (incl (a (n+N))) (incl (y n))) ∧
      CauchySeq y ∧ ∀ n, T (y n) + (1/2:ℝ) • Q (y n) (y n) = σ (-Γ (y n)) := by
  intro E U F X V Y Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    incl R htrans j ι P J A A₀ Γ ρ hρ hr w₀ hw₀ hPP
    hP hJP hJJ hA dA G L H hG hH he b B S₀ hB hS
    hrow hden hΓ Gw K₀ hGw hK Cg Cd Ck Cl pg pd pk pl hg
    hd hk hl T Q σ hsat hsym hq P₀ hP₀ hT hi hker C hC
    hQ a ha heq
  let I := ContinuousLinearMap.inl ℝ U ℝ
  have h0 (z) : (H z (0,1)).1 = -dA z := by
    rw [hH]
    change L z 0 - (1:ℝ) • dA z = _
    rw [map_zero,one_smul,zero_sub]
  obtain ⟨N,u,r,hrr,_,_,_,_,_,hv,hh,hy⟩ :=
    the_full_zero_gauge_orbit_supplies_both_high_sequences
      j ι (L.comp I) K₀ (dA.comp I) Gw P Γ (H.comp I)
      (fun z => hH (z,0)) hK hGw Cg Cd Ck Cl pg pd pk pl hg hd hk hl
      Ω incl R (fun z v => he v (z,0)) a ha T Q σ hsat heq hsym
      (ρ w₀) (hρ w₀ hw₀) hPP hP hq dA G H h0 (he 0)
      (fun x _ => hΓ x) (fun x hx => (hG x hx).2)
      P₀ hP₀ hT hi hker C hC hQ
  obtain ⟨y,hyR,hc⟩ := phase_sequence incl R htrans P J A A₀ ρ hρ hr hP hJP hJJ hA
    ι dA G L H hG hH he b B S₀ hB hS hrow hden r hv hh hy
  have htotal (n) := htrans _ _ _ (hrr n) (hyR n)
  exact ⟨N,y,htotal,hc,fun n => hsat _ _ (htotal n) (heq _)⟩

private theorem checkedExpected :
  ∀ {E : Type u} {U : Type v} {F : Type w} {X : Type z} {V : Type yu} {Y : Type ku}
    {Ω : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (incl : E → Ω)
    (R : Ω → Ω → Prop),
    (∀ x y z, R x y → R y z → R x z) →
    ∀ (j : U →L[ℝ] X)
    (ι : E →L[ℝ] F)
    (P J A : E →L[ℝ] E)
    (A₀ : U →L[ℝ] U)
    (Γ : E →L[ℝ] V)
    (ρ : ℂ → E →L[ℝ] E),
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, R (incl x) (incl (ρ w x))) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ (w₀ : ℂ),
    (‖w₀‖ = 1) →
    (P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - (ρ w₀).comp (ρ w₀))) →
    (∀ v, P (P v) = P v) →
    (∀ v, J (P v) = J v) →
    (∀ v, J (J v) = -P v) →
    (∀ v, A v = (-2:ℝ) • J v) →
    ∀ (dA : (U × ℝ) →L[ℝ] E)
    (G : E →L[ℝ] (U × ℝ))
    (L : (U × ℝ) →L[ℝ] E →L[ℝ] E)
    (H : (U × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ x, P x = 0 → A₀ (G x).1 = 0 ∧ P (dA (G x)) = 0) →
    (∀ z p, H z p = (L z p.1 - p.2 • dA z, 0)) →
    (∀ x z, R (incl x) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1))) →
    ∀ (b : (U × ℝ) →L[ℝ] ℝ)
    (B : ℝ)
    (S₀ : Set E),
    (0 ≤ B) →
    (Dense S₀) →
    (∀ z : U × ℝ, A₀ z.1 = 0 →
        (∀ x, A x = 0 → L z x = 0) ∧ Commute A (L z) ∧
        (∀ w : U × ℝ, A₀ w.1 = 0 → Commute (L z) (L w)) ∧
        ∀ v : E, |⟪v,(L + b.smulRight A) z v⟫_ℝ| ≤ B * ‖ι (dA z)‖ * ‖v‖^2) →
    (∀ v ∈ S₀, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : U × ℝ, A₀ z.1 = 0 → ‖(L + b.smulRight A) z v‖ ≤ M * ‖ι (dA z)‖) →
    (∀ x, Γ (dA (G x)) = Γ x) →
    ∀ (Gw : E →L[ℝ] U)
    (K₀ : U →L[ℝ] F →L[ℝ] F),
    (∀ x, Γ (P (dA (Gw x,0))) = Γ (P x)) →
    (∀ z v, ι (L (z,0) v) = K₀ z (ι v)) →
    ∀ (Cg Cd Ck Cl : ℝ),
    (0 < Cg) →
    (0 < Cd) →
    (0 < Ck) →
    (0 < Cl) →
    (∀ v, ‖j (Gw v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (dA (u,0))‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖L (u,0)‖ ≤ Ck * ‖j u‖) →
    (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (T : E →L[ℝ] Y)
    (Q : E →L[ℝ] E →L[ℝ] Y)
    (σ : V →L[ℝ] Y),
    (∀ x y : E, R (incl x) (incl y) →
       T x + (1/2:ℝ) • Q x x = σ (-Γ x) → T y + (1/2:ℝ) • Q y y = σ (-Γ y)) →
    (∀ u v, Q u v = Q v u) →
    (∀ x, P x = 0 → Q x x = 0) →
    ∀ (P₀ : F →L[ℝ] F),
    (∀ x, ι (P x) = P₀ (ι x)) →
    (T.IsFredholm) →
    (Function.Injective ι) →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ (C : F →L[ℝ] E →L[ℝ] Y),
    (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, Q p = C (ι p)) →
    ∀ (a : ℕ → E),
    (CauchySeq (fun n => ι (a n))) →
    (∀ n, T (a n) + (1/2:ℝ) • Q (a n) (a n) = σ (-Γ (a n))) →
    ∃ (N : ℕ) (y : ℕ → E), (∀ n, R (incl (a (n+N))) (incl (y n))) ∧
      CauchySeq y ∧ ∀ n, T (y n) + (1/2:ℝ) • Q (y n) (y n) = σ (-Γ (y n)) := high_representatives.{u,v,w,z,yu,ku}

end KnotHolonomy.ProofExecution20261113.OriginalARealPhaseSequenceRetainsTheActualHighEquationAndOrbit
