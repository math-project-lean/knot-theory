import KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

noncomputable section
open Set Filter Topology
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 46000000
set_option synthInstance.maxHeartbeats 900000

open KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences
open private the_zero_orbit_determines_every_pure_gauge_row from
  KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFullZeroGaugeOrbitSuppliesBothHighSequences

universe u v w z yu ku zu

theorem the_full_zero_gauge_orbit_supplies_both_high_sequences :
    ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {V : Type yu}
    {Y : Type ku} {W : Type zu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] V)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∀ (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y) (σ : V →L[ℝ] Y),
    (∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y)) →
    (∀ n, T (a n) + (1/2:ℝ) • B (a n) (a n) = σ (-Γ (a n))) →
    (∀ u v, B u v = B v u) →
    ∀ ρ : E →L[ℝ] E, (∀ x, R (read x) (read (ρ x))) →
    P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - ρ.comp ρ) →
    (∀ x, P (P x) = P x) →
    (∀ x, P x = 0 → B x x = 0) →
    ∀ (d' : W →L[ℝ] E) (G' : E →L[ℝ] W)
      (H' : W →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z, (H' z (0,1)).1 = -d' z) →
    (∀ z, R (read 0) (read (NormedSpace.exp (H' z) (0,1)).1)) →
    (∀ x, P x = 0 → Γ (d' (G' x)) = Γ x) →
    (∀ x, P x = 0 → P (d' (G' x)) = 0) →
    ∀ P₀ : F →L[ℝ] F, (∀ x, ι (P x) = P₀ (ι x)) →
    T.IsFredholm → Function.Injective ι →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ C : F →L[ℝ] E →L[ℝ] Y, (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, B p = C (ι p)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      let v := fun n => P (r n)
      let h := fun n => r n - v n
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (v n) = Γ (P (a N + K (u n) (a N)))) ∧
      (∀ n, T (v n) + B (h n) (v n) = σ (-Γ (v n)) ∧
        T (h n - d' (G' (h n))) = -(1/2:ℝ) • B (v n) (v n)) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq v ∧ CauchySeq (fun n => h n - d' (G' (h n))) ∧
      CauchySeq (fun n => ι (d' (G' (h n)))) := by
  intro E F Z X V Y W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    j ι K K₀ d G P Γ H hH hK hΓ Cg Cd Ck Cl pg pd pk pl hg hd hk hl
    Y' read R hReal a ha T B σ hSat hz hsym ρ hρ hP hPP hBB
    d' G' H' hD hReal' hΓ' hPy P₀ hp₀ hT hi hker C hcomp hb
  have pureRow := the_zero_orbit_determines_every_pure_gauge_row
    read R T B σ Γ hSat d' H' hD hReal'
  have hy (x : E) (hx : P x = 0) : T (d' (G' x)) = σ (-Γ x) := by
    rw [pureRow, hΓ' x hx]
  exact saturation_and_one_exponential_recover_both_high_sequences
    j ι K K₀ d G P Γ H hH hK hΓ Cg Cd Ck Cl pg pd pk pl hg hd hk hl
    Y' read R hReal a ha T B σ hSat hz hsym ρ hρ hP hPP hBB
    (fun x => d' (G' x)) hy hPy P₀ hp₀ hT hi hker C hcomp hb

private theorem checkedExpected :
  ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {V : Type yu}
    {Y : Type ku} {W : Type zu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] V)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∀ (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y) (σ : V →L[ℝ] Y),
    (∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y)) →
    (∀ n, T (a n) + (1/2:ℝ) • B (a n) (a n) = σ (-Γ (a n))) →
    (∀ u v, B u v = B v u) →
    ∀ ρ : E →L[ℝ] E, (∀ x, R (read x) (read (ρ x))) →
    P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - ρ.comp ρ) →
    (∀ x, P (P x) = P x) →
    (∀ x, P x = 0 → B x x = 0) →
    ∀ (d' : W →L[ℝ] E) (G' : E →L[ℝ] W)
      (H' : W →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z, (H' z (0,1)).1 = -d' z) →
    (∀ z, R (read 0) (read (NormedSpace.exp (H' z) (0,1)).1)) →
    (∀ x, P x = 0 → Γ (d' (G' x)) = Γ x) →
    (∀ x, P x = 0 → P (d' (G' x)) = 0) →
    ∀ P₀ : F →L[ℝ] F, (∀ x, ι (P x) = P₀ (ι x)) →
    T.IsFredholm → Function.Injective ι →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ C : F →L[ℝ] E →L[ℝ] Y, (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, B p = C (ι p)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      let v := fun n => P (r n)
      let h := fun n => r n - v n
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (v n) = Γ (P (a N + K (u n) (a N)))) ∧
      (∀ n, T (v n) + B (h n) (v n) = σ (-Γ (v n)) ∧
        T (h n - d' (G' (h n))) = -(1/2:ℝ) • B (v n) (v n)) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq v ∧ CauchySeq (fun n => h n - d' (G' (h n))) ∧
      CauchySeq (fun n => ι (d' (G' (h n)))) := the_full_zero_gauge_orbit_supplies_both_high_sequences.{u,v,w,z,yu,ku,zu}

end KnotHolonomy.ProofExecution20261113.OriginalTheFullZeroGaugeOrbitSuppliesBothHighSequences
