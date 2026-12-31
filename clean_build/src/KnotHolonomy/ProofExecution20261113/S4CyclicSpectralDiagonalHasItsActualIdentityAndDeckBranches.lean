import KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter

noncomputable section
open Filter MeasureTheory KnotHolonomy.ProofExecution20261113 Function
open scoped BigOperators InnerProductSpace NNReal _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4CyclicSpectralDiagonalHasItsActualIdentityAndDeckBranches

universe v u

def ExpectedWholeB2494 : Prop :=
let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      let μ := S4RoundVolume.roundVolume;
      letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (J : H →ₗᵢ[ℂ] Lp V 2 μ) (b : HilbertBasis ι ℂ H),
        (∀ i, (fun p : S4 => J (b i) p) =ᵐ[μ] e i) →
        ∀ (ν : ℕ), 0 < ν →
          let θ := 2 * Real.pi / (ν : ℝ);
          let R := RoundS4CyclicGeometry.sphereRotate θ;
          let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
          ∀ (U Γ : H ≃ₗᵢ[ℂ] H) (T : S4 → V →L[ℂ] V) (G : V →L[ℂ] V),
            Continuous T →
            (∀ x : H, (fun p : S4 => J (U x) p) =ᵐ[μ]
              fun p : S4 => T p (J x (Rinv p))) →
            (∀ x : H, (fun p : S4 => J (Γ x) p) =ᵐ[μ]
              fun p : S4 => G (J x p)) →
            ∀ (HT : ℝ≥0 → H →L[ℂ] H) (Vminus : Submodule ℂ H) [FiniteDimensional ℂ Vminus]
              (ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus),
              (∀ (t : ℝ≥0), 0 < t → ∀ i, HT t (b i) = (w (t : ℝ) i : ℂ) • b i) →
              (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                (∑' i, inner ℂ (b i) (Γ (((fun x : H => U x)^[r]) (HT t (b i))))) =
                  -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) →
              ∃ Tpow : ℕ → S4 → V →L[ℂ] V,
                (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ V) ∧
                (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p))) ∧
                (∀ r : ℕ, Continuous (Tpow r)) ∧
                (∀ (r : ℕ) (x : H),
                  (fun p : S4 => J (Γ (((fun z : H => U z)^[r]) x)) p) =ᵐ[μ]
                    fun p : S4 => G (Tpow r p (J x ((Rinv^[r]) p)))) ∧
                (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                  let tr := fun L : V →L[ℂ] V => LinearMap.trace ℂ V L.toLinearMap;
                  let twisted := fun p : S4 => G.comp (Tpow r p);
                  Integrable (fun p : S4 => tr ((twisted p).comp (K (t : ℝ) ((Rinv^[r]) p) p))) μ ∧
                  (∫ p : S4, tr ((twisted p).comp (K (t : ℝ) ((Rinv^[r]) p) p)) ∂μ) =
                    -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν)))) ∧
                  (∫ p : S4, tr ((K (t : ℝ) p ((R^[r]) p)).comp (twisted ((R^[r]) p))) ∂μ) =
                    -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) ∧
                (∀ (r s : ℕ) (p : S4), Tpow (r + s) p =
                  (Tpow r p).comp (Tpow s ((Rinv^[r]) p))) ∧
                ∀ (t : ℝ≥0), 0 < t →
                  let tr := fun L : V →L[ℂ] V => LinearMap.trace ℂ V L.toLinearMap
                  (∫ p : S4, tr (G.comp (K (t : ℝ) p p)) ∂μ) =
                    -(Module.finrank ℂ Vminus : ℂ) ∧
                  (∫ p : S4, tr ((G.comp (Tpow (2 * ν) p)).comp
                    (K (t : ℝ) ((Rinv^[2 * ν]) p) p)) ∂μ) =
                    -(Module.finrank ℂ Vminus : ℂ) ∧
                  ((LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
                      -(Module.finrank ℂ Vminus : ℂ)) →
                    (∫ p : S4, tr ((G.comp (Tpow ν p)).comp
                      (K (t : ℝ) ((Rinv^[ν]) p) p)) ∂μ) =
                      (Module.finrank ℂ Vminus : ℂ))

/-- Split the physical transport at the intermediate inverse-rotated point. -/
private theorem power_cocycle
    {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Rinv : X → X) (T : X → V →L[ℂ] V) (Tpow : ℕ → X → V →L[ℂ] V)
    (hZero : ∀ p, Tpow 0 p = ContinuousLinearMap.id ℂ V)
    (hSucc : ∀ r p, Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p))) :
    ∀ r s p, Tpow (r + s) p = (Tpow r p).comp (Tpow s ((Rinv^[r]) p)) := by
  intro r s p
  induction r generalizing p with
  | zero =>
    rw [Nat.zero_add, hZero, ContinuousLinearMap.id_comp, Function.iterate_zero_apply]
  | succ r ih =>
    calc
      Tpow (r.succ + s) p = (T p).comp (Tpow (r + s) (Rinv p)) := by
        rw [Nat.succ_add, hSucc]
      _ = (T p).comp ((Tpow r (Rinv p)).comp (Tpow s ((Rinv^[r]) (Rinv p)))) :=
        congrArg (fun L : V →L[ℂ] V => (T p).comp L) (ih (Rinv p))
      _ = (Tpow r.succ p).comp (Tpow s ((Rinv^[r.succ]) p)) := by
        rw [Function.iterate_succ_apply, hSucc, ContinuousLinearMap.comp_assoc]

private theorem trace_of_neutral_residue
    {period : ℕ} {M : Type u} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ (Multiplicative (ZMod period)) M) :
    LinearMap.trace ℂ M (ρ (Multiplicative.ofAdd (0 : ZMod period))) =
      (Module.finrank ℂ M : ℂ) := by
  change LinearMap.trace ℂ M (ρ 1) = _
  rw [map_one, LinearMap.trace_one]

private theorem trace_of_full_period_residue
    {period : ℕ} {M : Type u} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ (Multiplicative (ZMod period)) M) :
    LinearMap.trace ℂ M (ρ (Multiplicative.ofAdd (period : ZMod period))) =
      (Module.finrank ℂ M : ℂ) := by
  rw [ZMod.natCast_self]
  exact trace_of_neutral_residue ρ

theorem the_same_cyclic_spectral_diagonal_has_its_actual_identity_and_deck_branches :
    ExpectedWholeB2494.{v,u} := by
  unfold ExpectedWholeB2494
  intro S4 n V ι instCount ev C hC hCount e A m hA hContE hBound w k K
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  intro μ
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  intro H instNorm instInner instComplete J b hRead ν hν θ R Rinv U Γ T G hT hU hΓ
    HT Vminus instDim ρ hHT hCharacter
  obtain ⟨Tpow, hZero, hSucc, hCont, hPhysical, hDiagonal⟩ :=
    S4SameCyclicSpectralDiagonalCharacter.same_graded_cyclic_diagonal_integral_is_negative_kernel_character
      n ι ev C hC hCount e A m hA hContE hBound H J b hRead ν hν U Γ T G hT hU hΓ
      HT Vminus ρ hHT hCharacter
  refine ⟨Tpow, hZero, hSucc, hCont, hPhysical, hDiagonal,
    power_cocycle Rinv T Tpow hZero hSucc, ?_⟩
  intro t ht tr
  have hIdentity := (hDiagonal 0 t ht).2.1
  have hFullPeriod := (hDiagonal (2 * ν) t ht).2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hZero, Function.iterate_zero_apply, ContinuousLinearMap.comp_id, Nat.cast_zero, tr,
      trace_of_neutral_residue ρ] using hIdentity
  · rw [hFullPeriod, trace_of_full_period_residue ρ]
  · intro hHalf
    rw [(hDiagonal ν t ht).2.1, hHalf, neg_neg]

end KnotHolonomy.ProofExecution20261113.S4CyclicSpectralDiagonalHasItsActualIdentityAndDeckBranches
