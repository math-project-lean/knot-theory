import KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open scoped ContDiff BigOperators
open KnotHolonomy.FullContracts20261013.FloerPerturbations

open KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBlockOfParametersAlreadyReadsEveryOtherLocalSummandAtZero

universe u

theorem one_block_of_parameters_already_reads_every_other_local_summand_at_zero :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (R : X →L[ℝ] V) (q : Y →L[ℝ] V) (π₀ : Y →L[ℝ] q.ker)
      (x : X) (F : X → Y) (Ω : Set X),
      IsOpen Ω → x ∈ Ω → ContDiffOn ℝ ∞ F Ω →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y) (k : ℕ) (p z : Fin k → X),
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
      y = D v + ∑ j, c j • π₀ (B (p j) (z j))) →
    let Dset := {v : R.ker | x + v.val ∈ Ω};
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → R.ker → q.ker),
      (∀ j, ContDiffOn ℝ ∞ (Q j) Dset) →
      (∀ j, Q (σ j) 0 = π₀ (B (p j) (z j))) →
    let H := fun t : R.ker × Perturbation =>
      π₀ (F (x + t.1.val)) + ∑ j, t.2 (i j) • Q j t.1;
    let O := Dset ×ˢ (Set.univ : Set Perturbation);
    IsOpen Dset ∧ IsOpen O ∧ (0, 0) ∈ O ∧
    ContDiffOn ℝ ∞ H O ∧ H (0, 0) = π₀ (F x) ∧
    (∀ t ∈ O,
      let J := (π₀.comp (fderiv ℝ F (x + t.1.val))).comp R.ker.subtypeL;
      let d := fderiv ℝ H t;
      d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation) =
        J + ∑ j, t.2 (i j) • fderiv ℝ (Q j) t.1 ∧
      ∀ w : R.ker × Perturbation, d w = J w.1 +
        ∑ j, (t.2 (i j) • fderiv ℝ (Q j) t.1 w.1 + w.2 (i j) • Q j t.1)) ∧
    (let d := fderiv ℝ H (0, 0);
     let A₁ := d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation);
     let B₁ := d.comp (ContinuousLinearMap.inr ℝ R.ker Perturbation);
     A₁ = D ∧
     (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
       y = A₁ v + ∑ j, c j • π₀ (B (p j) (z j))) ∧
     (∀ j, ∃ b : Perturbation, B₁ b = π₀ (B (p j) (z j))) ∧
     Function.Surjective d) := by
  intro X _ _ Y _ _ V _ _ R q π₀ x F Ω hΩ hx hF B k p z D hspan Dset
    m i hi σ hσ Q hQ hmatch H O
  let U := fun v : R.ker => x + v.val
  let G := fun v : R.ker => π₀ (F (U v))
  have hU : ContDiff ℝ ∞ U :=
    contDiff_const.add R.ker.subtypeL.contDiff
  have hU0 : U 0 = x := by simp [U]
  have hD : IsOpen Dset := hΩ.preimage hU.continuous
  have h0 : (0 : R.ker) ∈ Dset := by
    change U 0 ∈ Ω
    rw [hU0]
    exact hx
  have hm : Set.MapsTo U Dset Ω := fun _ hv => hv
  have hG : ContDiffOn ℝ ∞ G Dset :=
    π₀.contDiff.comp_contDiffOn (hF.comp hU.contDiffOn hm)
  have hder (v : R.ker) (hv : v ∈ Dset) :
      fderiv ℝ G v = (π₀.comp (fderiv ℝ F (U v))).comp R.ker.subtypeL := by
    have hu : HasFDerivAt U R.ker.subtypeL v :=
      R.ker.subtypeL.hasFDerivAt.const_add x
    have hf := (hF.contDiffAt (hΩ.mem_nhds (hm hv))).differentiableAt (by simp)
    have hg : HasFDerivAt G ((π₀.comp (fderiv ℝ F (U v))).comp R.ker.subtypeL) v :=
      (π₀.hasFDerivAt.comp (U v) hf.hasFDerivAt).comp v hu
    exact hg.fderiv
  have hcenter : fderiv ℝ G 0 = D := by
    rw [hder 0 h0, hU0]
  let Q₀ := fun j => π₀ (B (p j) (z j))
  have hspan' : ∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
      y = fderiv ℝ G 0 v + ∑ j, c j • Q₀ j := by
    rw [hcenter]
    exact hspan
  obtain ⟨hs, hres, hmix, hstate, hA, _, _, hB, hsurj⟩ :=
    disjoint_actual_parameter_coordinates_keep_all_finite_directions_in_one_perturbation
      R.ker q.ker m i hi G Q Dset hD hG hQ k σ hσ Q₀ 0 h0 hmatch hspan'
  refine ⟨hD, hD.prod isOpen_univ, ⟨h0, Set.mem_univ _⟩, hs, ?_, ?_, ?_⟩
  · exact (hres 0).trans (show G 0 = π₀ (F x) by simp only [G, hU0])
  · intro t ht J d
    have hj : fderiv ℝ G t.1 = J := hder t.1 ht.1
    constructor
    · rw [← hj]
      exact hstate t ht
    · intro w
      rw [← hj]
      exact hmix t ht w
  · intro d A₁ B₁
    have hactual : A₁ = D := hA.trans hcenter
    refine ⟨hactual, ?_, hB, hsurj⟩
    rw [hactual]
    exact hspan

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (R : X →L[ℝ] V) (q : Y →L[ℝ] V) (π₀ : Y →L[ℝ] q.ker)
      (x : X) (F : X → Y) (Ω : Set X),
      IsOpen Ω → x ∈ Ω → ContDiffOn ℝ ∞ F Ω →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y) (k : ℕ) (p z : Fin k → X),
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
      y = D v + ∑ j, c j • π₀ (B (p j) (z j))) →
    let Dset := {v : R.ker | x + v.val ∈ Ω};
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → R.ker → q.ker),
      (∀ j, ContDiffOn ℝ ∞ (Q j) Dset) →
      (∀ j, Q (σ j) 0 = π₀ (B (p j) (z j))) →
    let H := fun t : R.ker × Perturbation =>
      π₀ (F (x + t.1.val)) + ∑ j, t.2 (i j) • Q j t.1;
    let O := Dset ×ˢ (Set.univ : Set Perturbation);
    IsOpen Dset ∧ IsOpen O ∧ (0, 0) ∈ O ∧
    ContDiffOn ℝ ∞ H O ∧ H (0, 0) = π₀ (F x) ∧
    (∀ t ∈ O,
      let J := (π₀.comp (fderiv ℝ F (x + t.1.val))).comp R.ker.subtypeL;
      let d := fderiv ℝ H t;
      d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation) =
        J + ∑ j, t.2 (i j) • fderiv ℝ (Q j) t.1 ∧
      ∀ w : R.ker × Perturbation, d w = J w.1 +
        ∑ j, (t.2 (i j) • fderiv ℝ (Q j) t.1 w.1 + w.2 (i j) • Q j t.1)) ∧
    (let d := fderiv ℝ H (0, 0);
     let A₁ := d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation);
     let B₁ := d.comp (ContinuousLinearMap.inr ℝ R.ker Perturbation);
     A₁ = D ∧
     (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
       y = A₁ v + ∑ j, c j • π₀ (B (p j) (z j))) ∧
     (∀ j, ∃ b : Perturbation, B₁ b = π₀ (B (p j) (z j))) ∧
     Function.Surjective d) := one_block_of_parameters_already_reads_every_other_local_summand_at_zero.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBlockOfParametersAlreadyReadsEveryOtherLocalSummandAtZero
