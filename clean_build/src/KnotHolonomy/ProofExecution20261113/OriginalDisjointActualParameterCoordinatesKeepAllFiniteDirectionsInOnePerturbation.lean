import KnotHolonomy.ProofExecution20261113.TheActualFredholmParameterLiftsGiveOneRegularSequenceForAllOpenCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open scoped ContDiff BigOperators
open KnotHolonomy.FullContracts20261013.FloerPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation

universe u v

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m : ℕ}

/-- Read a coordinate only from the parameter factor. -/
private def readParameter (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) : X × Perturbation →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).comp (ContinuousLinearMap.snd ℝ X Perturbation)

private theorem readParameter_apply (n : ℕ) (z : X × Perturbation) :
    readParameter X n z = z.2 n := rfl

private theorem smooth_family
    (i : Fin m → ℕ) (F : X → Y) (Q : Fin m → X → Y) (D : Set X)
    (hF : ContDiffOn ℝ ∞ F D) (hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) D) :
    ContDiffOn ℝ ∞
      (fun z : X × Perturbation => F z.1 + ∑ j, z.2 (i j) • Q j z.1)
      (D ×ˢ Set.univ) := by
  have hp : ContDiffOn ℝ ∞ (Prod.fst : X × Perturbation → X) (D ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn
  have hm : Set.MapsTo (Prod.fst : X × Perturbation → X) (D ×ˢ Set.univ) D :=
    fun _ hz => hz.1
  refine (hF.comp hp hm).add ?_
  refine ContDiffOn.sum
    (f := fun j (z : X × Perturbation) => z.2 (i j) • Q j z.1) ?_
  intro j _
  have he : ContDiffOn ℝ ∞ (readParameter X (i j)) (D ×ˢ Set.univ) :=
    (readParameter X (i j)).contDiff.contDiffOn
  exact he.smul ((hQ j).comp hp hm)

/-- Keep both terms of the product rule before restricting to either summand. -/
private theorem mixed_evaluation
    (i : Fin m → ℕ) (F : X → Y) (Q : Fin m → X → Y) (D : Set X)
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    (hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) D)
    (z : X × Perturbation) (hz : z.1 ∈ D) (w : X × Perturbation) :
    fderiv ℝ (fun t : X × Perturbation => F t.1 + ∑ j, t.2 (i j) • Q j t.1) z w =
      fderiv ℝ F z.1 w.1 +
        ∑ j, (z.2 (i j) • fderiv ℝ (Q j) z.1 w.1 + w.2 (i j) • Q j z.1) := by
  let P := ContinuousLinearMap.fst ℝ X Perturbation
  let R := fun j => readParameter X (i j)
  let T := fun j (t : X × Perturbation) => t.2 (i j) • Q j t.1
  let L := fun j =>
    z.2 (i j) • (fderiv ℝ (Q j) z.1).comp P + (R j).smulRight (Q j z.1)
  have hbase : HasFDerivAt (fun t : X × Perturbation => F t.1)
      ((fderiv ℝ F z.1).comp P) z := by
    have hf := (hF.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    exact hf.hasFDerivAt.comp z P.hasFDerivAt
  have hterm (j : Fin m) : HasFDerivAt (T j) (L j) z := by
    have hq := ((hQ j).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    have hq' : HasFDerivAt (fun t : X × Perturbation => Q j t.1)
        ((fderiv ℝ (Q j) z.1).comp P) z :=
      hq.hasFDerivAt.comp z P.hasFDerivAt
    exact (R j).hasFDerivAt.smul hq'
  have hsum : HasFDerivAt (fun t => ∑ j, T j t) (∑ j, L j) z :=
    HasFDerivAt.fun_sum (A := T) (A' := L) (u := Finset.univ) (fun j _ => hterm j)
  have hall : HasFDerivAt
      (fun t : X × Perturbation => F t.1 + ∑ j, t.2 (i j) • Q j t.1)
      ((fderiv ℝ F z.1).comp P + ∑ j, L j) z :=
    hbase.add hsum
  have hp : P w = w.1 := rfl
  simp only [hall.fderiv, L, hp, R, _root_.add_apply,
    _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, readParameter_apply]

private theorem state_derivative
    (i : Fin m → ℕ) (F : X → Y) (Q : Fin m → X → Y) (D : Set X)
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    (hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) D)
    (z : X × Perturbation) (hz : z.1 ∈ D) :
    (fderiv ℝ (fun t : X × Perturbation => F t.1 + ∑ j, t.2 (i j) • Q j t.1) z).comp
        (ContinuousLinearMap.inl ℝ X Perturbation) =
      fderiv ℝ F z.1 + ∑ j, z.2 (i j) • fderiv ℝ (Q j) z.1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    mixed_evaluation i F Q D hD hF hQ z hz (v, 0)]
  simp only [lp.coeFn_zero, Pi.zero_apply, zero_smul, add_zero,
    _root_.add_apply, _root_.sum_apply,
    _root_.smul_apply]

private theorem single_direction
    (i : Fin m → ℕ) (hi : Function.Injective i) (q : Fin m → Y) (j : Fin m) :
    ∃ p : Perturbation, (∑ l, p (i l) • q l) = q j := by
  let p : Perturbation := lp.single 1 (i j) (1 : ℝ)
  refine ⟨p, ?_⟩
  rw [Finset.sum_eq_single j]
  · rw [show p (i j) = 1 from lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 (i j) (1 : ℝ), one_smul]
  · intro l _ hlj
    have hne : i l ≠ i j := fun h => hlj (hi h)
    rw [show p (i l) = 0 from lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 (i j) (1 : ℝ) hne, zero_smul]
  · simp

end

private theorem all_columns :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (F : X → Y) (Q : Fin m → X → Y) (D : Set X),
      IsOpen D → ContDiffOn ℝ ∞ F D → (∀ j, ContDiffOn ℝ ∞ (Q j) D) →
    let H := fun z : X × Perturbation => F z.1 + ∑ j, z.2 (i j) • Q j z.1;
    ContDiffOn ℝ ∞ H (D ×ˢ Set.univ) ∧
    (∀ x, H (x, 0) = F x) ∧
    (∀ x ∈ D,
      let d := fderiv ℝ H (x, 0);
      d.comp (ContinuousLinearMap.inl ℝ X Perturbation) = fderiv ℝ F x ∧
      (∀ p : Perturbation, d (0, p) = ∑ j, p (i j) • Q j x) ∧
      (∀ j, ∃ p : Perturbation,
        (d.comp (ContinuousLinearMap.inr ℝ X Perturbation)) p = Q j x)) ∧
    (∀ z ∈ D ×ˢ (Set.univ : Set Perturbation),
      let A := (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ X Perturbation);
      A = fderiv ℝ F z.1 + ∑ j, z.2 (i j) • fderiv ℝ (Q j) z.1) := by
  intro X _ _ Y _ _ m i hi F Q D hD hF hQ H
  refine ⟨smooth_family i F Q D hF hQ, ?_, ?_, ?_⟩
  · intro x
    simp [H]
  · intro x hx d
    have hA := state_derivative i F Q D hD hF hQ (x, 0) hx
    have hB (p : Perturbation) : d (0, p) = ∑ j, p (i j) • Q j x := by
      simpa only [map_zero, smul_zero, zero_add] using
        mixed_evaluation i F Q D hD hF hQ (x, 0) hx (0, p)
    refine ⟨?_, hB, ?_⟩
    · simpa [lp.coeFn_zero] using hA
    · intro j
      obtain ⟨p, hp⟩ := single_direction i hi (fun l => Q l x) j
      exact ⟨p, (hB p).trans hp⟩
  · intro z hz A
    exact state_derivative i F Q D hD hF hQ z hz.1

theorem disjoint_actual_parameter_coordinates_keep_all_finite_directions_in_one_perturbation :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (F : X → Y) (Q : Fin m → X → Y) (D : Set X),
      IsOpen D → ContDiffOn ℝ ∞ F D → (∀ j, ContDiffOn ℝ ∞ (Q j) D) →
    ∀ (k : ℕ) (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q₀ : Fin k → Y) (x : X), x ∈ D →
      (∀ j, Q (σ j) x = Q₀ j) →
      (∀ y, ∃ (v : X) (c : Fin k → ℝ),
        y = fderiv ℝ F x v + ∑ j, c j • Q₀ j) →
    let H := fun z : X × Perturbation => F z.1 + ∑ j, z.2 (i j) • Q j z.1;
    ContDiffOn ℝ ∞ H (D ×ˢ Set.univ) ∧
    (∀ y, H (y, 0) = F y) ∧
    (∀ z ∈ D ×ˢ (Set.univ : Set Perturbation), ∀ w : X × Perturbation,
      fderiv ℝ H z w = fderiv ℝ F z.1 w.1 +
        ∑ j, (z.2 (i j) • fderiv ℝ (Q j) z.1 w.1 + w.2 (i j) • Q j z.1)) ∧
    (∀ z ∈ D ×ˢ (Set.univ : Set Perturbation),
      let A := (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ X Perturbation);
      A = fderiv ℝ F z.1 + ∑ j, z.2 (i j) • fderiv ℝ (Q j) z.1) ∧
    (let d := fderiv ℝ H (x, 0);
     let A := d.comp (ContinuousLinearMap.inl ℝ X Perturbation);
     let B := d.comp (ContinuousLinearMap.inr ℝ X Perturbation);
     A = fderiv ℝ F x ∧
     (∀ p : Perturbation, B p = ∑ j, p (i j) • Q j x) ∧
     (∀ j, ∃ p : Perturbation, B p = Q j x) ∧
     (∀ j, ∃ p : Perturbation, B p = Q₀ j) ∧
     Function.Surjective d) := by
  intro X _ _ Y _ _ m i hi F Q D hD hF hQ k σ _ Q₀ x hx hmatch hspan H
  obtain ⟨hsmooth, hrestrict, hzero, hstate⟩ :=
    all_columns
      X Y m i hi F Q D hD hF hQ
  obtain ⟨hA, hB, hsingle⟩ := hzero x hx
  refine ⟨hsmooth, hrestrict, ?_, hstate, ?_⟩
  · intro z hz w
    exact mixed_evaluation i F Q D hD hF hQ z hz.1 w
  intro d A B
  have hr (j : Fin k) : ∃ p : Perturbation, B p = Q₀ j := by
    obtain ⟨p, hp⟩ := hsingle (σ j)
    exact ⟨p, hp.trans (hmatch j)⟩
  refine ⟨hA, hB, hsingle, hr, ?_⟩
  choose p hp using hr
  intro y
  obtain ⟨v, c, hdecomp⟩ := hspan y
  let q : Perturbation := ∑ j, c j • p j
  have hq : B q = ∑ j, c j • Q₀ j := by
    simp only [q, map_sum, map_smul, hp]
  have hv : A v = fderiv ℝ F x v := DFunLike.congr_fun hA v
  refine ⟨(v, q), ?_⟩
  calc
    d (v, q) = d ((v, 0) + (0, q)) := by simp
    _ = A v + B q := map_add d (v, 0) (0, q)
    _ = y := by rw [hv, hq, ← hdecomp]

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (F : X → Y) (Q : Fin m → X → Y) (D : Set X),
      IsOpen D → ContDiffOn ℝ ∞ F D → (∀ j, ContDiffOn ℝ ∞ (Q j) D) →
    ∀ (k : ℕ) (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q₀ : Fin k → Y) (x : X), x ∈ D →
      (∀ j, Q (σ j) x = Q₀ j) →
      (∀ y, ∃ (v : X) (c : Fin k → ℝ),
        y = fderiv ℝ F x v + ∑ j, c j • Q₀ j) →
    let H := fun z : X × Perturbation => F z.1 + ∑ j, z.2 (i j) • Q j z.1;
    ContDiffOn ℝ ∞ H (D ×ˢ Set.univ) ∧
    (∀ y, H (y, 0) = F y) ∧
    (∀ z ∈ D ×ˢ (Set.univ : Set Perturbation), ∀ w : X × Perturbation,
      fderiv ℝ H z w = fderiv ℝ F z.1 w.1 +
        ∑ j, (z.2 (i j) • fderiv ℝ (Q j) z.1 w.1 + w.2 (i j) • Q j z.1)) ∧
    (∀ z ∈ D ×ˢ (Set.univ : Set Perturbation),
      let A := (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ X Perturbation);
      A = fderiv ℝ F z.1 + ∑ j, z.2 (i j) • fderiv ℝ (Q j) z.1) ∧
    (let d := fderiv ℝ H (x, 0);
     let A := d.comp (ContinuousLinearMap.inl ℝ X Perturbation);
     let B := d.comp (ContinuousLinearMap.inr ℝ X Perturbation);
     A = fderiv ℝ F x ∧
     (∀ p : Perturbation, B p = ∑ j, p (i j) • Q j x) ∧
     (∀ j, ∃ p : Perturbation, B p = Q j x) ∧
     (∀ j, ∃ p : Perturbation, B p = Q₀ j) ∧
     Function.Surjective d) := disjoint_actual_parameter_coordinates_keep_all_finite_directions_in_one_perturbation.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation
