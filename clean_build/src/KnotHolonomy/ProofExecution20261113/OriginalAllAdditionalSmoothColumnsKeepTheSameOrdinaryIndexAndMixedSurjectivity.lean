import KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePhysicalBlockPreservesTheIndexAndSpansOnAnOpenSlice
import KnotHolonomy.ProofExecution20261113.OriginalOneBlockOfParametersAlreadyReadsEveryOtherLocalSummandAtZero
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open scoped ContDiff BigOperators InnerProductSpace Topology
open Filter
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift
open KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation
open KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePhysicalBlockPreservesTheIndexAndSpansOnAnOpenSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity

universe u

private theorem mixedNeighborhood
    {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (H : E × Perturbation → Y) (S : Set (E × Perturbation))
    (ho : IsOpen S) (hs : ContDiffOn ℝ ∞ H S)
    (x : E × Perturbation) (hx : x ∈ S) (k : ℕ) (Q₀ : Fin k → Y)
    (hf : ((fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E Perturbation)).IsFredholm)
    (hi : ((fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E Perturbation)).index = 1)
    (hspan : ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ),
      y = ((fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E Perturbation)) w +
        ∑ j, c j • Q₀ j)
    (hb : ∀ j, ∃ b : Perturbation,
      ((fderiv ℝ H x).comp (ContinuousLinearMap.inr ℝ E Perturbation)) b = Q₀ j) :
    ∃ O' ∈ 𝓝 x, IsOpen O' ∧ O' ⊆ S ∧ ContDiffOn ℝ ∞ H O' ∧
      ∀ t ∈ O',
        let d := fderiv ℝ H t;
        let A := d.comp (ContinuousLinearMap.inl ℝ E Perturbation);
        let B₁ := d.comp (ContinuousLinearMap.inr ℝ E Perturbation);
        let Ck := A.rangeᗮ;
        A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
        FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
          ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z := by
  obtain ⟨δ, hδ, hnear⟩ :=
    finite_physical_directions_supply_the_same_stable_mixed_parameter_lift
      E Y (fderiv ℝ H x) hf k Q₀ hspan hb
  let a := fun t => (fderiv ℝ H t).comp (ContinuousLinearMap.inl ℝ E Perturbation)
  have hc : ContinuousAt (fderiv ℝ H) x :=
    (hs.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  have ha : ContinuousAt a x := hc.clm_comp continuousAt_const
  have hball : ∀ᶠ t in 𝓝 x, fderiv ℝ H t ∈ Metric.ball (fderiv ℝ H x) δ :=
    hc.tendsto.eventually (Metric.ball_mem_nhds (fderiv ℝ H x) hδ)
  have hall : ∀ᶠ t in 𝓝 x, t ∈ S ∧ (a t).IsFredholm ∧ (a t).index = 1 ∧
      ‖fderiv ℝ H t - fderiv ℝ H x‖ < δ := by
    filter_upwards [ho.mem_nhds hx, ha.tendsto.eventually hf.eventually_nhds,
      ha.tendsto.eventually hf.eventually_nhds_index_eq, hball] with t ht htf hti htb
    refine ⟨ht, htf, hti.trans hi, ?_⟩
    exact lt_of_eq_of_lt (dist_eq_norm (fderiv ℝ H t) (fderiv ℝ H x)).symm
      (Metric.mem_ball.mp htb)
  obtain ⟨O', hsub, hopen, hx'⟩ := mem_nhds_iff.mp hall
  have hinc : O' ⊆ S := fun _ ht => (hsub ht).1
  refine ⟨O', hopen.mem_nhds hx', hopen, hinc, hs.mono hinc, ?_⟩
  intro t ht d A B₁ Ck
  obtain ⟨_, htf, hti, hclose⟩ := hsub ht
  obtain ⟨hsur, _, _, hlift⟩ := hnear d hclose
  exact ⟨htf, hti, hsur, hlift htf⟩

theorem all_additional_smooth_columns_keep_the_same_ordinary_index_and_mixed_surjectivity :
    ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (R : X →L[ℝ] V) (q : Y →L[ℝ] V) (π₀ : Y →L[ℝ] q.ker)
      (x : X) (F : X → Y) (Ω : Set X),
      IsOpen Ω → x ∈ Ω → ContDiffOn ℝ ∞ F Ω →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y) (k : ℕ) (p z : Fin k → X),
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    D.IsFredholm → D.index = 1 →
    (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
      y = D v + ∑ j, c j • π₀ (B (p j) (z j))) →
    let Dset := {v : R.ker | x + v.val ∈ Ω};
    let Q₀ := fun j => π₀ (B (p j) (z j));
    let f := fun v : R.ker => π₀ (F (x + v.val));
    ∃ U : Set R.ker, IsOpen U ∧ 0 ∈ U ∧ U ⊆ Dset ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ v ∈ U,
      let A := fderiv ℝ f v;
      A.IsFredholm ∧ A.index = 1 ∧
      ∀ y : q.ker, ∃ (w : R.ker) (c : Fin k → ℝ),
        y = A w + ∑ j, c j • Q₀ j) ∧
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → R.ker → q.ker),
      (∀ j, ContDiffOn ℝ ∞ (Q j) Dset) →
    ∀ v ∈ U, (∀ j, Q (σ j) v = Q₀ j) →
    let H := fun t : R.ker × Perturbation =>
      f t.1 + ∑ j, t.2 (i j) • Q j t.1;
    ∃ O' ∈ 𝓝 (v, (0 : Perturbation)), IsOpen O' ∧
      O' ⊆ Dset ×ˢ (Set.univ : Set Perturbation) ∧ ContDiffOn ℝ ∞ H O' ∧
      ∀ t ∈ O',
        let d := fderiv ℝ H t;
        let A := d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation);
        let B₁ := d.comp (ContinuousLinearMap.inr ℝ R.ker Perturbation);
        let Ck := A.rangeᗮ;
        A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
        FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
          ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z := by
  intro X _ _ _ Y _ _ _ V _ _ _ R q π₀ x F Ω hΩ hx hF B k p z D hf hi hspan Dset Q₀ f
  let : CompleteSpace R.ker := R.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace q.ker := q.isClosed_ker.isComplete.completeSpace_coe
  obtain ⟨U, ho, hz, hsub, hs, hstable⟩ :=
    the_same_finite_physical_block_preserves_the_index_and_spans_on_an_open_slice
      X Y V R q π₀ x F Ω hΩ hx hF B k p z hf hi hspan
  refine ⟨U, ho, hz, hsub, hs, hstable, ?_⟩
  intro m i hinj σ hσ Q hQ v hv hmatch H
  obtain ⟨hvf, hvi, hvs⟩ := hstable v hv
  obtain ⟨hm, _, _, _, ha, _, _, hb, _⟩ :=
    disjoint_actual_parameter_coordinates_keep_all_finite_directions_in_one_perturbation
      R.ker q.ker m i hinj f Q U ho hs (fun j => (hQ j).mono hsub)
      k σ hσ Q₀ v hv hmatch hvs
  have he : (fderiv ℝ H (v, 0)).comp (ContinuousLinearMap.inl ℝ R.ker Perturbation) =
      fderiv ℝ f v := ha
  obtain ⟨O', hn, hop, hinc, hsm, hgood⟩ :=
    mixedNeighborhood H (U ×ˢ Set.univ) (ho.prod isOpen_univ) hm
      (v, 0) ⟨hv, Set.mem_univ _⟩ k Q₀
      (by rw [he]; exact hvf) (by rw [he]; exact hvi) (by rw [he]; exact hvs) hb
  refine ⟨O', hn, hop, ?_, hsm, hgood⟩
  intro t ht
  exact ⟨hsub (hinc ht).1, (hinc ht).2⟩

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (R : X →L[ℝ] V) (q : Y →L[ℝ] V) (π₀ : Y →L[ℝ] q.ker)
      (x : X) (F : X → Y) (Ω : Set X),
      IsOpen Ω → x ∈ Ω → ContDiffOn ℝ ∞ F Ω →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y) (k : ℕ) (p z : Fin k → X),
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    D.IsFredholm → D.index = 1 →
    (∀ y : q.ker, ∃ (v : R.ker) (c : Fin k → ℝ),
      y = D v + ∑ j, c j • π₀ (B (p j) (z j))) →
    let Dset := {v : R.ker | x + v.val ∈ Ω};
    let Q₀ := fun j => π₀ (B (p j) (z j));
    let f := fun v : R.ker => π₀ (F (x + v.val));
    ∃ U : Set R.ker, IsOpen U ∧ 0 ∈ U ∧ U ⊆ Dset ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ v ∈ U,
      let A := fderiv ℝ f v;
      A.IsFredholm ∧ A.index = 1 ∧
      ∀ y : q.ker, ∃ (w : R.ker) (c : Fin k → ℝ),
        y = A w + ∑ j, c j • Q₀ j) ∧
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → R.ker → q.ker),
      (∀ j, ContDiffOn ℝ ∞ (Q j) Dset) →
    ∀ v ∈ U, (∀ j, Q (σ j) v = Q₀ j) →
    let H := fun t : R.ker × Perturbation =>
      f t.1 + ∑ j, t.2 (i j) • Q j t.1;
    ∃ O' ∈ 𝓝 (v, (0 : Perturbation)), IsOpen O' ∧
      O' ⊆ Dset ×ˢ (Set.univ : Set Perturbation) ∧ ContDiffOn ℝ ∞ H O' ∧
      ∀ t ∈ O',
        let d := fderiv ℝ H t;
        let A := d.comp (ContinuousLinearMap.inl ℝ R.ker Perturbation);
        let B₁ := d.comp (ContinuousLinearMap.inr ℝ R.ker Perturbation);
        let Ck := A.rangeᗮ;
        A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
        FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
          ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z := all_additional_smooth_columns_keep_the_same_ordinary_index_and_mixed_surjectivity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity
