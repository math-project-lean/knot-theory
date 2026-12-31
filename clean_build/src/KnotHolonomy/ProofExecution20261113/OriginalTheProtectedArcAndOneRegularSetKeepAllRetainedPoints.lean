import KnotHolonomy.ProofExecution20261113.TheFredholmComplementAndActualCokernelLiftGiveAStableMixedRightInverse
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity
import KnotHolonomy.ProofExecution20261113.TheActualFredholmParameterLiftsGiveOneRegularSequenceForAllOpenCharts
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ContDiff BigOperators
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalDisjointActualParameterCoordinatesKeepAllFiniteDirectionsInOnePerturbation
open private mixedNeighborhood from
  KnotHolonomy.ProofExecution20261113.OriginalAllAdditionalSmoothColumnsKeepTheSameOrdinaryIndexAndMixedSurjectivity
open private singleChartRegularSet from
  KnotHolonomy.ProofExecution20261113.TheActualFredholmParameterLiftsGiveOneRegularSequenceForAllOpenCharts
set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints

universe u

private theorem nearby_onto.{v₁}
    {E : Type u} {Y : Type v₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : E →L[ℝ] Y) (hs : Function.Surjective A) :
    ∀ᶠ L : E →L[ℝ] Y in 𝓝 A, Function.Surjective L := by
  let N := A.kerᗮ
  let _ : CompleteSpace A.ker := A.isClosed_ker.isComplete.completeSpace_coe
  let B := A.comp N.subtypeL
  have hi : Function.Injective B := by
    intro x y he
    have hk : x.val - y.val ∈ A.ker := by
      change A (x.val-y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have hn : x.val-y.val ∈ A.kerᗮ := N.sub_mem x.property y.property
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact (A.ker.mem_orthogonal _).mp hn _ hk
  have ho : Function.Surjective B := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    refine ⟨⟨x-A.ker.starProjection x,Submodule.sub_starProjection_mem_orthogonal (K := A.ker) x⟩,?_⟩
    have hk : A (A.ker.starProjection x) = 0 := A.ker.starProjection_apply_mem x
    change A (x-A.ker.starProjection x) = y
    rw [map_sub,hk,sub_zero,hx]
  let e : N ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
  have he : B.IsInvertible := ⟨e,rfl⟩
  have hc : ContinuousAt (fun L : E →L[ℝ] Y => L.comp N.subtypeL) A :=
    continuousAt_id.clm_comp continuousAt_const
  filter_upwards [hc.tendsto.eventually he.eventually_nhds] with L hL
  change (L.comp N.subtypeL).IsInvertible at hL
  obtain ⟨k,hk⟩ := hL
  intro y
  refine ⟨(k.symm y).val,?_⟩
  change L.comp N.subtypeL (k.symm y) = y
  rw [← hk]
  exact k.apply_symm_apply y

private theorem first_row_line.{v₁}
    {X : Type u} {Y : Type v₁} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) (hF : DifferentiableAt ℝ F 0)
    (D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (b : ℝ) (v : X)
    (hline : ∀ᶠ t : ℝ in 𝓝 0,
      F (t • v) = D (t • v) + b • B (t • v) (t • v)) :
    fderiv ℝ F 0 v = D v := by
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hf : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => t • D v) (D v) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (D v)
  have h₂ : HasDerivAt (fun t : ℝ => (t*t) • (b • B v v)) 0 0 := by
    have hid := hasDerivAt_id' (0 : ℝ)
    simpa using (hid.mul hid).smul_const (b • B v v)
  have h₃ : HasDerivAt (fun t : ℝ => t • D v + (t*t) • (b • B v v)) (D v) 0 := by
    have hsum := h₁.add h₂
    rw [add_zero] at hsum
    exact hsum
  apply hf.unique
  apply h₃.congr_of_eventuallyEq
  filter_upwards [hline] with t h
  rw [h]
  simp only [map_smul, _root_.smul_apply]
  (module)

/-- Even at the edge of the protected open arc the full pure second
    derivative row on X is onto. It suffices to check lines through 0. -/
private theorem ambient_onto_near_zero.{v₁, v₂}
    {X : Type u} {Y : Type v₁} {V : Type v₂} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X → Y) (hF : ContDiffAt ℝ 1 F 0)
    (q : Y →L[ℝ] V) (π₀ : Y →L[ℝ] q.ker) (hπ₀ : ∀ y : q.ker, π₀ y.val = y)
    (Λ : V →L[ℝ] ℝ) (D : X →L[ℝ] Y) (hD : D.range = (Λ.comp q).ker)
    (B : X →L[ℝ] X →L[ℝ] Y) (b : ℝ)
    (hcut : ∀ᶠ z in 𝓝 0, q (D z) = 0 → F z = D z + b • B z z) :
    ∀ᶠ x in 𝓝 0, Function.Surjective (π₀.comp (fderiv ℝ F x)) := by
  let _ : CompleteSpace q.ker := q.isClosed_ker.isComplete.completeSpace_coe
  have hs : Function.Surjective (π₀.comp (fderiv ℝ F 0)) := by
    intro y
    have hy : y.val ∈ D.range := by
      rw [hD]
      change Λ (q y.val) = 0
      rw [show q y.val = 0 from y.property,map_zero]
    obtain ⟨v,hv⟩ := hy
    change D v = y.val at hv
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using h.tendsto (0:ℝ)
    have he : fderiv ℝ F 0 v = D v := by
      apply first_row_line F (hF.differentiableAt one_ne_zero) D B b v
      filter_upwards [ht.eventually hcut] with t h
      apply h
      rw [map_smul,hv,map_smul,show q y.val = 0 from y.property,smul_zero]
    exact ⟨v,by rw [ContinuousLinearMap.comp_apply,he,hv,hπ₀]⟩
  have hc : ContinuousAt (fun x => π₀.comp (fderiv ℝ F x)) 0 :=
    continuousAt_const.clm_comp (hF.continuousAt_fderiv (by simp))
  exact hc.tendsto.eventually (nearby_onto _ hs)

private theorem on_an_ordinary_slice.{v₁, v₂, v₃, v₄}
    {X : Type u} {Y : Type v₁} {V : Type v₂} {W : Type v₃} {P : Type v₄} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : X → Y) (x : X) (hF : DifferentiableAt ℝ F x)
    (π₀ : Y →L[ℝ] W) (hs : Function.Surjective (π₀.comp (fderiv ℝ F x)))
    (R : X →L[ℝ] V) (U : P → X) (γ : P → ℝ → X)
    (hsplit : ∀ z, ∃! p : P, z - U p ∈ R.ker)
    (hγ : ∀ p, γ p 0 = x ∧ HasDerivAt (γ p) (U p) 0 ∧
      ∀ᶠ t in 𝓝 0, π₀ (F (γ p t)) = 0) :
    Function.Surjective ((π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL) := by
  intro y
  obtain ⟨z,hz⟩ := hs y
  obtain ⟨p,hp,_⟩ := hsplit z
  obtain ⟨h₀,h₁,h₂⟩ := hγ p
  have hd : HasDerivAt (fun t => π₀ (F (γ p t))) ((π₀.comp (fderiv ℝ F x)) (U p)) 0 :=
    (π₀.hasFDerivAt.comp x hF.hasFDerivAt).comp_hasDerivAt_of_eq 0 h₁ h₀.symm
  have hu : (π₀.comp (fderiv ℝ F x)) (U p) = 0 :=
    hd.unique ((hasDerivAt_const (0:ℝ) (0:W)).congr_of_eventuallyEq h₂)
  refine ⟨⟨z-U p,hp⟩,?_⟩
  change (π₀.comp (fderiv ℝ F x)) (z-U p) = y
  rw [map_sub,hz,hu,sub_zero]

/-- For this ordinary center, no parameter lift, finite cokernel directions
    or Sard input are needed after the global perturbation has been fixed. -/
private theorem ordinary_window_without_extra_directions.{v₁, v₂, v₃, v₄, v₅}
    {X : Type u} {Y : Type v₁} {V : Type v₂} {W : Type v₃} {P : Type v₄} {Z : Type v₅}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X → Y) (x : X) (hF : DifferentiableAt ℝ F x)
    (π₀ : Y →L[ℝ] W) (hs : Function.Surjective (π₀.comp (fderiv ℝ F x)))
    (R : X →L[ℝ] V) (U : P → X) (γ : P → ℝ → X)
    (hsplit : ∀ z, ∃! p : P, z - U p ∈ R.ker)
    (hγ : ∀ p, γ p 0 = x ∧ HasDerivAt (γ p) (U p) 0 ∧
      ∀ᶠ t in 𝓝 0, π₀ (F (γ p t)) = 0) :
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL
    D.IsFredholm → D.index = 1 →
    ∀ H : R.ker × Z → W, ContDiffAt ℝ 1 H (0,0) →
      (∀ v : R.ker, H (v,0) = π₀ (F (x+v.val))) →
      ∀ᶠ t in 𝓝 ((0:R.ker),(0:Z)),
        let A := (fderiv ℝ H t).comp (ContinuousLinearMap.inl ℝ R.ker Z)
        Function.Surjective A ∧ A.IsFredholm ∧ A.index = 1 := by
  intro D hd hi H hH he
  let _ : CompleteSpace R.ker := R.isClosed_ker.isComplete.completeSpace_coe
  have hs' : Function.Surjective D := on_an_ordinary_slice F x hF π₀ hs R U γ hsplit hγ
  let L := ContinuousLinearMap.inl ℝ R.ker Z
  let A := fun t => (fderiv ℝ H t).comp L
  have hA : A (0,0) = D := by
    let a := fun v : R.ker => x + v.val
    have ha : HasFDerivAt a R.ker.subtypeL 0 := R.ker.subtypeL.hasFDerivAt.const_add x
    have hax : a 0 = x := by simp [a]
    have hf : DifferentiableAt ℝ F (a 0) := by rw [hax]; exact hF
    have hh : HasFDerivAt (fun v : R.ker => π₀ (F (a v)))
        ((π₀.comp (fderiv ℝ F (a 0))).comp R.ker.subtypeL) 0 :=
      (π₀.hasFDerivAt.comp (a 0) hf.hasFDerivAt).comp 0 ha
    rw [hax] at hh
    have hHL : HasFDerivAt H (fderiv ℝ H (0,0)) (L 0) :=
      (hH.differentiableAt one_ne_zero).hasFDerivAt
    have hL : HasFDerivAt (H ∘ L) (A (0,0)) 0 := hHL.comp 0 L.hasFDerivAt
    have eq : H ∘ L = fun v : R.ker => π₀ (F (a v)) := funext he
    rw [eq] at hL
    exact hL.unique hh
  have hc : ContinuousAt A (0,0) :=
    (hH.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have ht : Tendsto A (𝓝 (0,0)) (𝓝 D) := by rw [← hA]; exact hc.tendsto
  filter_upwards [ht.eventually (nearby_onto D hs'),ht.eventually hd.eventually_nhds,
    ht.eventually hd.eventually_nhds_index_eq] with t ht₁ ht₂ ht₃
  exact ⟨ht₁,ht₂,ht₃.trans hi⟩

section
variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private abbrev Good (H : E × Perturbation → Y) (t : E × Perturbation) : Prop :=
  let d := fderiv ℝ H t
  let A := d.comp (ContinuousLinearMap.inl ℝ E Perturbation)
  let B₁ := d.comp (ContinuousLinearMap.inr ℝ E Perturbation)
  let Ck := A.rangeᗮ
  A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
    FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
      ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z

private def window (H : E × Perturbation → Y) (D : Set E) :=
  interior {t | t.1 ∈ D ∧ ContDiffAt ℝ ∞ H t ∧ Good H t}

private theorem match_mem_window
    (f : E → Y) (D : Set E) (ho : IsOpen D) (hs : ContDiffOn ℝ ∞ f D)
    (k : ℕ) (Q₀ : Fin k → Y)
    (hstable : ∀ v ∈ D, let A := fderiv ℝ f v;
      A.IsFredholm ∧ A.index = 1 ∧
        ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ), y = A w + ∑ j, c j • Q₀ j)
    (m : ℕ) (i : Fin m → ℕ) (hinj : Function.Injective i)
    (σ : Fin k → Fin m) (hσ : Function.Injective σ)
    (Q : Fin m → E → Y) (hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) D)
    (v : E) (hv : v ∈ D) (hmatch : ∀ j, Q (σ j) v = Q₀ j) :
    let H := fun t : E × Perturbation => f t.1 + ∑ j, t.2 (i j) • Q j t.1
    (v, (0 : Perturbation)) ∈ window H D := by
  intro H
  obtain ⟨hvf, hvi, hvs⟩ := hstable v hv
  obtain ⟨hm, _, _, _, ha, _, _, hb, _⟩ :=
    disjoint_actual_parameter_coordinates_keep_all_finite_directions_in_one_perturbation
      E Y m i hinj f Q D ho hs hQ k σ hσ Q₀ v hv hmatch hvs
  have he : (fderiv ℝ H (v, 0)).comp (ContinuousLinearMap.inl ℝ E Perturbation) =
      fderiv ℝ f v := ha
  obtain ⟨O', hn, hop, hinc, hsm, hgood⟩ :=
    mixedNeighborhood H (D ×ˢ Set.univ) (ho.prod isOpen_univ) hm
      (v, 0) ⟨hv, Set.mem_univ _⟩ k Q₀
      (by rw [he]; exact hvf) (by rw [he]; exact hvi) (by rw [he]; exact hvs) hb
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset hn fun t ht =>
    ⟨(hinc ht).1, hsm.contDiffAt (hop.mem_nhds ht), hgood t ht⟩

private theorem all_retained_points_at_once [SecondCountableTopology E]
    (H : E × Perturbation → Y) (D : Set E) :
    let O := window H D
    IsOpen O ∧ O ⊆ D ×ˢ (Set.univ : Set Perturbation) ∧
    ContDiffOn ℝ ∞ H O ∧ (∀ t ∈ O, Good H t) ∧
    ∃ G : Set Perturbation, IsGδ G ∧ Dense G ∧
      ∀ p ∈ G, ∀ x : E, (x,p) ∈ O → H (x,p) = 0 →
        Function.Surjective ((fderiv ℝ H (x,p)).comp
          (ContinuousLinearMap.inl ℝ E Perturbation)) := by
  intro O
  have ho : IsOpen O := isOpen_interior
  have h : ∀ t ∈ O, t.1 ∈ D ∧ ContDiffAt ℝ ∞ H t ∧ Good H t :=
    fun _ ht => interior_subset (s := {z : E × Perturbation |
      z.1 ∈ D ∧ ContDiffAt ℝ ∞ H z ∧ Good H z}) ht
  have hs : ContDiffOn ℝ ∞ H O :=
    fun t ht => (h t ht).2.1.contDiffWithinAt
  refine ⟨ho, fun t ht => ⟨(h t ht).1, mem_univ _⟩, hs, fun t ht => (h t ht).2.2, ?_⟩
  let G := {p ∈ (Set.univ : Set Perturbation) | ∀ x : E, (x,p) ∈ O → H (x,p) = 0 →
    Function.Surjective (fderiv ℝ (fun y : E => H (y,p)) x)}
  obtain ⟨hg, hd⟩ := singleChartRegularSet H O Set.univ isOpen_univ
    (mem_univ _) ho hs (by
      intro x p hx _ _
      have hh := (h _ hx).2.2
      exact ⟨hh.1, hh.2.2.2⟩)
  refine ⟨G, hg, fun p => hd (mem_univ p), ?_⟩
  intro p hp x hx hz
  have hh := (h (x,p) hx).2.1
  have he : fderiv ℝ (fun y : E => H (y,p)) x =
      (fderiv ℝ H (x,p)).comp (ContinuousLinearMap.inl ℝ E Perturbation) :=
    ((hh.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)).fderiv
  rw [← he]
  exact hp.2 x hx hz

private theorem common.{v₁} {I : Type v₁} [Countable I] (G : I → Set Perturbation)
    (hg : ∀ i, IsGδ (G i)) (hd : ∀ i, Dense (G i)) :
    ∃ p : ℕ → Perturbation, Tendsto p atTop (𝓝 0) ∧ ∀ i n, p n ∈ G i := by
  have h := dense_iInter_of_Gδ hg hd
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp (h (0 : Perturbation))
  exact ⟨p, ht, fun i n => Set.mem_iInter.mp (hp n) i⟩

end

theorem the_protected_arc_and_one_regular_set_keep_all_retained_points :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E]
      (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (f : E → Y) (D : Set E), IsOpen D → ContDiffOn ℝ ∞ f D →
    ∀ (k : ℕ) (Q₀ : Fin k → Y),
      (∀ v ∈ D, let A := fderiv ℝ f v;
        A.IsFredholm ∧ A.index = 1 ∧
        ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ), y = A w + ∑ j, c j • Q₀ j) →
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → E → Y), (∀ j, ContDiffOn ℝ ∞ (Q j) D) →
    let H := fun t : E × Perturbation => f t.1 + ∑ j, t.2 (i j) • Q j t.1;
    ∃ (O : Set (E × Perturbation)) (G : Set Perturbation),
      IsOpen O ∧ O ⊆ D ×ˢ Set.univ ∧ ContDiffOn ℝ ∞ H O ∧
      (∀ v ∈ D, (∀ j, Q (σ j) v = Q₀ j) → (v, (0 : Perturbation)) ∈ O) ∧
      (∀ t ∈ O,
        let d := fderiv ℝ H t;
        let A := d.comp (ContinuousLinearMap.inl ℝ E Perturbation);
        let B₁ := d.comp (ContinuousLinearMap.inr ℝ E Perturbation);
        let Ck := A.rangeᗮ;
        A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
          FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
            ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z) ∧
      IsGδ G ∧ Dense G ∧
      ∀ p ∈ G, ∀ x : E, (x,p) ∈ O → H (x,p) = 0 →
        Function.Surjective ((fderiv ℝ H (x,p)).comp
          (ContinuousLinearMap.inl ℝ E Perturbation)) := by
  intro E _ _ _ _ Y _ _ _ f D ho hs k Q₀ hstable m i hinj σ hσ Q hQ H
  obtain ⟨hop, hinc, hsm, hgood, G, hg, hd, hreg⟩ := all_retained_points_at_once H D
  refine ⟨window H D, G, hop, hinc, hsm, ?_, hgood, hg, hd, hreg⟩
  intro v hv hmatch
  exact match_mem_window f D ho hs k Q₀ hstable m i hinj σ hσ Q hQ v hv hmatch

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E]
      (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (f : E → Y) (D : Set E), IsOpen D → ContDiffOn ℝ ∞ f D →
    ∀ (k : ℕ) (Q₀ : Fin k → Y),
      (∀ v ∈ D, let A := fderiv ℝ f v;
        A.IsFredholm ∧ A.index = 1 ∧
        ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ), y = A w + ∑ j, c j • Q₀ j) →
    ∀ (m : ℕ) (i : Fin m → ℕ), Function.Injective i →
    ∀ (σ : Fin k → Fin m), Function.Injective σ →
    ∀ (Q : Fin m → E → Y), (∀ j, ContDiffOn ℝ ∞ (Q j) D) →
    let H := fun t : E × Perturbation => f t.1 + ∑ j, t.2 (i j) • Q j t.1;
    ∃ (O : Set (E × Perturbation)) (G : Set Perturbation),
      IsOpen O ∧ O ⊆ D ×ˢ Set.univ ∧ ContDiffOn ℝ ∞ H O ∧
      (∀ v ∈ D, (∀ j, Q (σ j) v = Q₀ j) → (v, (0 : Perturbation)) ∈ O) ∧
      (∀ t ∈ O,
        let d := fderiv ℝ H t;
        let A := d.comp (ContinuousLinearMap.inl ℝ E Perturbation);
        let B₁ := d.comp (ContinuousLinearMap.inr ℝ E Perturbation);
        let Ck := A.rangeᗮ;
        A.IsFredholm ∧ A.index = 1 ∧ Function.Surjective d ∧
          FiniteDimensional ℝ Ck ∧ ∃ T : Ck →L[ℝ] Perturbation,
            ∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z) ∧
      IsGδ G ∧ Dense G ∧
      ∀ p ∈ G, ∀ x : E, (x,p) ∈ O → H (x,p) = 0 →
        Function.Surjective ((fderiv ℝ H (x,p)).comp
          (ContinuousLinearMap.inl ℝ E Perturbation)) := the_protected_arc_and_one_regular_set_keep_all_retained_points.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
