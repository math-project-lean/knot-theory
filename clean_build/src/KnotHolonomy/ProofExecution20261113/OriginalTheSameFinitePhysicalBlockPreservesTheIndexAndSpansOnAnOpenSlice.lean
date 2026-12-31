import KnotHolonomy.ProofExecution20261113.OriginalOneBlockOfParametersAlreadyReadsEveryOtherLocalSummandAtZero
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift
import Mathlib.Analysis.Normed.Operator.Fredholm.Open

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
open KnotHolonomy.ProofExecution20261113.OriginalOneBlockOfParametersAlreadyReadsEveryOtherLocalSummandAtZero

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePhysicalBlockPreservesTheIndexAndSpansOnAnOpenSlice

universe u

section

variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Restrict to the zero parameter section before choosing the open slice. -/
private theorem surjectiveOnSection
    (H : E × Perturbation → Y) (S : Set E) (ho : IsOpen S) (hz : 0 ∈ S)
    (hs : ContDiffOn ℝ ∞ H (S ×ˢ Set.univ))
    (δ : ℝ) (hδ : 0 < δ)
    (hnear : ∀ L : E × Perturbation →L[ℝ] Y,
      ‖L - fderiv ℝ H (0, 0)‖ < δ → Function.Surjective L) :
    ∀ᶠ v in 𝓝 (0 : E), Function.Surjective (fderiv ℝ H (v, 0)) := by
  have hp : IsOpen (S ×ˢ (Set.univ : Set Perturbation)) := ho.prod isOpen_univ
  have hz' : ((0 : E), (0 : Perturbation)) ∈ S ×ˢ Set.univ := ⟨hz, Set.mem_univ _⟩
  have hc : ContinuousAt (fderiv ℝ H) ((0 : E), (0 : Perturbation)) :=
    (hs.continuousOn_fderiv_of_isOpen hp (by simp)).continuousAt (hp.mem_nhds hz')
  have he : ContinuousAt (fun v : E => (v, (0 : Perturbation))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have ht : ContinuousAt (fun v : E => fderiv ℝ H (v, 0)) 0 :=
    ContinuousAt.comp (f := fun v : E => (v, (0 : Perturbation))) hc he
  have hb : ∀ᶠ v in 𝓝 (0 : E), fderiv ℝ H (v, 0) ∈ Metric.ball (fderiv ℝ H (0, 0)) δ :=
    ht.tendsto.eventually (Metric.ball_mem_nhds (fderiv ℝ H (0, 0)) hδ)
  filter_upwards [hb] with v hv
  apply hnear
  exact lt_of_eq_of_lt (dist_eq_norm (fderiv ℝ H (v, 0)) (fderiv ℝ H (0, 0))).symm
    (Metric.mem_ball.mp hv)

/-- Only the original coordinate evaluations are used as coefficients. -/
private theorem stableSpan [CompleteSpace E] [CompleteSpace Y]
    (k : ℕ) (Q : Fin k → Y) (f : E → Y) (S : Set E)
    (ho : IsOpen S) (hz : 0 ∈ S) (hs : ContDiffOn ℝ ∞ f S)
    (hf : (fderiv ℝ f 0).IsFredholm) (hi : (fderiv ℝ f 0).index = 1)
    (H : E × Perturbation → Y)
    (hm : ContDiffOn ℝ ∞ H (S ×ˢ Set.univ))
    (ha : (fderiv ℝ H (0, 0)).comp (ContinuousLinearMap.inl ℝ E Perturbation) =
      fderiv ℝ f 0)
    (hspan : ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ),
      y = fderiv ℝ f 0 w + ∑ j, c j • Q j)
    (hb : ∀ j, ∃ b : Perturbation,
      ((fderiv ℝ H (0, 0)).comp (ContinuousLinearMap.inr ℝ E Perturbation)) b = Q j)
    (heval : ∀ v ∈ S, ∀ w : E × Perturbation,
      fderiv ℝ H (v, 0) w = fderiv ℝ f v w.1 + ∑ j : Fin k, w.2 j.val • Q j) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ U ⊆ S ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ v ∈ U,
        let A := fderiv ℝ f v;
        A.IsFredholm ∧ A.index = 1 ∧
        ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ), y = A w + ∑ j, c j • Q j) := by
  let L := fderiv ℝ H (0, 0)
  let A := L.comp (ContinuousLinearMap.inl ℝ E Perturbation)
  have heq : A = fderiv ℝ f 0 := ha
  have hfa : A.IsFredholm := by rw [heq]; exact hf
  have hsa : ∀ y : Y, ∃ (w : E) (c : Fin k → ℝ),
      y = A w + ∑ j, c j • Q j := by
    rw [heq]
    exact hspan
  obtain ⟨δ, hδ, hnear⟩ :=
    finite_physical_directions_supply_the_same_stable_mixed_parameter_lift
      E Y L hfa k Q hsa hb
  have hsur := surjectiveOnSection H S ho hz hm δ hδ (fun T hT => (hnear T hT).1)
  have hc : ContinuousAt (fderiv ℝ f) 0 :=
    (hs.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hz)
  have hgood : ∀ᶠ v in 𝓝 (0 : E), v ∈ S ∧ (fderiv ℝ f v).IsFredholm ∧
      (fderiv ℝ f v).index = 1 ∧ Function.Surjective (fderiv ℝ H (v, 0)) := by
    filter_upwards [ho.mem_nhds hz, hc.tendsto.eventually hf.eventually_nhds,
      hc.tendsto.eventually hf.eventually_nhds_index_eq, hsur] with v hv hvf hvi hvs
    exact ⟨hv, hvf, hvi.trans hi, hvs⟩
  obtain ⟨U, hu, hou, hzu⟩ := mem_nhds_iff.mp hgood
  have hsub : U ⊆ S := fun _ hv => (hu hv).1
  refine ⟨U, hou, hzu, hsub, hs.mono hsub, ?_⟩
  intro v hv A'
  obtain ⟨hvs, hvf, hvi, hsurj⟩ := hu hv
  refine ⟨hvf, hvi, ?_⟩
  intro y
  obtain ⟨w, hw⟩ := hsurj y
  exact ⟨w.1, fun j => w.2 j.val, hw.symm.trans (heval v hvs w)⟩

end

theorem the_same_finite_physical_block_preserves_the_index_and_spans_on_an_open_slice :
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
        y = A w + ∑ j, c j • Q₀ j) := by
  intro X _ _ _ Y _ _ _ V _ _ _ R q π₀ x F Ω hΩ hx hF B k p z D hf hi hspan Dset Q₀ f
  let : CompleteSpace R.ker := R.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace q.ker := q.isClosed_ker.isComplete.completeSpace_coe
  let Q := fun j (_ : R.ker) => Q₀ j
  have hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) Dset := fun _ => contDiffOn_const
  let H := fun t : R.ker × Perturbation =>
    f t.1 + ∑ j : Fin k, t.2 j.val • Q j t.1
  obtain ⟨ho, _, hzero, hm, _, hmix, ha, _, hb, _⟩ :=
    one_block_of_parameters_already_reads_every_other_local_summand_at_zero
      X Y V R q π₀ x F Ω hΩ hx hF B k p z hspan k Fin.val (fun _ _ h => Fin.ext h)
      id (fun _ _ h => h) Q hQ (fun _ => rfl)
  have hz : (0 : R.ker) ∈ Dset := hzero.1
  let g := fun v : R.ker => x + v.val
  have hg : ContDiff ℝ ∞ g := contDiff_const.add R.ker.subtypeL.contDiff
  have hmaps : Set.MapsTo g Dset Ω := fun _ hv => hv
  have hs : ContDiffOn ℝ ∞ f Dset :=
    π₀.contDiff.comp_contDiffOn (hF.comp hg.contDiffOn hmaps)
  have hder (v : R.ker) (hv : v ∈ Dset) :
      fderiv ℝ f v = (π₀.comp (fderiv ℝ F (g v))).comp R.ker.subtypeL := by
    have hgv : HasFDerivAt g R.ker.subtypeL v :=
      R.ker.subtypeL.hasFDerivAt.const_add x
    have hfv := (hF.contDiffAt (hΩ.mem_nhds (hmaps hv))).differentiableAt (by simp)
    have hdf : HasFDerivAt f ((π₀.comp (fderiv ℝ F (g v))).comp R.ker.subtypeL) v :=
      (π₀.hasFDerivAt.comp (g v) hfv.hasFDerivAt).comp v hgv
    exact hdf.fderiv
  have hc : fderiv ℝ f 0 = D := by
    rw [hder 0 hz, show g 0 = x by simp [g]]
  refine stableSpan k Q₀ f Dset ho hz hs (by rw [hc]; exact hf)
    (by rw [hc]; exact hi) H hm (ha.trans hc.symm) (by rw [hc]; exact hspan) hb ?_
  intro v hv w
  rw [hder v hv]
  have he := (hmix (v, 0) ⟨hv, Set.mem_univ _⟩).2 w
  simpa only [lp.coeFn_zero, Pi.zero_apply, zero_smul, zero_add] using he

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
        y = A w + ∑ j, c j • Q₀ j) := the_same_finite_physical_block_preserves_the_index_and_spans_on_an_open_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFinitePhysicalBlockPreservesTheIndexAndSpansOnAnOpenSlice
