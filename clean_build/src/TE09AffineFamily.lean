import TE09CompactStability
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
Actual affine perturbation families and compact preservation of regular zeros.
The derivative appearing in the conclusion is the `fderiv` of the actual perturbed function.
-/

open Set Topology
open scoped ContDiff

namespace P018.TE09

abbrev AffinePlane := EuclideanSpace ℝ (Fin 2)

noncomputable def affineFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : E → E →L[ℝ] E) (v u : E) : E := f u + A u v

@[simp] theorem affineFamily_zero (f : AffinePlane → AffinePlane)
    (A : AffinePlane → AffinePlane →L[ℝ] AffinePlane) :
    affineFamily f A 0 = f := by
  funext u
  simp [affineFamily]

theorem affineFamily_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {A : E → E →L[ℝ] E} {u : E}
    (hf : DifferentiableAt ℝ f u) (hA : DifferentiableAt ℝ A u) (v : E) :
    HasFDerivAt (affineFamily f A v)
      (fderiv ℝ f u + (fderiv ℝ A u).flip v) u := by
  change HasFDerivAt (f + fun y => A y v)
    (fderiv ℝ f u + (fderiv ℝ A u).flip v) u
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hf.hasFDerivAt.add (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v u))

theorem affineFamily_fderiv {U : Set AffinePlane} (hU : IsOpen U)
    {f : AffinePlane → AffinePlane} {A : AffinePlane → AffinePlane →L[ℝ] AffinePlane}
    (hf : ContDiffOn ℝ ∞ f U) (hA : ContDiffOn ℝ ∞ A U)
    {u : AffinePlane} (hu : u ∈ U) (v : AffinePlane) :
    fderiv ℝ (affineFamily f A v) u = fderiv ℝ f u + (fderiv ℝ A u).flip v := by
  exact (affineFamily_hasFDerivAt
    ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))
    ((hA.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)) v).fderiv

theorem contDiffOn_affineFamily {U : Set AffinePlane}
    {f : AffinePlane → AffinePlane} {A : AffinePlane → AffinePlane →L[ℝ] AffinePlane}
    (hf : ContDiffOn ℝ ∞ f U) (hA : ContDiffOn ℝ ∞ A U) (v : AffinePlane) :
    ContDiffOn ℝ ∞ (affineFamily f A v) U := by
  exact hf.add (hA.clm_apply contDiffOn_const)

theorem continuousOn_affineFamily {U : Set AffinePlane}
    {f : AffinePlane → AffinePlane} {A : AffinePlane → AffinePlane →L[ℝ] AffinePlane}
    (hf : ContinuousOn f U) (hA : ContinuousOn A U) :
    ContinuousOn (fun q : AffinePlane × AffinePlane => affineFamily f A q.2 q.1)
      (U ×ˢ Set.univ) := by
  have hfst : Set.MapsTo (Prod.fst : AffinePlane × AffinePlane → AffinePlane)
      (U ×ˢ Set.univ) U := fun _ h => h.1
  exact (hf.comp continuous_fst.continuousOn hfst).add
    ((hA.comp continuous_fst.continuousOn hfst).clm_apply continuous_snd.continuousOn)

theorem continuousOn_affineFamily_fderiv {U : Set AffinePlane} (hU : IsOpen U)
    {f : AffinePlane → AffinePlane} {A : AffinePlane → AffinePlane →L[ℝ] AffinePlane}
    (hf : ContDiffOn ℝ ∞ f U) (hA : ContDiffOn ℝ ∞ A U) :
    ContinuousOn
      (fun q : AffinePlane × AffinePlane => fderiv ℝ (affineFamily f A q.2) q.1)
      (U ×ˢ Set.univ) := by
  have hfst : Set.MapsTo (Prod.fst : AffinePlane × AffinePlane → AffinePlane)
      (U ×ˢ Set.univ) U := fun _ h => h.1
  have hdf := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp
    continuous_fst.continuousOn hfst
  have hdA := (hA.continuousOn_fderiv_of_isOpen hU (by simp)).comp
    continuous_fst.continuousOn hfst
  have hflip : ContinuousOn
      (fun q : AffinePlane × AffinePlane => (fderiv ℝ A q.1).flip)
      (U ×ˢ Set.univ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ AffinePlane AffinePlane AffinePlane).continuous.comp_continuousOn hdA
  apply (hdf.add (hflip.clm_apply continuous_snd.continuousOn)).congr
  intro q hq
  exact affineFamily_fderiv hU hf hA hq.1 q.2

theorem affinePlane_bijective_iff_det_ne_zero (L : AffinePlane →L[ℝ] AffinePlane) :
    Function.Bijective L ↔ L.det ≠ 0 := by
  change Function.Bijective (L : AffinePlane →ₗ[ℝ] AffinePlane) ↔
    LinearMap.det (L : AffinePlane →ₗ[ℝ] AffinePlane) ≠ 0
  exact (Module.End.isUnit_iff _).symm.trans
    ((LinearMap.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)

/-- Every zero of the actual affine perturbation on `K` remains regular for all sufficiently
small parameters, starting only from smooth `f`, smooth `A`, and regularity of `f` on `K`. -/
theorem compact_affineFamily_regular_stability {U K : Set AffinePlane}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : AffinePlane → AffinePlane} {A : AffinePlane → AffinePlane →L[ℝ] AffinePlane}
    (hf : ContDiffOn ℝ ∞ f U) (hA : ContDiffOn ℝ ∞ A U)
    (hregular : ∀ u ∈ K, f u = 0 → Function.Bijective (fderiv ℝ f u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : AffinePlane, ‖v‖ < ε →
      ∀ u ∈ K, affineFamily f A v u = 0 →
        Function.Bijective (fderiv ℝ (affineFamily f A v) u) := by
  let F : K × AffinePlane → AffinePlane := fun q => affineFamily f A q.2 q.1
  let B : K × AffinePlane → AffinePlane →L[ℝ] AffinePlane :=
    fun q => fderiv ℝ (affineFamily f A q.2) q.1
  have hinclusion : Continuous (fun q : K × AffinePlane => ((q.1 : AffinePlane), q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmaps : ∀ q : K × AffinePlane,
      ((q.1 : AffinePlane), q.2) ∈ U ×ˢ (Set.univ : Set AffinePlane) :=
    fun q => ⟨hKU q.1.property, Set.mem_univ _⟩
  have hF : Continuous F :=
    (continuousOn_affineFamily hf.continuousOn hA.continuousOn).comp_continuous hinclusion hmaps
  have hB : Continuous B :=
    (continuousOn_affineFamily_fderiv hU hf hA).comp_continuous hinclusion hmaps
  have hzero : ∀ p : K, F (p, 0) = 0 → (B (p, 0)).det ≠ 0 := by
    intro p hp
    change affineFamily f A 0 p = 0 at hp
    change (fderiv ℝ (affineFamily f A 0) p).det ≠ 0
    rw [affineFamily_zero] at hp ⊢
    exact (affinePlane_bijective_iff_det_ne_zero _).mp (hregular p p.property hp)
  obtain ⟨ε, hε, h⟩ := compact_subtype_zero_det_stability hK hF hB hzero
  refine ⟨ε, hε, ?_⟩
  intro v hv u hu hz
  apply (affinePlane_bijective_iff_det_ne_zero _).mpr
  exact h ⟨u, hu⟩ v hv hz

/-- Finitely many already-treated compact charts admit one common positive parameter radius. -/
theorem finite_uniform_ball {ι V : Type*} [NormedAddCommGroup V]
    (t : Finset ι) (Good : ι → V → Prop)
    (h : ∀ i ∈ t, ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, ‖v‖ < ε → Good i v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, ‖v‖ < ε → ∀ i ∈ t, Good i v := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ _ i hi => False.elim (Finset.notMem_empty i hi)⟩
  | @insert i t hit ih =>
    obtain ⟨ε, hε, hprevious⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨δ, hδ, hnext⟩ := h i (Finset.mem_insert_self i t)
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro v hv j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hnext v (lt_of_lt_of_le hv (min_le_right ε δ))
    · exact hprevious v (lt_of_lt_of_le hv (min_le_left ε δ)) j hj

end P018.TE09

#print axioms P018.TE09.compact_affineFamily_regular_stability
#print axioms P018.TE09.finite_uniform_ball
