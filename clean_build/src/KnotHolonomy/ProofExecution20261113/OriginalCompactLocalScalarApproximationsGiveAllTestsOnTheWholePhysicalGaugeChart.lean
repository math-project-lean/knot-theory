import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open PositiveWeakJetLimits
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart

theorem local_l2_limits_with_the_same_partial_integration_by_parts_give_the_whole_original_chart_identity :
  let X := Model 4
    let m := fun K : Set X => (volume : Measure X).restrict K
    let Local := fun (K : Set X) (u : ℕ → X → ℝ) (f : X → ℝ) =>
      (∀ n, MemLp (u n) 2 (m K)) ∧ MemLp f 2 (m K) ∧
        Tendsto (fun n => eLpNorm (fun z => u n z - f z) 2 (m K)) atTop (𝓝 0)
    ∀ (U : Set X) (v : X) (f g : X → ℝ),
      let IBP := fun (D : Set X) (a b : X → ℝ) =>
        ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
          (∫ z, b z * φ z) = -(∫ z, a z * fderiv ℝ φ z v)
      (∀ z ∈ U, ∃ K : Set X, IsCompact K ∧ z ∈ interior K ∧ K ⊆ U ∧
        ∃ u w : ℕ → X → ℝ, Local K u f ∧ Local K w g ∧ ∀ n, IBP K (u n) (w n)) →
      CovariantWeakSobolev.LocallyL2 U f ∧ CovariantWeakSobolev.LocallyL2 U g ∧ IBP U f g := by
  classical
  intro X m Local U v f g IBP h
  have pair (K : Set X) (hK : IsCompact K) (u : ℕ → X → ℝ) (a t : X → ℝ)
      (hu : Local K u a) (ht : Continuous t) (hs : Function.support t ⊆ K) :
      Tendsto (fun n => ∫ z, u n z * t z) atTop (𝓝 (∫ z, a z * t z)) := by
    have hl := l2_scalar_pairing_limit (m K) u a t hu.1 hu.2.1
      (continuousOn_compact_memLp K hK t ht.continuousOn) hu.2.2
    have eqs : (fun n => ∫ z, u n z * t z) =
        (fun n => ∫ z, u n z * t z ∂(m K)) :=
      funext fun n => integral_mul_eq_restrict_of_support K hK (u n) t hs
    have eqL : (∫ z, a z * t z) = ∫ z, a z * t z ∂(m K) :=
      integral_mul_eq_restrict_of_support K hK a t hs
    rw [eqs, eqL]
    exact hl
  have patch (i : ↥U) : ∃ K : Set X, IsCompact K ∧ i.val ∈ interior K ∧
      MemLp f 2 (m K) ∧ MemLp g 2 (m K) ∧ IBP K f g := by
    obtain ⟨K, hc, hi, _, u, w, hu, hw, he⟩ := h i i.property
    refine ⟨K, hc, hi, hu.2.1, hw.2.1, ?_⟩
    intro t ht hct hs
    have hl := pair K hc w g t hw ht.continuous ((subset_tsupport t).trans hs)
    have hr := pair K hc u f (fun z => fderiv ℝ t z v) hu
      ((ht.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))
    exact tendsto_nhds_unique hl (hr.neg.congr (fun n => (he n t ht hct hs).symm))
  choose K hc hi hf hg he using patch
  let O : ↥U → Set X := fun i => interior (K i)
  have ho : ∀ i, IsOpen (O i) := fun _ => isOpen_interior
  have cover : U ⊆ ⋃ i, O i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩
  have glue (a : X → ℝ) (ha : ∀ i, MemLp a 2 (m (K i))) :
      CovariantWeakSobolev.LocallyL2 U a := by
    have finiteLp (s : Finset ↥U) : MemLp a 2 (m (⋃ i ∈ s, O i)) := by
      induction s using Finset.induction_on with
      | empty => simp [m]
      | @insert i s _ ih =>
        rw [Finset.set_biUnion_insert]
        have hu : MemLp a 2 (m (O i)) :=
          (ha i).mono_measure (Measure.restrict_mono_set _ interior_subset)
        have hm : AEStronglyMeasurable a (m (O i ∪ ⋃ j ∈ s, O j)) :=
          aestronglyMeasurable_union_iff.mpr ⟨hu.aestronglyMeasurable, ih.aestronglyMeasurable⟩
        apply (memLp_two_iff_integrable_sq hm).mpr
        exact IntegrableOn.union (f := fun z => a z ^ 2) (μ := volume)
          (s := O i) (t := ⋃ j ∈ s, O j)
          ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu)
          ((memLp_two_iff_integrable_sq ih.aestronglyMeasurable).mp ih)
    intro C hC hs
    obtain ⟨s, hsub⟩ := hC.elim_finite_subcover O ho (hs.trans cover)
    exact (finiteLp s).mono_measure (Measure.restrict_mono_set _ hsub)
  refine ⟨glue f hf, glue g hg, ?_⟩
  intro t ht hct hs
  have hcT : IsCompact (tsupport t) := hct
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X)
    hcT.isClosed O ho (hs.trans cover)
  let hfin := ρ.locallyFinite.finite_nonempty_inter_compact hcT
  let s := hfin.toFinset
  let p : ↥U → X → ℝ := fun i z => ρ i z * t z
  have hp (i : ↥U) : ContDiff ℝ ∞ (p i) := by
    have hri : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact hri.mul ht
  have hpc (i : ↥U) : HasCompactSupport (p i) := by
    change HasCompactSupport ((⇑(ρ i)) * t)
    exact hct.mul_left
  have hps (i : ↥U) : tsupport (p i) ⊆ K i := by
    change tsupport ((⇑(ρ i)) * t) ⊆ K i
    exact (tsupport_mul_subset_left (f := ⇑(ρ i)) (g := t)).trans ((hρ i).trans interior_subset)
  have splitT : t = fun z => ∑ i ∈ s, p i z := by
    funext z
    by_cases hz : z ∈ tsupport t
    · have hsum : ∑ i ∈ s, ρ i z = 1 := by
        calc
          _ = ∑ᶠ i, ρ i z := (finsum_eq_sum_of_support_subset (fun i => ρ i z) (by
            intro i hi'
            exact hfin.mem_toFinset.mpr ⟨z, mem_support.mpr (mem_support.mp hi'), hz⟩)).symm
          _ = 1 := ρ.sum_eq_one hz
      simp only [p, ← Finset.sum_mul, hsum, one_mul]
    · simp [p, image_eq_zero_of_notMem_tsupport hz]
  have splitD (z : X) : fderiv ℝ t z v = ∑ i ∈ s, fderiv ℝ (p i) z v := by
    rw [splitT, fderiv_fun_sum (fun i _ => ((hp i).differentiable (by simp)).differentiableAt),
      sum_apply]
  have hL (i : ↥U) : Integrable (fun z => g z * p i z) :=
    global_product_integrable_of_compact (K i) g (p i) (hg i)
      (continuousOn_compact_memLp _ (hc i) _ (hp i).continuous.continuousOn)
      ((subset_tsupport _).trans (hps i))
  have hR (i : ↥U) : Integrable (fun z => f z * fderiv ℝ (p i) z v) :=
    global_product_integrable_of_compact (K i) f (fun z => fderiv ℝ (p i) z v) (hf i)
      (continuousOn_compact_memLp _ (hc i) _
        (((hp i).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn)
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans (hps i)))
  have sl : (∫ z, g z * t z) = ∑ i ∈ s, ∫ z, g z * p i z := by
    rw [splitT]
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum s (fun i _ => hL i)
  have sr : (∫ z, f z * fderiv ℝ t z v) =
      ∑ i ∈ s, ∫ z, f z * fderiv ℝ (p i) z v := by
    simp_rw [splitD, Finset.mul_sum]
    exact integral_finsetSum s (fun i _ => hR i)
  rw [sl, sr, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => he i (p i) (hp i) (hpc i) (hps i)

end KnotHolonomy.ProofExecution20261113.OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart
