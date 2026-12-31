import KnotHolonomy.ProofExecution20261113.OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource
import Mathlib.Analysis.Quaternion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace ENNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)
open private square_sum from
  KnotHolonomy.ProofExecution20261113.OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalResidualHasFourSquareIntegrableComplexReadings

/- A single summand has two different indices. Its position in the complex
   vector is i, whereas the quaternion being observed is R (coord i).
   The basis index selects a real linear functional on that quaternion. -/

private def place (i : Fin 2 × Fin 2) (e q : Quaternion ℝ) : C4 :=
  ⟪e, q⟫_ℝ • EuclideanSpace.single i (1 : ℂ)

private theorem place_continuous (i : Fin 2 × Fin 2) (e : Quaternion ℝ) :
    Continuous (place i e) := by
  have hc : Continuous (fun q : Quaternion ℝ => ⟪e, q⟫_ℝ) :=
    continuous_const.inner continuous_id
  exact hc.smul (continuous_const (y := EuclideanSpace.single i (1 : ℂ)))

private theorem place_value (i : Fin 2 × Fin 2) (e q : Quaternion ℝ) :
    place i e q i = (⟪e, q⟫_ℝ : ℂ) := by
  change ⟪e, q⟫_ℝ • ((PiLp.single 2 i (1 : ℂ) : C4) i) = _
  rw [PiLp.single_eq_same, Complex.real_smul, mul_one]

private theorem place_other {i r : Fin 2 × Fin 2} (hne : r ≠ i)
    (e q : Quaternion ℝ) : place i e q r = 0 := by
  change ⟪e, q⟫_ℝ • ((PiLp.single 2 i (1 : ℂ) : C4) r) = 0
  rw [PiLp.single_eq_of_ne _ hne, smul_zero]

private theorem place_bound (i : Fin 2 × Fin 2) (e q : Quaternion ℝ)
    (he : ‖e‖ = 1) : ‖place i e q‖ ≤ ‖q‖ := by
  have hs : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin 2 × Fin 2 => ℂ) i (1 : ℂ)).trans norm_one
  calc
    ‖place i e q‖ = ‖⟪e, q⟫_ℝ‖ * ‖EuclideanSpace.single i (1 : ℂ)‖ :=
      norm_smul _ _
    _ = ‖⟪e, q⟫_ℝ‖ := by rw [hs, mul_one]
    _ ≤ ‖e‖ * ‖q‖ := norm_inner_le_norm (𝕜 := ℝ) e q
    _ = ‖q‖ := by rw [he, one_mul]

private theorem component_sum {α : Type} [Fintype α]
    (f : α → C4) (r : Fin 2 × Fin 2) :
    (∑ i : α, f i) r = ∑ i : α, f i r :=
  map_sum (EuclideanSpace.projₗ (𝕜 := ℂ) r) f Finset.univ

section Construction

variable (R : Fin 4 → E4 → Quaternion ℝ)
  (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
  (coord : (Fin 2 × Fin 2) ≃ Fin 4)

-- Use the original physical index k as the index of summation. The
-- inverse equivalence places its value at the correct complex coordinate.
private def summand (l k : Fin 4) (x : E4) : C4 :=
  place (coord.symm k) (b l) (R k x)

private def reading (l : Fin 4) (x : E4) : C4 :=
  ∑ k : Fin 4, summand R b coord l k x

private theorem reading_value (l : Fin 4) (x : E4) (r : Fin 2 × Fin 2) :
    reading R b coord l x r = (⟪b l, R (coord r) x⟫_ℝ : ℂ) := by
  unfold reading
  rw [component_sum, Fintype.sum_eq_single (coord r)]
  · unfold summand
    rw [coord.symm_apply_apply]
    exact place_value r (b l) (R (coord r) x)
  · intro k hk
    have hne : r ≠ coord.symm k := by
      intro hr
      apply hk
      rw [hr, coord.apply_symm_apply]
    exact place_other hne (b l) (R k x)

variable (μ : Measure E4)

private theorem summand_measurable
    (hR : ∀ k, MemLp (R k) 2 μ)
    (l k : Fin 4) :
    AEStronglyMeasurable (summand R b coord l k) μ :=
  (place_continuous (coord.symm k) (b l)).comp_aestronglyMeasurable
    (hR k).aestronglyMeasurable

private theorem summand_bound (l k : Fin 4) (x : E4) :
    ‖summand R b coord l k x‖ ≤ ‖R k x‖ :=
  place_bound (coord.symm k) (b l) (R k x) (b.norm_eq_one l)

private theorem summand_estimate
    (hR : ∀ k, MemLp (R k) 2 μ)
    (l k : Fin 4) :
    MemLp (summand R b coord l k) 2 μ ∧
    (eLpNorm (summand R b coord l k) 2 μ).toReal ≤
      (eLpNorm (R k) 2 μ).toReal := by
  have hm := summand_measurable R b coord μ hR l k
  have hle := summand_bound R b coord l k
  refine ⟨(hR k).of_le hm (Eventually.of_forall hle), ?_⟩
  exact ENNReal.toReal_mono (hR k).eLpNorm_ne_top
    (eLpNorm_mono hm hle)

-- The window is arbitrary. In particular, membership and the bound use
-- the original restricted measure before any singular set is removed.
private theorem reading_estimate
    (hR : ∀ k, MemLp (R k) 2 μ) (l : Fin 4) :
    MemLp (reading R b coord l) 2 μ ∧
    (eLpNorm (reading R b coord l) 2 μ).toReal ≤
      ∑ k : Fin 4, (eLpNorm (R k) 2 μ).toReal := by
  have estimates := summand_estimate R b coord μ hR l
  have hg : ∀ k, MemLp (summand R b coord l k) 2 μ :=
    fun k => (estimates k).1
  obtain ⟨hm, hsum⟩ := square_sum (g := summand R b coord l) hg
  refine ⟨hm, hsum.trans ?_⟩
  exact Finset.sum_le_sum fun k _ => (estimates k).2

private theorem reading_total
    (hR : ∀ k, MemLp (R k) 2 μ) :
    (∀ l, MemLp (reading R b coord l) 2 μ) ∧
    (∑ l : Fin 4, (eLpNorm (reading R b coord l) 2 μ).toReal) ≤
      4 * (∑ k : Fin 4, (eLpNorm (R k) 2 μ).toReal) := by
  have estimates := reading_estimate R b coord μ hR
  refine ⟨fun l => (estimates l).1, ?_⟩
  let E := ∑ k : Fin 4, (eLpNorm (R k) 2 μ).toReal
  calc
    (∑ l : Fin 4, (eLpNorm (reading R b coord l) 2 μ).toReal)
        ≤ ∑ _l : Fin 4, E :=
      Finset.sum_le_sum (fun l _ => (estimates l).2)
    _ = 4 * E := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

end Construction

section Coupling

/- The operator is complex linear, but its displayed entries act by
   *real* scalars. We first convert one contraction with the real input
   coordinate and only then reindex the finite sum by coord. -/

private theorem contract_real_row
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (a z : Fin 4 → ℝ) (u : C4)
    (hu : ∀ i, u i = (z (coord i) : ℂ)) :
    (∑ i : Fin 2 × Fin 2, a (coord i) • u i) =
      ((∑ k : Fin 4, a k * z k : ℝ) : ℂ) := by
  calc
    (∑ i : Fin 2 × Fin 2, a (coord i) • u i) =
        ∑ i : Fin 2 × Fin 2, ((a (coord i) * z (coord i) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hu i, Complex.real_smul, Complex.ofReal_mul]
    _ = ((∑ i : Fin 2 × Fin 2, a (coord i) * z (coord i) : ℝ) : ℂ) :=
      (Complex.ofReal_sum Finset.univ
        (fun i => a (coord i) * z (coord i))).symm
    _ = ((∑ k : Fin 4, a k * z k : ℝ) : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ))
        (Equiv.sum_comp coord (fun k => a k * z k))

variable (R : Fin 4 → E4 → Quaternion ℝ)
  (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
  (coord : (Fin 2 × Fin 2) ≃ Fin 4)
  (h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
  (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)

private theorem operator_component
    (hH : ∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i)
    (l s : Fin 4) (x : E4) (r : Fin 2 × Fin 2) :
    H l s x (reading R b coord s x) r =
      ((∑ i : Fin 4, h l s (coord r) i x * ⟪b s, R i x⟫_ℝ : ℝ) : ℂ) := by
  rw [hH l s x (reading R b coord s x) r]
  exact contract_real_row coord
    (fun i => h l s (coord r) i x)
    (fun i => ⟪b s, R i x⟫_ℝ)
    (reading R b coord s x)
    (reading_value R b coord s x)

private theorem coupled_component
    (hH : ∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i)
    (l : Fin 4) (x : E4) (r : Fin 2 × Fin 2) :
    (∑ s : Fin 4, H l s x (reading R b coord s x)) r =
      ((∑ s : Fin 4, ∑ i : Fin 4, h l s (coord r) i x * ⟪b s, R i x⟫_ℝ : ℝ) : ℂ) := by
  let y : Fin 4 → ℝ :=
    fun s => ∑ i : Fin 4, h l s (coord r) i x * ⟪b s, R i x⟫_ℝ
  calc
    (∑ s : Fin 4, H l s x (reading R b coord s x)) r =
        ∑ s : Fin 4, H l s x (reading R b coord s x) r :=
      component_sum (fun s => H l s x (reading R b coord s x)) r
    _ = ∑ s : Fin 4, (y s : ℂ) :=
      Finset.sum_congr rfl
        (fun s _ => operator_component R b coord h H hH l s x r)
    _ = ((∑ s : Fin 4, y s : ℝ) : ℂ) :=
      (Complex.ofReal_sum Finset.univ y).symm

end Coupling

/-- One choice of readings works on the full window for every family of
lower operators whose entries have the indicated real coordinates. -/
theorem read_residual :
    ∀ (W : Set E4) (R : Fin 4 → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ i, MemLp (R i) 2 (volume.restrict W)) →
    ∃ v : Fin 4 → E4 → C4,
      (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
      (∀ l, MemLp (v l) 2 (volume.restrict W)) ∧
      (∑ l, (eLpNorm (v l) 2 (volume.restrict W)).toReal) ≤
        4 * (∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal) ∧
      ∀ (h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
        (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
      (∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i) →
      ∀ l x r, (∑ s : Fin 4, H l s x (v s x)) r =
        ((∑ s : Fin 4, ∑ i : Fin 4, h l s (coord r) i x * ⟪b s, R i x⟫_ℝ : ℝ) : ℂ) := by
  intro W R b coord hR
  obtain ⟨hmem, hbound⟩ := reading_total R b coord (volume.restrict W) hR
  refine ⟨reading R b coord, reading_value R b coord, hmem, hbound, ?_⟩
  intro h H hH
  exact coupled_component R b coord h H hH

private theorem checkedExpected :
  ∀ (W : Set E4) (R : Fin 4 → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ i, MemLp (R i) 2 (volume.restrict W)) →
    ∃ v : Fin 4 → E4 → C4,
      (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
      (∀ l, MemLp (v l) 2 (volume.restrict W)) ∧
      (∑ l, (eLpNorm (v l) 2 (volume.restrict W)).toReal) ≤
        4 * (∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal) ∧
      ∀ (h : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
        (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
      (∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
        H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i) →
      ∀ l x r, (∑ s : Fin 4, H l s x (v s x)) r =
        ((∑ s : Fin 4, ∑ i : Fin 4, h l s (coord r) i x * ⟪b s, R i x⟫_ℝ : ℝ) : ℂ) := read_residual

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalResidualHasFourSquareIntegrableComplexReadings
