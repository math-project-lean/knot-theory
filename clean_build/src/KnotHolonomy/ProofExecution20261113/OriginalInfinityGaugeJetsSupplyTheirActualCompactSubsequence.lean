import KnotHolonomy.ProofExecution20261113.OriginalH1JetsHaveTheirActualSubcriticalStrongLimit
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeJetsSupplyTheirActualCompactSubsequence

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalH1JetsHaveTheirActualSubcriticalStrongLimit (WeakL2Row)

def ExpectedWholeB2576 : Prop :=
  ∀ (u : ℕ → Lp Matrix2 2 μ) (D : ℕ → Fin 4 → Lp Matrix2 2 μ)
    (g : ℕ → E4 → SU2) (M : ℝ),
    0 ≤ M →
    (∀ n i, WeakL2Row (u n) (D n i) i) →
    (∀ n, ‖u n‖ + ∑ i : Fin 4, ‖D n i‖ ≤ M) →
    (∀ n, (fun x : E4 => u n x) =ᵐ[μ] fun x => (g n x : Matrix2)) →
    ∃ (s : ℕ → ℕ) (v : Lp Matrix2 2 μ) (gLim : E4 → SU2),
      StrictMono s ∧ Tendsto (fun n => u (s n)) atTop (𝓝 v) ∧
      ((fun x : E4 => v x) =ᵐ[μ] fun x => (gLim x : Matrix2)) ∧
      AEMeasurable gLim μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => g (s n) x) atTop (𝓝 (gLim x))) ∧
      ∀ᵐ x ∂μ, ∀ F : V, Tendsto (fun n => actualAd (g (s n) x) F) atTop
        (𝓝 (actualAd (gLim x) F))

private theorem actual_gauge_representative (g : ℕ → E4 → SU2) (v : Lp Matrix2 2 μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => (g n x : Matrix2)) atTop (𝓝 (v x))) :
    ∃ gLim : E4 → SU2, Measurable gLim ∧
      ((fun x : E4 => v x) =ᵐ[μ] fun x => (gLim x : Matrix2)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (gLim x)) := by
  classical
  let S : Set Matrix2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
  have hClosed : IsClosed S := by
    change IsClosed {U : Matrix2 | U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ}
    simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Set.ofPred_and]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  let gLim (x : E4) : SU2 := if hx : v x ∈ S then ⟨v x, hx⟩ else 1
  have hv : Measurable (fun x : E4 => v x) := by
    change Measurable (fun (x : E4) (i j : Fin 2) => v x i j)
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      ((continuous_id.matrix_elem i j).comp_stronglyMeasurable (Lp.stronglyMeasurable v)).measurable
  have hCast : Measurable (fun x : E4 => (gLim x : Matrix2)) := by
    have hRead : (fun x : E4 => (gLim x : Matrix2)) =
        {x : E4 | v x ∈ S}.piecewise (fun x => v x) (fun _ => 1) := by
      funext x
      by_cases hx : v x ∈ S <;> simp [gLim, hx]
    rw [hRead]
    exact hv.piecewise (hv hClosed.measurableSet) measurable_const
  have hEq : (fun x : E4 => v x) =ᵐ[μ] fun x => (gLim x : Matrix2) := by
    filter_upwards [h] with x hx
    have hmem : v x ∈ S :=
      hClosed.mem_of_tendsto hx (Eventually.of_forall fun n => (g n x).property)
    simp [gLim, hmem]
  have hEmbedding : Topology.IsEmbedding (fun U : SU2 => (U : Matrix2)) :=
    Topology.IsEmbedding.subtypeVal
  refine ⟨gLim, hCast.subtype_mk, hEq, ?_⟩
  filter_upwards [h, hEq] with x hx hread
  exact hEmbedding.tendsto_nhds_iff.mpr (hread ▸ hx)

theorem the_same_infinity_gauge_jets_supply_their_actual_compact_subsequence :
    ExpectedWholeB2576 := by
  intro u D g M hM hWeak hBound hRead
  obtain ⟨_, _, hCompact⟩ :=
    OriginalH1JetsHaveTheirActualSubcriticalStrongLimit.the_same_h1_jets_have_their_actual_subcritical_strong_limit.{0,0}
      Matrix2
  obtain ⟨s, _, _, v₂, _, _, hs, _, _, hStrong, hPointwise⟩ :=
    hCompact Unit (fun n _ => u n) (fun n _ => D n) M hM
      (fun n _ i => hWeak n i) (fun n _ => hBound n)
  let v := v₂ ()
  have hMatrix : ∀ᵐ x ∂μ, Tendsto (fun n => (g (s n) x : Matrix2)) atTop (𝓝 (v x)) := by
    filter_upwards [hPointwise, ae_all_iff.mpr fun n => hRead (s n)] with x hx hread
    exact (hx ()).congr' (Eventually.of_forall hread)
  obtain ⟨gLim, hMeas, hLim, hGauge⟩ :=
    actual_gauge_representative (fun n => g (s n)) v hMatrix
  obtain ⟨hInjective, _, hAdd, _, hAd⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  let read : V →ₗ[ℝ] Matrix2 :=
    { toFun := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead
      map_add' := hAdd
      map_smul' := fun _ _ => rfl }
  have hEmbedding : Topology.IsEmbedding read :=
    (LinearMap.isClosedEmbedding_of_injective (f := read) (LinearMap.ker_eq_bot.mpr hInjective)).isEmbedding
  have hCast : Continuous (fun U : SU2 => (U : Matrix2)) := continuous_subtype_val
  refine ⟨s, v, gLim, hs, (hStrong ()).1, hLim, hMeas.aemeasurable, hGauge, ?_⟩
  filter_upwards [hGauge] with x hx
  intro F
  apply hEmbedding.tendsto_nhds_iff.mpr
  change Tendsto
    (fun n => OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (actualAd (g (s n) x) F))
    atTop (𝓝 (OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (actualAd (gLim x) F)))
  simp only [hAd]
  have hCoerced : Tendsto (fun n => (g (s n) x : Matrix2)) atTop (𝓝 (gLim x : Matrix2)) :=
    (hCast.tendsto (gLim x)).comp hx
  have hInverse : Tendsto (fun n => (((g (s n) x)⁻¹ : SU2) : Matrix2)) atTop
      (𝓝 ((((gLim x)⁻¹ : SU2) : Matrix2))) :=
    ((continuous_star : Continuous (star : Matrix2 → Matrix2)).tendsto (gLim x : Matrix2)).comp hCoerced
  exact (hCoerced.mul tendsto_const_nhds).mul hInverse

end KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeJetsSupplyTheirActualCompactSubsequence
