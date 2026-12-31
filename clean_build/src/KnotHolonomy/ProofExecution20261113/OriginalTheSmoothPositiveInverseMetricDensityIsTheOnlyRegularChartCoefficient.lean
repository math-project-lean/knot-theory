import KnotHolonomy.ProofExecution20261113.OriginalOnlyTwoOrdinaryWeakRowsOnOneClosedBallAreNeededForScalarRegularity

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient

private theorem smooth_det {K : Set V} {g : V → G4}
    (hg : ContDiffOn ℝ ∞ g K) : ContDiffOn ℝ ∞ (fun x => (g x).det) K := by
  simp_rw [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hg (σ i))) i

private theorem smooth_adjugate {K : Set V} {g : V → G4}
    (hg : ContDiffOn ℝ ∞ g K) : ContDiffOn ℝ ∞ (fun x => (g x).adjugate) K := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply smooth_det (g := fun x => (g x).updateRow j (Pi.single i (1 : ℝ)))
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  by_cases h : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using (contDiffOn_pi.mp (contDiffOn_pi.mp hg r) s)

private theorem smooth_inverse {K : Set V} {g : V → G4}
    (hg : ContDiffOn ℝ ∞ g K) (hpos : ∀ x ∈ K, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) K := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((smooth_det hg).inv (fun x hx => (hpos x hx).det_pos.ne')).smul (smooth_adjugate hg)

theorem the_smooth_positive_inverse_metric_density_is_the_only_regular_chart_coefficient :
  ∀ (x : V) (r : ℝ), 0 < r →
    let K := Metric.closedBall x r
    ∀ (G : V → G4) (ρ : V → ℝ), ContDiffOn ℝ ∞ G K →
    (∀ z ∈ K, (G z).PosDef) → ContDiffOn ℝ ∞ ρ K → 0 < ρ x →
    ∀ (X : V → Fin 4 → ℝ),
    (∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict K)) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (ψ : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ ψ z (b j)
    (∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
      (∀ i j : Fin 4, Integrable (fun z => X z j * d ψ i z) ∧
        (∫ z, X z j * d ψ i z) = ∫ z, X z i * d ψ j z) ∧
      (let g := fun z => ρ z * (∑ j, ∑ i, (G z)⁻¹ j i * X z i * d ψ j z);
       Integrable g (volume.restrict K) ∧ (∫ z in K, g z) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := by
  intro x r hr K G ρ hG hp hρ hρx X hX b d hw
  let A : V → G4 := fun z => ρ z • (G z)⁻¹
  have hA : ContDiffOn ℝ ∞ A K := hρ.smul (smooth_inverse hG hp)
  have hAx : (A x).PosDef := (hp x (Metric.mem_closedBall_self hr.le)).inv.smul hρx
  refine OriginalOnlyTwoOrdinaryWeakRowsOnOneClosedBallAreNeededForScalarRegularity.only_two_ordinary_weak_rows_on_one_closed_ball_are_needed_for_scalar_regularity
    x r hr A X hA hAx hX ?_
  intro ψ hψ hc hs
  obtain ⟨hcurl, hdiv⟩ := hw ψ hψ hc hs
  refine ⟨hcurl, ?_⟩
  have heq : (fun z => ∑ j, ∑ i, A z j i * X z i * d ψ j z) =
      (fun z => ρ z * (∑ j, ∑ i, (G z)⁻¹ j i * X z i * d ψ j z)) := by
    funext z
    simp only [A, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  exact (congrArg (fun f : V → ℝ => Integrable f (volume.restrict K) ∧
    (∫ z in K, f z) = 0) heq).mpr hdiv

private theorem checkedExpected :
  ∀ (x : V) (r : ℝ), 0 < r →
    let K := Metric.closedBall x r
    ∀ (G : V → G4) (ρ : V → ℝ), ContDiffOn ℝ ∞ G K →
    (∀ z ∈ K, (G z).PosDef) → ContDiffOn ℝ ∞ ρ K → 0 < ρ x →
    ∀ (X : V → Fin 4 → ℝ),
    (∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict K)) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (ψ : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ ψ z (b j)
    (∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
      (∀ i j : Fin 4, Integrable (fun z => X z j * d ψ i z) ∧
        (∫ z, X z j * d ψ i z) = ∫ z, X z i * d ψ j z) ∧
      (let g := fun z => ρ z * (∑ j, ∑ i, (G z)⁻¹ j i * X z i * d ψ j z);
       Integrable g (volume.restrict K) ∧ (∫ z in K, g z) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := the_smooth_positive_inverse_metric_density_is_the_only_regular_chart_coefficient

end KnotHolonomy.ProofExecution20261113.OriginalTheSmoothPositiveInverseMetricDensityIsTheOnlyRegularChartCoefficient
