import KnotHolonomy.ProofExecution20261113.OriginalTheClosedScalarRowsAndTheOneDensityTestAlreadyKillEverySignedColumn
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open OriginalTheClosedScalarRowsAndTheOneDensityTestAlreadyKillEverySignedColumn
open OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPuncturedScalarDensityEquationHasOneSmoothRepresentative

private theorem assemble_block
    (μ : Measure V) (Y : V → C)
    (hy : ∀ h : I, MemLp (fun z => (Y z).ofLp h) 2 μ) :
    MemLp Y 2 μ := by
  let e := EuclideanSpace.basisFun I ℝ
  let F := fun (h : I) (z : V) => (Y z).ofLp h • e h
  have hF (h : I) : MemLp (F h) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (e h)).comp_memLp' (hy h)
  have he : (fun z => ∑ h, F h z) = Y := by
    funext z
    exact e.sum_repr (Y z)
  have hm := memLp_finsetSum Finset.univ (f := F) (fun h _ => hF h)
  rw [he] at hm
  exact hm

theorem every_punctured_scalar_density_equation_has_one_smooth_representative :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ r : ℝ, 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A O₀ →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O₀ \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
    let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k
    let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k
    let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0)
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖P z j - signedPrincipal 1 (-1) j‖ ≤ 1 / 16) →
    ∃ t > 0, t < r ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := by
  intro c L hc Z r hr O₀ μ₀ b A hA X hX d hw R Q T P hbox hclose
  let Y : V → C := fun z => WithLp.toLp 2
    (fun h : I => if h.1 = 0 then R h.2 * X z h.2 else 0)
  have hY : MemLp Y 2 μ₀ := by
    apply assemble_block
    intro h
    change MemLp (fun z => if h.1 = 0 then R h.2 * X z h.2 else 0) 2 μ₀
    by_cases hh : h.1 = 0
    · simp only [ite_eq_left hh]
      exact (hX h.2).const_mul (R h.2)
    · simp only [ite_eq_right hh]
      exact MemLp.zero'
  obtain ⟨hP, _, htest⟩ :=
    the_closed_scalar_rows_and_the_one_density_test_already_kill_every_signed_column
      O₀ Z A hA X hw
  have hp := the_punctured_affine_equation_has_one_smooth_representative_across_the_same_axis
    c L hc r hr (-1) (Or.inr rfl) P (fun _ => 0) Y (fun _ => 0)
    hP contDiffOn_const hbox hclose hY MemLp.zero' contDiffOn_const
  specialize hp (by
    intro v hv hvk hvs g a
    have hg := htest v hv hvk hvs
    have ha : a = fun _ => (0 : ℝ) := by
      funext z
      simp [a]
    rw [ha]
    simp only [g, _root_.zero_apply, add_zero, integral_zero]
    exact ⟨hg.1, integrable_zero V ℝ μ₀, hg.2⟩)
  obtain ⟨t, ht, htr, f, hfy, hf, _⟩ := hp.2
  let H := fun (z : V) (i : Fin 4) => R i * (f z).ofLp (0, i)
  refine ⟨t, ht, htr, H, ?_, ?_⟩
  · intro i
    let p : C →L[ℝ] ℝ := EuclideanSpace.proj (0, i)
    exact contDiffOn_const.mul (p.contDiff.comp_contDiffOn hf)
  · filter_upwards [hfy] with z hz
    change f z = Y z at hz
    funext i
    change R i * (f z).ofLp (0, i) = X z i
    rw [hz]
    change R i * (if (0 : Fin 3) = 0 then R i * X z i else 0) = X z i
    by_cases hi : i = 0 <;> simp [R, hi]

private theorem checkedExpected :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ r : ℝ, 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A O₀ →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O₀ \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
    let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k
    let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k
    let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0)
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖P z j - signedPrincipal 1 (-1) j‖ ≤ 1 / 16) →
    ∃ t > 0, t < r ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := every_punctured_scalar_density_equation_has_one_smooth_representative

end KnotHolonomy.ProofExecution20261113.OriginalEveryPuncturedScalarDensityEquationHasOneSmoothRepresentative
