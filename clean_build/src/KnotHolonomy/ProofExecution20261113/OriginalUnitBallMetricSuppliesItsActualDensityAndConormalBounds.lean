import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricHasItsActualConormalDensity
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds

private abbrev E4 := S4StereographicMetric.E4
private abbrev C := Metric.closedBall (0 : E4) 1
private abbrev SphereSet := Metric.sphere (0 : E4) 1
private abbrev S := ↥SphereSet
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private def coordinates (x : E4) (i : Fin 4) : ℝ := x i

private theorem smooth_coordinates (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => coordinates x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem sphere_coordinates_ne_zero (θ : S) : coordinates (θ : E4) ≠ 0 := by
  intro h
  have hx : (θ : E4) = 0 := PiLp.ext fun i => congrFun h i
  have hd : dist (θ : E4) 0 = 1 := θ.property
  rw [hx, dist_self] at hd
  exact zero_ne_one hd

private theorem smooth_product {I : Type*} (f : I → E4 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (s : Finset I) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => (1 : ℝ)))
  | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using (hf i).mul ih

private theorem smooth_sum {I : Type*} (f : I → E4 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (s : Finset I) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => (0 : ℝ)))
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hf i).add ih

private theorem smooth_det {r : ℕ} (g : E4 → Matrix (Fin r) (Fin r) ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) :
    ContDiff ℝ ∞ (fun x => (g x).det) := by
  classical
  simp only [Matrix.det_apply']
  apply smooth_sum
  intro σ
  exact contDiff_const.mul (smooth_product (fun i x => g x (σ i) i)
    (fun i => hg (σ i) i) Finset.univ)

private theorem smooth_adjugate (g : E4 → M4)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x => (g x).adjugate i j) := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact contDiff_const.mul
    (smooth_det (fun x => (g x).submatrix j.succAbove i.succAbove)
      (fun a b => hg (j.succAbove a) (i.succAbove b)))

private theorem adjugate_eq_det_smul_inv (A : M4) (hA : A.PosDef) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA.det_pos.ne', one_smul]

private def conormalQuadratic (g : E4 → M4) (x : E4) : ℝ :=
  dotProduct (coordinates x) ((g x).adjugate.mulVec (coordinates x))

private theorem smooth_quadratic (g : E4 → M4)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) :
    ContDiff ℝ ∞ (conormalQuadratic g) := by
  change ContDiff ℝ ∞ (fun x => dotProduct (coordinates x) ((g x).adjugate.mulVec (coordinates x)))
  simp only [Matrix.mulVec, dotProduct]
  apply smooth_sum
  intro i
  apply (smooth_coordinates i).mul
  apply smooth_sum
  intro j
  exact (smooth_adjugate g hg i j).mul (smooth_coordinates j)

private theorem quadratic_at_sphere (g : E4 → M4)
    (hg : ∀ x ∈ C, (g x).PosDef) (θ : S) :
    conormalQuadratic g (θ : E4) = (g (θ : E4)).det *
      dotProduct (coordinates (θ : E4)) (((g (θ : E4))⁻¹).mulVec (coordinates (θ : E4))) := by
  unfold conormalQuadratic
  rw [adjugate_eq_det_smul_inv _ (hg _ (Metric.sphere_subset_closedBall θ.property)),
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem positive_quadratic_at_sphere (g : E4 → M4)
    (hg : ∀ x ∈ C, (g x).PosDef) (θ : S) : 0 < conormalQuadratic g (θ : E4) := by
  have h := hg (θ : E4) (Metric.sphere_subset_closedBall θ.property)
  rw [quadratic_at_sphere g hg θ]
  refine mul_pos h.det_pos ?_
  simpa only [star_trivial] using h.inv.dotProduct_mulVec_pos (sphere_coordinates_ne_zero θ)

private theorem positive_sqrt_extension (s : Set E4) (hs : IsCompact s)
    (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x ∈ s, 0 < f x) :
    ∃ F : E4 → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < F x) ∧ EqOn F (fun x => Real.sqrt (f x)) s := by
  obtain ⟨a, ha, hLower⟩ := hs.exists_forall_le' hf.continuous.continuousOn hp
  let δ : ℝ := a / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let clamp : ℝ → ℝ := fun x => δ + (x - δ) * Real.smoothTransition ((x - δ) / δ)
  have hSmoothClamp : ContDiff ℝ ∞ clamp := by
    have hSub : ContDiff ℝ ∞ (fun x : ℝ => x - δ) := contDiff_id.sub contDiff_const
    have hArg : ContDiff ℝ ∞ (fun x : ℝ => (x - δ) / δ) := hSub.div_const δ
    exact contDiff_const.add (hSub.mul (Real.smoothTransition.contDiff.comp hArg))
  have hPosClamp (x : ℝ) : 0 < clamp x := by
    unfold clamp
    by_cases hx : x ≤ δ
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le),
        mul_zero, add_zero]
      exact hδ
    · exact add_pos_of_pos_of_nonneg hδ
        (mul_nonneg (sub_nonneg.mpr ((lt_of_not_ge hx).le)) (Real.smoothTransition.nonneg _))
  have hRealClamp (x : ℝ) (hx : a ≤ x) : clamp x = x := by
    have hOne : 1 ≤ (x - δ) / δ := (le_div_iff₀ hδ).2 (by dsimp [δ]; linarith)
    simp only [clamp, Real.smoothTransition.one_of_one_le hOne, mul_one]
    ring
  have hComp := hSmoothClamp.comp hf
  exact ⟨fun x => Real.sqrt (clamp (f x)), hComp.sqrt (fun x => (hPosClamp _).ne'),
    fun x => Real.sqrt_pos.2 (hPosClamp _), fun x hx => congrArg Real.sqrt (hRealClamp _ (hLower x hx))⟩

private theorem compact_positive_bounds (s : Set E4) (hs : IsCompact s)
    (f : E4 → ℝ) (hf : Continuous f) (hp : ∀ x ∈ s, 0 < f x) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ ∀ x ∈ s, m ≤ f x ∧ f x ≤ M := by
  obtain ⟨m, hm, hl⟩ := hs.exists_forall_le' hf.continuousOn hp
  obtain ⟨M, hu⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨m, max 0 M, hm, le_max_left _ _, fun x hx => ⟨hl x hx, ?_⟩⟩
  exact (le_abs_self _).trans ((hu x hx).trans (le_max_right _ _))

private theorem finite_compact_bounds {I : Type*} [Fintype I]
    (f : I → E4 → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ i, |f i x| ≤ M := by
  classical
  have hBound (i : I) : ∃ M, ∀ x ∈ C, ‖f i x‖ ≤ M :=
    (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn (hf i).continuousOn
  choose M hM using hBound
  refine ⟨∑ i : I, max 0 (M i), Finset.sum_nonneg (fun i _ => le_max_left _ _), ?_⟩
  intro x hx i
  refine (hM i x hx).trans ((le_max_right 0 (M i)).trans ?_)
  exact Finset.single_le_sum (f := fun j => max 0 (M j))
    (fun j _ => le_max_left _ _) (Finset.mem_univ i)

private theorem conormal_identities (θ : S) (A : M4) (hA : A.PosDef) :
    let u := coordinates (θ : E4)
    let d := Real.sqrt (dotProduct u (A⁻¹.mulVec u))
    let n := d⁻¹ • (A⁻¹.mulVec u)
    let β := Real.sqrt A.det * d
    let G := Real.sqrt A.det • A⁻¹
    dotProduct n (A.mulVec n) = 1 ∧ 0 < dotProduct u n ∧
      β • n = G.mulVec u ∧ ∀ j : Fin 4, ∑ i : Fin 4, u i * G i j = β * n j := by
  let hFrame := KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricHasItsActualConormalDensity.the_same_unit_ball_p3_metric_has_its_actual_conormal_density
  obtain ⟨_, _, Q, _, hQ, hLast⟩ := hFrame.2 θ
  have hOld := hFrame.1 A Q hA hQ
  dsimp only at hOld ⊢
  have hCoord : (fun i : Fin 4 => Q i (Fin.last 3)) = coordinates (θ : E4) := funext hLast
  rw [hCoord] at hOld
  obtain ⟨_, _, _, hBeta, hUnit, hOut, _, hFlux, _⟩ := hOld
  rw [hBeta] at hFlux
  refine ⟨hUnit, hOut, hFlux, ?_⟩
  intro j
  have hInvSymm : (A⁻¹).transpose = A⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hSymm (i : Fin 4) : A⁻¹ i j = A⁻¹ j i :=
    (congrArg (fun M : M4 => M i j) hInvSymm).symm
  have hRow := congrFun hFlux j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hRow ⊢
  rw [hRow]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.smul_apply, Matrix.smul_apply, hSymm i, mul_comm (coordinates (θ : E4) i)]

theorem the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds :
  let E4 := S4StereographicMetric.E4
  let B := Metric.ball (0 : E4) 1
  let C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ C, (g x).PosDef) →
    ∃ (ρ : E4 → ℝ) (β : S → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
      (n : S → Fin 4 → ℝ) (mρ Mρ mβ Mβ Lβ K m₀ m₁ : ℝ),
      ContDiff ℝ ∞ ρ ∧ Measurable β ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (0 < mρ ∧ 0 ≤ Mρ ∧ 0 < mβ ∧ 0 ≤ Mβ ∧ 0 ≤ Lβ ∧ 0 < K ∧ 0 ≤ m₀ ∧ 0 ≤ m₁) ∧
      (∀ x ∈ C, ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹ ∧ mρ ≤ ρ x ∧ ρ x ≤ Mρ) ∧
      (∀ θ : S,
        let x : E4 := θ
        let u := fun i : Fin 4 => x i
        let d := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
        β θ = ρ x * d ∧ n θ = d⁻¹ • ((g x)⁻¹).mulVec u ∧
        mβ ≤ β θ ∧ β θ ≤ Mβ ∧
        dotProduct (n θ) ((g x).mulVec (n θ)) = 1 ∧
        0 < dotProduct u (n θ) ∧
        β θ • n θ = (G x).mulVec u ∧
        ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
      (∀ x y : S, |β y - β x| ≤ Lβ * dS x y) ∧
      (∀ x : S,
        Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
        (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ K) ∧
      (∀ x ∈ C, ∀ i j : Fin 4, |G x i j| ≤ m₀) ∧
      ∀ x ∈ C, ∀ i j k : Fin 4, |fderiv ℝ (fun y => G y i j) x (b k)| ≤ m₁ := by
  dsimp only
  intro g hg hSPD
  let hC := isCompact_closedBall (0 : E4) 1
  let hS := isCompact_sphere (0 : E4) 1
  obtain ⟨ρ, hρ, hρPos, hρFormula⟩ := positive_sqrt_extension C hC
    (fun x => (g x).det) (smooth_det g hg) (fun x hx => (hSPD x hx).det_pos)
  obtain ⟨βExt, hβExt, hβPos, hβExtFormula⟩ :=
    positive_sqrt_extension SphereSet hS (conormalQuadratic g) (smooth_quadratic g hg)
      (fun x hx => positive_quadratic_at_sphere g hSPD ⟨x, hx⟩)
  let β : S → ℝ := fun θ => βExt (θ : E4)
  let d : S → ℝ := fun θ => Real.sqrt
    (dotProduct (coordinates (θ : E4)) (((g (θ : E4))⁻¹).mulVec (coordinates (θ : E4))))
  let n : S → Fin 4 → ℝ := fun θ => (d θ)⁻¹ • ((g (θ : E4))⁻¹).mulVec (coordinates (θ : E4))
  let G : E4 → M4 := fun x => (ρ x)⁻¹ • (g x).adjugate
  have hβFormula (θ : S) : β θ = ρ (θ : E4) * d θ := by
    let x : E4 := θ
    have hx : x ∈ C := Metric.sphere_subset_closedBall θ.property
    have hρx : ρ x = Real.sqrt (g x).det := hρFormula hx
    calc
      β θ = Real.sqrt (conormalQuadratic g x) := hβExtFormula θ.property
      _ = Real.sqrt (g x).det * d θ := by
        rw [quadratic_at_sphere g hSPD θ, Real.sqrt_mul (hSPD x hx).det_pos.le]
      _ = ρ x * d θ := congrArg (fun r => r * d θ) hρx.symm
  have hGSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => G x i j) :=
    (hρ.inv (fun x => (hρPos x).ne')).mul (smooth_adjugate g hg i j)
  have hGFormula (x : E4) (hx : x ∈ C) : G x = ρ x • (g x)⁻¹ := by
    change (ρ x)⁻¹ • (g x).adjugate = _
    have hSq : (ρ x) ^ 2 = (g x).det := by
      rw [hρFormula hx, Real.sq_sqrt (hSPD x hx).det_pos.le]
    rw [adjugate_eq_det_smul_inv _ (hSPD x hx), smul_smul, ← hSq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ (hρPos x).ne', one_mul]
  obtain ⟨mρ, Mρ, hmρ, hMρ, hρBounds⟩ := compact_positive_bounds C hC ρ hρ.continuous
    (fun x _ => hρPos x)
  obtain ⟨mβ, Mβ, hmβ, hMβ, hβBounds⟩ := compact_positive_bounds SphereSet hS βExt hβExt.continuous
    (fun x _ => hβPos x)
  obtain ⟨L, hL⟩ := hC.exists_bound_of_continuousOn
    (hβExt.continuous_fderiv (by simp)).continuousOn
  let Lβ := max 0 L
  have hLβ : 0 ≤ Lβ := le_max_left _ _
  have hLBound (x : E4) (hx : x ∈ C) : ‖fderiv ℝ βExt x‖ ≤ Lβ :=
    (hL x hx).trans (le_max_right _ _)
  have hSphere := KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel
  obtain ⟨hChord, K, hK, _, hKernel⟩ := hSphere
  have hβLip (x y : S) : |β y - β x| ≤
      Lβ * Real.arccos (inner ℝ (x : E4) (y : E4)) := by
    have hMean := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hβExt.differentiable (by simp) x)) hLBound (convex_closedBall (0 : E4) 1)
      (Metric.sphere_subset_closedBall x.property) (Metric.sphere_subset_closedBall y.property)
    calc
      |β y - β x| ≤ Lβ * dist (y : E4) (x : E4) := by
        simpa only [β, Real.norm_eq_abs, dist_eq_norm] using hMean
      _ ≤ _ := by
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left (hChord x y) hLβ
  obtain ⟨m₀, hm₀, hCoeff⟩ := finite_compact_bounds
    (fun ij : Fin 4 × Fin 4 => fun x => G x ij.1 ij.2)
    (fun ij => (hGSmooth ij.1 ij.2).continuous)
  obtain ⟨m₁, hm₁, hDerivative⟩ := finite_compact_bounds
    (fun ijk : Fin 4 × Fin 4 × Fin 4 => fun x =>
      fderiv ℝ (fun y => G y ijk.1 ijk.2.1) x (S4StereographicMetric.basis ijk.2.2))
    (fun ijk => ((hGSmooth ijk.1 ijk.2.1).continuous_fderiv (by simp)).clm_apply continuous_const)
  refine ⟨ρ, β, G, n, mρ, Mρ, mβ, Mβ, Lβ, K, m₀, m₁, hρ,
    hβExt.continuous.measurable.comp measurable_subtype_coe, hGSmooth,
    ⟨hmρ, hMρ, hmβ, hMβ, hLβ, hK, hm₀, hm₁⟩, ?_, ?_, hβLip, hKernel,
    (fun x hx i j => hCoeff x hx (i, j)), (fun x hx i j k => hDerivative x hx (i, j, k))⟩
  · intro x hx
    exact ⟨hρFormula hx, hGFormula x hx, hρBounds x hx⟩
  · intro θ
    let x : E4 := θ
    let u := coordinates x
    let ρ₀ := Real.sqrt (g x).det
    let β₀ := ρ₀ * d θ
    let G₀ : M4 := ρ₀ • (g x)⁻¹
    have hx : x ∈ C := Metric.sphere_subset_closedBall θ.property
    obtain ⟨hUnit, hOut, hFlux, hRow⟩ := conormal_identities θ (g x) (hSPD x hx)
    have hρx : ρ x = ρ₀ := hρFormula hx
    have hβx : β θ = β₀ := (hβFormula θ).trans (congrArg (fun r => r * d θ) hρx)
    have hGx : G x = G₀ := (hGFormula x hx).trans (congrArg (fun r : ℝ => r • (g x)⁻¹) hρx)
    have hExactFlux : β θ • n θ = (G x).mulVec u := calc
      β θ • n θ = β₀ • n θ := congrArg (fun r : ℝ => r • n θ) hβx
      _ = G₀.mulVec u := hFlux
      _ = (G x).mulVec u := congrArg (fun M : M4 => M.mulVec u) hGx.symm
    have hExactRow (j : Fin 4) : (∑ i : Fin 4, u i * G x i j) = β θ * n θ j := calc
      _ = ∑ i : Fin 4, u i * G₀ i j := congrArg (fun M : M4 => ∑ i : Fin 4, u i * M i j) hGx
      _ = β₀ * n θ j := hRow j
      _ = β θ * n θ j := congrArg (fun r => r * n θ j) hβx.symm
    exact ⟨hβFormula θ, rfl, (hβBounds x θ.property).1, (hβBounds x θ.property).2,
      hUnit, hOut, hExactFlux, hExactRow⟩

#print axioms the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds
