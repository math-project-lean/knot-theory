import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev
open private physicalCutoff from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedPrimitiveTestKillsTheActualWeightedScalarJet

universe u

/-- The bound is pointwise, even for a representative whose energy identity
is only known almost everywhere. -/
private theorem boundedFlux (a : Fin 4 → ℝ) (t w : ℝ) (hw : 0 < w) (i : Fin 4) :
    |Real.arctan t * a i| ≤
      w * (Real.pi / 2 * w⁻¹ * Real.sqrt (∑ k, a k ^ 2)) := by
  have hi : a i ^ 2 ≤ ∑ k, a k ^ 2 :=
    Finset.single_le_sum (f := fun k => a k ^ 2)
      (fun k _ => sq_nonneg (a k)) (Finset.mem_univ i)
  have ha : |a i| ≤ Real.sqrt (∑ k, a k ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  have ht : |Real.arctan t| ≤ Real.pi / 2 :=
    (abs_lt.mpr (Real.arctan_mem_Ioo t)).le
  rw [abs_mul]
  refine (mul_le_mul ht ha (abs_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = Real.pi / 2 * (w * w⁻¹) * Real.sqrt (∑ k, a k ^ 2) := by
      rw [mul_inv_cancel₀ hw.ne', mul_one]
    _ = _ := by ring

/-- Using the actual weighted energy supplies both integrability conditions
of the cutoff without measurability assumptions on individual components. -/
private theorem energyBounds {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (w t v e : P → ℝ) (hw : Measurable w) (ht : Measurable t)
    (hb : ∀ q, 0 < w q ∧ w q ≤ 1)
    (hv : Integrable (fun q => v q ^ 2) μ)
    (he : ∀ᵐ q ∂μ, e q = w q ^ 2 * v q ^ 2) :
    Integrable (fun q => e q * (1 + t q ^ 2)⁻¹) μ ∧
    Integrable (fun q => (Real.pi / 2 * (w q)⁻¹ * Real.sqrt (e q)) ^ 2) μ := by
  have hie : Integrable e μ := by
    have hsq : Integrable (fun q => w q ^ 2 * v q ^ 2) μ := by
      refine hv.bdd_mul (c := 1) (hw.pow_const 2).aestronglyMeasurable ?_
      filter_upwards with q
      change ‖w q ^ 2‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hb q).1.le (hb q).2
    refine hsq.congr ?_
    filter_upwards [he] with q hq
    exact Eq.symm hq
  constructor
  · have hm : Measurable (fun q => (1 + t q ^ 2)⁻¹) :=
      (measurable_const.add (ht.pow_const 2)).inv
    refine hie.mul_bdd (c := 1) hm.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < (1 + t q ^ 2)⁻¹ by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  · refine (hv.const_mul ((Real.pi / 2) ^ 2)).congr ?_
    filter_upwards [he] with q hq
    change e q = w q ^ 2 * v q ^ 2 at hq
    rw [mul_pow, mul_pow, inv_pow, hq, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 (hb q).1.ne')]

/-- The positive derivative of arctan acts on the same tangent vector as
the scalar primitive. -/
private theorem primitiveDerivative {P : Type u} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] (Φ : P → ℝ)
    (hΦ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ) (q : P) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (Real.arctan ∘ Φ) q v =
      mvfderiv (𝓡 4) Φ q v * (1 + Φ q ^ 2)⁻¹ := by
  have hA : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.arctan :=
    Real.contDiff_arctan.contMDiff
  rw [mvfderiv_comp_apply (f := Φ) (g := Real.arctan) q (hA.mdifferentiableAt (x := Φ q) (by simp))
    (hΦ.mdifferentiableAt (x := q) (by simp)), mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ Real.arctan (Φ q) (mvfderiv (𝓡 4) Φ q v) = _
  rw [fderiv_eq_smul_deriv, (Real.hasDerivAt_arctan' (Φ q)).deriv, smul_eq_mul]

/-- Product rule for the compact test, before integration. -/
private theorem primitivePairing {P : Type u} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] (χ Φ : P → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ)
    (hΦ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ)
    (q : P) (v : Fin 4 → TangentSpace (𝓡 4) q) (a : Fin 4 → ℝ)
    (ha : ∀ i, mvfderiv (𝓡 4) Φ q (v i) = a i) :
    (∑ i, mvfderiv (𝓡 4) (χ * (Real.arctan ∘ Φ)) q (v i) * a i) =
      χ q * ((∑ i, a i ^ 2) * (1 + Φ q ^ 2)⁻¹) +
        ∑ i, mvfderiv (𝓡 4) χ q (v i) * (Real.arctan (Φ q) * a i) := by
  have hA : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Real.arctan ∘ Φ) :=
    Real.contDiff_arctan.contMDiff.comp hΦ
  have hprod := mvfderiv_mul (hχ.mdifferentiableAt (x := q) (by simp))
    (hA.mdifferentiableAt (x := q) (by simp))
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [hprod, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    primitiveDerivative Φ hΦ, ha i, Function.comp_apply]
  ring

theorem one_bounded_primitive_test_kills_the_actual_weighted_scalar_jet :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let g := S.metricData.metric
    let φ := S.weight
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    (∀ q, 0 < φ q ∧ φ q ≤ 1) →
    Integrable (fun q => φ q ^ 2) μ →
    ∀ (u : P → ℝ) (α : P → Fin 4 → ℝ) (Φ : P → ℝ),
      Integrable (fun q => u q ^ 2) μ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ →
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * u q ^ 2 ∧
        ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame g q i) = α q i) →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * α q i
        Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      ∀ᵐ q ∂μ, u q = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ g φ Tan TanMap fixedTan hTan hφsm hφ hφ2
    u α Φ hu hΦ hjet htest
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let e := fun q : P => ∑ i : Fin 4, α q i ^ 2
  let f := fun q : P => e q * (1 + Φ q ^ 2)⁻¹
  let H := fun q : P => Real.pi / 2 * (φ q)⁻¹ * Real.sqrt (e q)
  let A := Real.arctan ∘ Φ
  let y := fun q : P => fun i : Fin 4 => A q * α q i
  have he (q : P) : 0 ≤ e q :=
    Finset.sum_nonneg fun i _ => sq_nonneg (α q i)
  have hf : 0 ≤ f := by
    intro q
    exact mul_nonneg (he q) (inv_nonneg.mpr (by positivity))
  have hH (q : P) : 0 ≤ H q :=
    mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hφ q).1.le))
      (Real.sqrt_nonneg _)
  have hbound (q : P) (i : Fin 4) : |y q i| ≤ φ q * H q :=
    boundedFlux (α q) (Φ q) (φ q) (hφ q).1 i
  have hint : Integrable f μ ∧ Integrable (fun q => H q ^ 2) μ :=
    energyBounds μ φ Φ u e hφsm.continuous.measurable hΦ.continuous.measurable
      hφ hu (hjet.mono fun _ h => h.1)
  have hA : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ A :=
    Real.contDiff_arctan.contMDiff.comp hΦ
  have hzero : (∫ q, f q ∂μ) = 0 := by
    refine physicalCutoff S hGeom hTan hφsm f H hint.1 hint.2 hφ2 hH
      (fun q => (hφ q).1) (fun _ _ => ⟨1, zero_le_one, fun q _ => (hφ q).2⟩)
      y hbound ?_
    intro χ hχ hc flux
    have ht := htest (χ * A) (hχ.mul hA) hc.mul_right
    let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) (χ * A) q (metricFrame g q i) * α q i
    have hpair : test =ᵐ[μ] (fun q => χ q * f q + flux q) := by
      filter_upwards [hjet] with q hq
      exact primitivePairing χ Φ hχ hΦ q (metricFrame g q) (α q) hq.2
    exact ⟨ht.1.congr hpair, (integral_congr_ae hpair).symm.trans ht.2⟩
  have hz : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hf hint.1).mp hzero
  filter_upwards [hz, hjet] with q hq hα
  change e q * (1 + Φ q ^ 2)⁻¹ = 0 at hq
  have heq : e q = 0 :=
    (mul_eq_zero.mp hq).resolve_right (by positivity)
  have hw : φ q ^ 2 * u q ^ 2 = 0 := hα.1.symm.trans heq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 (hφ q).1.ne'))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let g := S.metricData.metric
    let φ := S.weight
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    (∀ q, 0 < φ q ∧ φ q ≤ 1) →
    Integrable (fun q => φ q ^ 2) μ →
    ∀ (u : P → ℝ) (α : P → Fin 4 → ℝ) (Φ : P → ℝ),
      Integrable (fun q => u q ^ 2) μ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ →
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * u q ^ 2 ∧
        ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame g q i) = α q i) →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * α q i
        Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      ∀ᵐ q ∂μ, u q = 0 := one_bounded_primitive_test_kills_the_actual_weighted_scalar_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedPrimitiveTestKillsTheActualWeightedScalarJet
