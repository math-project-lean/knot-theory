import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula
import Mathlib.MeasureTheory.Function.Holder

noncomputable section

open Set Filter MeasureTheory Metric
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallFirstJetsHaveTheirActualForwardGreenTrace

universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev Sphere := ↥(sphere (0 : E4) 1)
private abbrev surf : Measure Sphere := (volume : Measure E4).toSphere
private abbrev ballSet : Set E4 := ball (0 : E4) 1
private abbrev bulk : Measure E4 := (volume : Measure E4).restrict ballSet
private abbrev basis := S4StereographicMetric.basis
private theorem finite_bulk : IsFiniteMeasure bulk := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : E4) 1).measure_lt_top (μ := volume)))

private theorem bounded_continuous_memLp {Z : Type u} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {s : Set Z} (hs : IsCompact s) (ha : ∀ᵐ x ∂μ, x ∈ s)
    {q : ℝ≥0∞} {w : Z → ℝ} (hw : Continuous w) : MemLp w q μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hw.continuousOn
  exact (memLp_top_of_bound hw.measurable.aestronglyMeasurable C
    (ha.mono fun x hx => hC x hx)).mono_exponent le_top

private theorem bulk_memLp {q : ℝ≥0∞} {w : E4 → ℝ} (hw : Continuous w) : MemLp w q bulk := by
  let _ : IsFiniteMeasure bulk := finite_bulk
  exact bounded_continuous_memLp (isCompact_closedBall (0 : E4) 1)
    ((ae_restrict_mem (μ := volume) isOpen_ball.measurableSet).mono
      fun _ hx => ball_subset_closedBall hx) hw

private theorem surf_memLp {q : ℝ≥0∞} {w : Sphere → ℝ} (hw : Continuous w) : MemLp w q surf := by
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E4) 1)
  exact bounded_continuous_memLp isCompact_univ (ae_of_all _ fun _ => mem_univ _) hw

section WeightedPairing

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev partner (p : ℝ≥0∞) := ENNReal.conjExponent p

local instance : Fact (1 ≤ partner p) := ⟨ENNReal.HolderConjugate.one_le (partner p) p⟩

private def weightedIntegral {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w (partner p) μ) : Lp V p μ →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ (partner p) p (hw.toLp w)

private theorem weightedIntegral_apply {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w (partner p) μ) (f : Lp V p μ) :
    weightedIntegral hw f = ∫ x, w x • f x ∂μ := by
  rw [weightedIntegral, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  change (hw.toLp w) x = w x at hx
  change (hw.toLp w) x • f x = w x • f x
  rw [hx]

private theorem weighted_integrable {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w (partner p) μ) (f : Lp V p μ) :
    Integrable (fun x => w x • f x) μ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin
    1 hw (Lp.memLp f)
  exact memLp_one_iff_integrable.mp h

private abbrev U (p : ℝ≥0∞) := Lp V p bulk
private abbrev B₀ (p : ℝ≥0∞) := Lp V p surf
private abbrev FirstJets (p : ℝ≥0∞) := U p × (Fin 4 → U p)

private abbrev firstProjection (X : Submodule ℝ (FirstJets p)) : X →L[ℝ] U p :=
  (ContinuousLinearMap.fst ℝ (U p) (Fin 4 → U p)).comp X.subtypeL

private abbrev derivativeProjection (X : Submodule ℝ (FirstJets p)) (i : Fin 4) : X →L[ℝ] U p :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ (U p) (Fin 4 → U p)).comp X.subtypeL)

private abbrev coord (i : Fin 4) (q : Sphere) : ℝ := (q : E4) i

private theorem continuous_coord (i : Fin 4) : Continuous (coord i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val

private abbrev dtest (i : Fin 4) (ψ : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ ψ x (basis i)

private theorem continuous_dtest {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    Continuous (dtest i ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private abbrev coordWeight (i : Fin 4) (ψ : E4 → ℝ) (q : Sphere) : ℝ :=
  ψ (q : E4) * coord i q

private theorem continuous_coordWeight {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    Continuous (coordWeight i ψ) :=
  (hψ.continuous.comp continuous_subtype_val).mul (continuous_coord i)

private abbrev fluxFormula : Prop :=
  ∀ (F : E4 → V), ContDiff ℝ 1 F → ∀ i : Fin 4,
    (∫ x : E4, fderiv ℝ F x (basis i) ∂bulk) =
      ∫ q : Sphere, coord i q • F (q : E4) ∂surf

private theorem originalFlux : fluxFormula :=
  fun F hF i =>
    ((OriginalUnitBallHasItsActualSmoothRadialGreenFormula.the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula V).2
      F hF i).2

private theorem original_flux_on_smooth_jet
    (flux : fluxFormula) (i : Fin 4) {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {F : E4 → V} (hF : ContDiff ℝ ∞ F)
    (f g : U p) (t : B₀ p)
    (hf : (fun x : E4 => f x) =ᵐ[bulk] F)
    (hg : (fun x : E4 => g x) =ᵐ[bulk] fun x => fderiv ℝ F x (basis i))
    (ht : (fun q : Sphere => t q) =ᵐ[surf] fun q => F (q : E4)) :
    (∫ x : E4, ψ x • g x ∂bulk) + (∫ x : E4, dtest i ψ x • f x ∂bulk) =
      ∫ q : Sphere, coordWeight i ψ q • t q ∂surf := by
  have hd (x : E4) : fderiv ℝ (fun y => ψ y • F y) x (basis i) =
      ψ x • fderiv ℝ F x (basis i) + dtest i ψ x • F x := by
    rw [fderiv_fun_smul (hψ.differentiable (by simp)).differentiableAt
      (hF.differentiable (by simp)).differentiableAt]
    rfl
  have hA := weighted_integrable (bulk_memLp hψ.continuous) g
  have hB := weighted_integrable (bulk_memLp (continuous_dtest hψ i)) f
  calc
    _ = ∫ x : E4, ψ x • g x + dtest i ψ x • f x ∂bulk :=
      (integral_add hA hB).symm
    _ = ∫ x : E4, fderiv ℝ (fun y => ψ y • F y) x (basis i) ∂bulk := by
      apply integral_congr_ae
      filter_upwards [hf,hg] with x hx hy
      rw [hd, hx, hy]
    _ = ∫ q : Sphere, coord i q • (ψ (q : E4) • F (q : E4)) ∂surf :=
      flux _ ((hψ.smul hF).of_le (by simp)) i
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ht] with q hq
      rw [hq, smul_smul, mul_comm (coord i q)]



private abbrev represents (F : E4 → V) (a : FirstJets p) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[bulk] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[bulk] fun x => fderiv ℝ F x (basis i)

private abbrev TraceAgreement (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p) : Prop :=
  ∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
    (fun q : Sphere => tr a q) =ᵐ[surf] fun q => F (q : E4)

private abbrev TraceApproximation (X : Submodule ℝ (FirstJets p)) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
    Tendsto c atTop (nhds a)

private abbrev GreenRow (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p) : Prop :=
  ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
    Integrable (fun x : E4 => ψ x • a.val.2 i x) bulk ∧
    Integrable (fun x : E4 => dtest i ψ x • a.val.1 x) bulk ∧
    Integrable (fun q : Sphere => coordWeight i ψ q • tr a q) surf ∧
    (∫ x : E4, ψ x • a.val.2 i x ∂bulk) + (∫ x : E4, dtest i ψ x • a.val.1 x ∂bulk) =
      ∫ q : Sphere, coordWeight i ψ q • tr a q ∂surf

private theorem weak_green (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p)
    (hTrace : TraceAgreement X tr) (hApprox : TraceApproximation X) : GreenRow X tr := by
  intro a ψ hψ i
  obtain ⟨F, c, hc, hlim⟩ := hApprox a
  let bulkDeriv := weightedIntegral (bulk_memLp hψ.continuous) (p := p)
  let bulkVal := weightedIntegral (bulk_memLp (continuous_dtest hψ i)) (p := p)
  let boundary := weightedIntegral (surf_memLp (continuous_coordWeight hψ i)) (p := p)
  refine ⟨weighted_integrable (bulk_memLp hψ.continuous) _,
    weighted_integrable (bulk_memLp (continuous_dtest hψ i)) _,
    weighted_integrable (surf_memLp (continuous_coordWeight hψ i)) _, ?_⟩
  have hDeriv : Tendsto (fun n => bulkDeriv ((c n).val.2 i)) atTop
      (nhds (bulkDeriv (a.val.2 i))) :=
    (((bulkDeriv.comp (derivativeProjection X i)).continuous.tendsto a).comp hlim)
  have hVal : Tendsto (fun n => bulkVal (c n).val.1) atTop
      (nhds (bulkVal a.val.1)) :=
    (((bulkVal.comp (firstProjection X)).continuous.tendsto a).comp hlim)
  have hBoundary : Tendsto (fun n => boundary (tr (c n))) atTop (nhds (boundary (tr a))) :=
    (((boundary.comp tr).continuous.tendsto a).comp hlim)
  have hEq (n : ℕ) :
      bulkDeriv ((c n).val.2 i) + bulkVal (c n).val.1 = boundary (tr (c n)) := by
    obtain ⟨hDiff, hCompact, hRep⟩ := hc n
    dsimp only [bulkDeriv, bulkVal, boundary]
    simp only [weightedIntegral_apply]
    exact original_flux_on_smooth_jet originalFlux i hψ hDiff (c n).val.1 ((c n).val.2 i)
      (tr (c n)) hRep.1 (hRep.2 i) (hTrace (c n) (F n) hDiff hCompact hRep)
  have H := tendsto_nhds_unique (hDeriv.add hVal)
    (hBoundary.congr' (Eventually.of_forall fun n => (hEq n).symm))
  dsimp only [bulkDeriv, bulkVal, boundary] at H
  simpa only [weightedIntegral_apply] using H

private abbrev div {X : Submodule ℝ (FirstJets p)} (a : Fin 4 → X) (x : E4) : V :=
  ∑ i : Fin 4, (a i).val.2 i x

private abbrev normal {X : Submodule ℝ (FirstJets p)}
    (tr : X →L[ℝ] B₀ p) (a : Fin 4 → X) (q : Sphere) : V :=
  ∑ i : Fin 4, coord i q • tr (a i) q

private abbrev FluxRow (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p) : Prop :=
  ∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
    (∫ x : E4, ψ x • div a x ∂bulk) +
      (∫ x : E4, ∑ i : Fin 4, dtest i ψ x • (a i).val.1 x ∂bulk) =
      ∫ q : Sphere, ψ (q : E4) • normal tr a q ∂surf

private theorem flux_sum {X : Submodule ℝ (FirstJets p)} {tr : X →L[ℝ] B₀ p}
    (hGreen : GreenRow X tr) : FluxRow X tr := by
  intro a ψ hψ
  have h (i : Fin 4) := hGreen (a i) ψ hψ i
  change (∫ x : E4, ψ x • (∑ i : Fin 4, (a i).val.2 i x) ∂bulk) +
    (∫ x : E4, ∑ i : Fin 4, dtest i ψ x • (a i).val.1 x ∂bulk) =
      ∫ q : Sphere, ψ (q : E4) • (∑ i : Fin 4, coord i q • tr (a i) q) ∂surf
  simp only [Finset.smul_sum, ← mul_smul]
  rw [integral_finsetSum _ (fun i _ => (h i).1),
    integral_finsetSum _ (fun i _ => (h i).2.1),
    integral_finsetSum _ (fun i _ => (h i).2.2.1), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2.2

private theorem normal_zero_rows {X : Submodule ℝ (FirstJets p)} {tr : X →L[ℝ] B₀ p}
    (hFlux : FluxRow X tr) (a : Fin 4 → X) (ha : normal tr a =ᵐ[surf] (0 : Sphere → V)) :
    (∫ x : E4, div a x ∂bulk) = 0 ∧ ∀ i : Fin 4,
      (∫ x : E4, (a i).val.1 x ∂bulk) = -(∫ x : E4, x i • div a x ∂bulk) := by
  have h (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      (∫ x : E4, ψ x • div a x ∂bulk) +
        (∫ x : E4, ∑ i : Fin 4, dtest i ψ x • (a i).val.1 x ∂bulk) = 0 := by
    rw [hFlux a ψ hψ]
    calc
      _ = ∫ q : Sphere, (0 : V) ∂surf := by
        apply integral_congr_ae
        filter_upwards [ha] with q hq
        change normal tr a q = 0 at hq
        rw [hq, smul_zero]
      _ = 0 := integral_zero _ _
  refine ⟨?_, ?_⟩
  · simpa [dtest] using h (fun _ => (1 : ℝ)) contDiff_const
  · intro i
    let read : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
    have hDerivative (x : E4) (j : Fin 4) :
        dtest j (fun y : E4 => y i) x = if i = j then 1 else 0 := by
      change fderiv ℝ read x (basis j) = _
      rw [read.fderiv]
      simp [read, S4StereographicMetric.basis, EuclideanSpace.single, PiLp.single_apply]
    have hv (x : E4) :
        (∑ j : Fin 4, dtest j (fun y : E4 => y i) x • (a j).val.1 x) = (a i).val.1 x := by
      simp [hDerivative, ite_smul]
    have hCoord : ContDiff ℝ ∞ (fun x : E4 => x i) := read.contDiff
    have hh := h (fun x : E4 => x i) hCoord
    simp only [hv] at hh
    exact eq_neg_of_add_eq_zero_right hh

end WeightedPairing

private theorem from_actual_carrier (carrier : 
(
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a))
)) :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
      (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
        Integrable (fun x : E4 => ψ x • a.val.2 i x) μ ∧
        Integrable (fun x : E4 => fderiv ℝ ψ x (b i) • a.val.1 x) μ ∧
        Integrable (fun θ : S => (ψ (θ : E4) * (θ : E4) i) • tr a θ) σ ∧
        (∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) =
          ∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ) ∧
      let div := fun (a : Fin 4 → X) (x : E4) => ∑ i : Fin 4, (a i).val.2 i x
      let normal := fun (a : Fin 4 → X) (θ : S) => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ
      (∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • div a x ∂μ) +
          (∫ x : E4, ∑ i : Fin 4, fderiv ℝ ψ x (b i) • (a i).val.1 x ∂μ) =
          ∫ θ : S, ψ (θ : E4) • normal a θ ∂σ) ∧
      ∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        (∫ x : E4, div a x ∂μ) = 0 ∧
        ∀ i : Fin 4, (∫ x : E4, (a i).val.1 x ∂μ) =
          -(∫ x : E4, x i • div a x ∂μ)
 := by
  dsimp only at carrier ⊢
  intro p hp hpCases
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hApprox⟩ := carrier p hpCases
  have hGreen := weak_green X tr hTrace hApprox
  have hFlux := flux_sum hGreen
  exact ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hApprox,
    hGreen, hFlux, normal_zero_rows hFlux⟩

theorem the_same_unit_ball_first_jets_have_their_actual_forward_green_trace :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
      (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
        Integrable (fun x : E4 => ψ x • a.val.2 i x) μ ∧
        Integrable (fun x : E4 => fderiv ℝ ψ x (b i) • a.val.1 x) μ ∧
        Integrable (fun θ : S => (ψ (θ : E4) * (θ : E4) i) • tr a θ) σ ∧
        (∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) =
          ∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ) ∧
      let div := fun (a : Fin 4 → X) (x : E4) => ∑ i : Fin 4, (a i).val.2 i x
      let normal := fun (a : Fin 4 → X) (θ : S) => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ
      (∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • div a x ∂μ) +
          (∫ x : E4, ∑ i : Fin 4, fderiv ℝ ψ x (b i) • (a i).val.1 x ∂μ) =
          ∫ θ : S, ψ (θ : E4) • normal a θ ∂σ) ∧
      ∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        (∫ x : E4, div a x ∂μ) = 0 ∧
        ∀ i : Fin 4, (∫ x : E4, (a i).val.1 x ∂μ) =
          -(∫ x : E4, x i • div a x ∂μ)
 := by
  exact from_actual_carrier
    OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph.the_actual_unit_ball_has_both_adjoint_first_jet_trace_carriers

#print axioms the_same_unit_ball_first_jets_have_their_actual_forward_green_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallFirstJetsHaveTheirActualForwardGreenTrace
