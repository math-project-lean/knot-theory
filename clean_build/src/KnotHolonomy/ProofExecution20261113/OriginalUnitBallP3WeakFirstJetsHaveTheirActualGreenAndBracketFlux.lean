import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Filter Function Metric WithLp
open scoped ContDiff ENNReal NNReal Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux

universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev Sphere := ↥(sphere (0 : E4) 1)
private abbrev surf : Measure Sphere := (volume : Measure E4).toSphere
private abbrev ballSet : Set E4 := ball (0 : E4) 1
private abbrev bulk : Measure E4 := (volume : Measure E4).restrict ballSet
private abbrev basis := S4StereographicMetric.basis
private abbrev pstar : ℝ≥0∞ := ENNReal.ofReal (3 / 2)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem finite_bulk : IsFiniteMeasure bulk := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : E4) 1).measure_lt_top (μ := volume)))

private theorem bounded_continuous_memLp {Z : Type u} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {s : Set Z} (hs : IsCompact s) (ha : ∀ᵐ x ∂μ, x ∈ s)
    {w : Z → ℝ} (hw : Continuous w) : MemLp w pstar μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hw.continuousOn
  exact (memLp_top_of_bound hw.measurable.aestronglyMeasurable C
    (ha.mono fun x hx => hC x hx)).mono_exponent le_top

private theorem bulk_memLp {w : E4 → ℝ} (hw : Continuous w) : MemLp w pstar bulk := by
  let _ : IsFiniteMeasure bulk := finite_bulk
  exact bounded_continuous_memLp (isCompact_closedBall (0 : E4) 1)
    ((ae_restrict_mem (μ := volume) isOpen_ball.measurableSet).mono
      fun _ hx => ball_subset_closedBall hx) hw

private theorem surf_memLp {w : Sphere → ℝ} (hw : Continuous w) : MemLp w pstar surf := by
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E4) 1)
  exact bounded_continuous_memLp isCompact_univ (ae_of_all _ fun _ => mem_univ _) hw

section WeightedPairing

local instance : Fact (1 ≤ pstar) := ⟨by
  have h : ENNReal.ofReal (1 : ℝ) ≤ pstar := ENNReal.ofReal_le_ofReal (by norm_num)
  simpa only [ENNReal.ofReal_one] using h⟩

local instance : ENNReal.HolderConjugate pstar 3 where
  inv_add_inv_eq_inv := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
    change (ENNReal.ofReal (3 / 2 : ℝ))⁻¹ + (3 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹
    rw [h3, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (3 / 2 : ℝ)),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (3 : ℝ)),
      ← ENNReal.ofReal_add (by norm_num : 0 ≤ (3 / 2 : ℝ)⁻¹) (by norm_num : 0 ≤ (3 : ℝ)⁻¹)]
    norm_num

private def weightedIntegral {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w pstar μ) : Lp V 3 μ →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ pstar 3 (hw.toLp w)

private theorem weightedIntegral_apply {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w pstar μ) (f : Lp V 3 μ) :
    weightedIntegral hw f = ∫ x, w x • f x ∂μ := by
  rw [weightedIntegral, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  change (hw.toLp w) x = w x at hx
  change (hw.toLp w) x • f x = w x • f x
  rw [hx]

private theorem weighted_integrable {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w pstar μ) (f : Lp V 3 μ) :
    Integrable (fun x => w x • f x) μ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin 1 hw (Lp.memLp f)
  exact memLp_one_iff_integrable.mp h

end WeightedPairing

private abbrev U := Lp V 3 bulk
private abbrev B₀ := Lp V 3 surf
private abbrev B₁ := Lp V 3 (surf.prod surf)
private abbrev FirstJets := U × (Fin 4 → U)

private abbrev firstProjection (X : Submodule ℝ FirstJets) : X →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U (Fin 4 → U)).comp X.subtypeL

private abbrev derivativeProjection (X : Submodule ℝ FirstJets) (i : Fin 4) : X →L[ℝ] U :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ U (Fin 4 → U)).comp X.subtypeL)

private abbrev boundaryProjection (T : Submodule ℝ (B₀ × B₁)) : T →L[ℝ] B₀ :=
  (ContinuousLinearMap.fst ℝ B₀ B₁).comp T.subtypeL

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

private theorem original_flux_on_smooth_jet
    (flux : fluxFormula) (i : Fin 4) {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {F : E4 → V} (hF : ContDiff ℝ ∞ F)
    (f g : U) (t : B₀)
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



private abbrev represents (F : E4 → V) (a : FirstJets) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[bulk] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[bulk] fun x => fderiv ℝ F x (basis i)

private theorem original_flux_on_weak_jet
    (flux : fluxFormula) (X : Submodule ℝ FirstJets) (Trace : Submodule ℝ (B₀ × B₁))
    (tr : X →L[ℝ] Trace) (a : X) (i : Fin 4) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (representation : ∀ (F : E4 → V) (c : X), ContDiff ℝ ∞ F → HasCompactSupport F →
      represents F c.val →
      (fun q : Sphere => (tr c).val.1 q) =ᵐ[surf] fun q => F (q : E4))
    (F : ℕ → E4 → V) (c : ℕ → X)
    (hc : ∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val)
    (hlim : Tendsto c atTop (nhds a))
    (htrlim : Tendsto (fun n => tr (c n)) atTop (nhds (tr a))) :
    (∫ x : E4, ψ x • a.val.2 i x ∂bulk) + (∫ x : E4, dtest i ψ x • a.val.1 x ∂bulk) =
      ∫ q : Sphere, coordWeight i ψ q • (tr a).val.1 q ∂surf := by
  let bulkDeriv := weightedIntegral (bulk_memLp hψ.continuous)
  let bulkVal := weightedIntegral (bulk_memLp (continuous_dtest hψ i))
  let boundary := weightedIntegral (surf_memLp (continuous_coordWeight hψ i))
  have hDeriv : Tendsto (fun n => bulkDeriv ((c n).val.2 i)) atTop
      (nhds (bulkDeriv (a.val.2 i))) :=
    (((bulkDeriv.comp (derivativeProjection X i)).continuous.tendsto a).comp hlim)
  have hVal : Tendsto (fun n => bulkVal (c n).val.1) atTop (nhds (bulkVal a.val.1)) :=
    (((bulkVal.comp (firstProjection X)).continuous.tendsto a).comp hlim)
  have hBoundary : Tendsto (fun n => boundary (tr (c n)).val.1) atTop (nhds (boundary (tr a).val.1)) :=
    (((boundary.comp (boundaryProjection Trace)).continuous.tendsto (tr a)).comp htrlim)
  have hEq (n : ℕ) :
      bulkDeriv ((c n).val.2 i) + bulkVal (c n).val.1 = boundary (tr (c n)).val.1 := by
    obtain ⟨hDiff, hCompact, hRep⟩ := hc n
    dsimp only [bulkDeriv, bulkVal, boundary]
    simp only [weightedIntegral_apply]
    exact original_flux_on_smooth_jet flux i hψ hDiff (c n).val.1 ((c n).val.2 i)
      (tr (c n)).val.1 hRep.1 (hRep.2 i) (representation (F n) (c n) hDiff hCompact hRep)
  have H := tendsto_nhds_unique (hDeriv.add hVal)
    (hBoundary.congr' (Eventually.of_forall fun n => (hEq n).symm))
  dsimp only [bulkDeriv, bulkVal, boundary] at H
  simpa only [weightedIntegral_apply] using H


private abbrev weakFirstSet : Set FirstJets := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂bulk) =
      -(∫ x : E4, dtest i ψ x • a.1 x ∂bulk)}

private abbrev TraceAmbient := B₀ × B₁

private abbrev traceGap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private abbrev traceGraph : Set TraceAmbient :=
  {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf] traceGap (fun q : Sphere => a.1 q)}


private abbrev actualTraceAgreement (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
    (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x => F (x : E4))

private abbrev actualTraceApproximation (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
    Tendsto c atTop (nhds a) ∧ Tendsto (fun n => tr (c n)) atTop (nhds (tr a))

private abbrev greenFormula (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
    (∫ x : E4, dtest i ψ x • a.val.1 x ∂bulk) =
      -(∫ x : E4, ψ x • a.val.2 i x ∂bulk) +
        (∫ q : Sphere, coordWeight i ψ q • (tr a).val.1 q ∂surf)

private theorem weak_green (flux : fluxFormula) (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) (hTrace : actualTraceAgreement Trace X tr)
    (hApprox : actualTraceApproximation Trace X tr) :
    greenFormula Trace X tr := by
  intro a ψ hψ i
  obtain ⟨F,c,hc,hlim,htrlim⟩ := hApprox a
  have h := original_flux_on_weak_jet flux X Trace tr a i ψ hψ hTrace F c hc hlim htrlim
  exact eq_neg_add_of_add_eq h

private abbrev Columns4 := Fin 4 → Lp V 4 bulk

private theorem weighted_columns_integrable
    (X : Submodule ℝ FirstJets) (columns : Fin 4 → X) (c : Columns4)
    (hSame : ∀ i, (fun x : E4 => c i x) =ᵐ[bulk] (fun x => (columns i).val.1 x))
    {w : E4 → ℝ} (hw : Continuous w) (i : Fin 4) :
    Integrable (fun x : E4 => w x • c i x) bulk := by
  apply (weighted_integrable (bulk_memLp hw) (columns i).val.1).congr
  filter_upwards [hSame i] with x hx
  rw [hx]

private theorem scalar_normal_zero
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (hGreen : greenFormula Trace X tr) (columns : Fin 4 → X) (c : Columns4)
    (hSame : ∀ i, (fun x : E4 => c i x) =ᵐ[bulk] (fun x => (columns i).val.1 x))
    (hDiv : (∑ i : Fin 4, (columns i).val.2 i) = 0)
    (hNormal : (fun q : Sphere => ∑ i : Fin 4, coord i q • (tr (columns i)).val.1 q) =ᵐ[surf] 0) :
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x : E4, dtest i ψ x • c i x ∂bulk) = 0 := by
  intro ψ hψ
  let intψ := weightedIntegral (bulk_memLp hψ.continuous)
  have hd : (∑ i : Fin 4, ∫ x : E4, ψ x • (columns i).val.2 i x ∂bulk) = 0 := by
    calc
      _ = ∑ i : Fin 4, intψ ((columns i).val.2 i) := by simp only [intψ, weightedIntegral_apply]
      _ = intψ (∑ i : Fin 4, (columns i).val.2 i) := (map_sum intψ _ _).symm
      _ = _ := by rw [hDiv, map_zero]
  have hn (i : Fin 4) : Integrable
      (fun q : Sphere => coordWeight i ψ q • (tr (columns i)).val.1 q) surf :=
    weighted_integrable (surf_memLp (continuous_coordWeight hψ i)) _
  have hs : (∑ i : Fin 4, ∫ q : Sphere, coordWeight i ψ q • (tr (columns i)).val.1 q ∂surf) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hn i)]
    calc
      _ = ∫ q : Sphere, ψ (q : E4) • (∑ i : Fin 4, coord i q • (tr (columns i)).val.1 q) ∂surf := by
        apply integral_congr_ae
        filter_upwards with q
        simp only [Finset.smul_sum, coordWeight, mul_smul]
      _ = ∫ q : Sphere, (0 : V) ∂surf := by
        apply integral_congr_ae
        filter_upwards [hNormal] with q hq
        simp only [Pi.zero_apply] at hq
        rw [hq, smul_zero]
      _ = _ := integral_zero _ _
  have hByParts (i : Fin 4) :
      (∫ x : E4, dtest i ψ x • c i x ∂bulk) =
        -(∫ x : E4, ψ x • (columns i).val.2 i x ∂bulk) +
          (∫ q : Sphere, coordWeight i ψ q • (tr (columns i)).val.1 q ∂surf) := by
    calc
      _ = ∫ x : E4, dtest i ψ x • (columns i).val.1 x ∂bulk := by
        apply integral_congr_ae
        filter_upwards [hSame i] with x hx
        rw [hx]
      _ = _ := hGreen (columns i) ψ hψ i
  simp only [hByParts, Finset.sum_add_distrib, Finset.sum_neg_distrib, hd, hs, neg_zero, add_zero]


private theorem bracket_normal_zero
    (X : Submodule ℝ FirstJets) (columns : Fin 4 → X) (c : Columns4)
    (hSame : ∀ i, (fun x : E4 => c i x) =ᵐ[bulk] (fun x => (columns i).val.1 x))
    (hScalar : ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x : E4, dtest i ψ x • c i x ∂bulk) = 0)
    (br : V →L[ℝ] V →L[ℝ] V) (u : E4 → V) (hu : ContDiff ℝ ∞ u) :
    (∫ x : E4, (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (basis i))) ∂bulk) = 0 := by
  let K := Fin (Module.finrank ℝ V)
  let e : OrthonormalBasis K ℝ V := stdOrthonormalBasis ℝ V
  let read (k : K) : V →L[ℝ] ℝ := (PiLp.proj 2 _ k).comp e.repr.toContinuousLinearMap
  let ψ (k : K) (x : E4) : ℝ := read k (u x)
  have hψ (k : K) : ContDiff ℝ ∞ (ψ k) := (read k).contDiff.comp hu
  have hDerivative (k : K) (i : Fin 4) (x : E4) :
      dtest i (ψ k) x = e.repr (fderiv ℝ u x (basis i)) k := by
    have h := ((read k).hasFDerivAt (x := u x)).comp x
      (hu.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun D : E4 →L[ℝ] ℝ => D (basis i)) h.fderiv
  let columnTest (k : K) (i : Fin 4) (x : E4) : V := dtest i (ψ k) x • c i x
  let summand (k : K) (x : E4) : V := ∑ i, columnTest k i x
  have hColumn (k : K) (i : Fin 4) : Integrable (columnTest k i) bulk :=
    weighted_columns_integrable X columns c hSame (continuous_dtest (hψ k) i) i
  have hSummand (k : K) : Integrable (summand k) bulk :=
    integrable_finsetSum Finset.univ fun i _ => hColumn k i
  have hExpand (x : E4) :
      (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (basis i))) =
        ∑ k : K, br.flip (e k) (summand k x) := by
    calc
      _ = ∑ i : Fin 4, ∑ k : K, dtest i (ψ k) x • br (c i x) (e k) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = br (c i x) (∑ k : K, e.repr (fderiv ℝ u x (basis i)) k • e k) :=
            congrArg (br (c i x)) (e.sum_repr _).symm
          _ = _ := by simp only [map_sum, map_smul, hDerivative]
      _ = ∑ k : K, ∑ i : Fin 4, dtest i (ψ k) x • br (c i x) (e k) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [summand, map_sum, columnTest, map_smul, ContinuousLinearMap.flip_apply]
  calc
    _ = ∫ x : E4, (∑ k : K, br.flip (e k) (summand k x)) ∂bulk :=
      integral_congr_ae (ae_of_all _ hExpand)
    _ = ∑ k : K, ∫ x : E4, br.flip (e k) (summand k x) ∂bulk :=
      integral_finsetSum _ fun k _ => (br.flip (e k)).integrable_comp (hSummand k)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [(br.flip (e k)).integral_comp_comm (hSummand k)]
      have hSi : (∫ x : E4, summand k x ∂bulk) = 0 := by
        change (∫ x : E4, (∑ i : Fin 4, columnTest k i x) ∂bulk) = 0
        rw [integral_finsetSum _ (fun i _ => hColumn k i)]
        exact hScalar (ψ k) (hψ k)
      rw [hSi, map_zero]


private theorem originalFlux : fluxFormula :=
  fun F hF i => ((OriginalUnitBallHasItsActualSmoothRadialGreenFormula.the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula V).2 F hF i).2


private abbrev OriginalFirstJetsWithFlux : Prop :=
  ∀ (Trace : Submodule ℝ TraceAmbient),
    (Trace : Set TraceAmbient) = traceGraph → CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = weakFirstSet ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, represents F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
          (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x : Sphere => F (x : E4)) ∧
          (fun q : Sphere × Sphere => (tr a).val.2 q) =ᵐ[surf.prod surf] traceGap (fun x : Sphere => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
          (∫ x : E4, (fderiv ℝ ψ x (basis i)) • a.val.1 x ∂bulk) =
            -(∫ x : E4, ψ x • a.val.2 i x ∂bulk) +
              (∫ θ : Sphere, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂surf)) ∧
        ∀ (columns : Fin 4 → X) (c : Fin 4 → Lp V 4 bulk),
          (∀ i, (fun x : E4 => c i x) =ᵐ[bulk] fun x => (columns i).val.1 x) →
          (∑ i : Fin 4, (columns i).val.2 i) = 0 →
          (fun θ : Sphere => ∑ i : Fin 4, (θ : E4) i • (tr (columns i)).val.1 θ) =ᵐ[surf] 0 →
          let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
          (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (basis i)) • c i x ∂bulk) = 0) ∧
          ∀ (u : E4 → V), ContDiff ℝ ∞ u → HasCompactSupport u →
            (∫ x : E4, (∑ i : Fin 4, bracket (c i x) (fderiv ℝ u x (basis i))) ∂bulk) = 0

set_option backward.isDefEq.respectTransparency true in
private theorem bridgeOriginalFirstJets : OriginalFirstJetsWithFlux := by
  intro Trace hTrace hComplete
  have hSupplier := OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension.the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension
  have hT := hSupplier Trace
  have hT' := hT hTrace
  have hData := hT' hComplete
  obtain ⟨X,hX,hData⟩ := hData
  obtain ⟨tr,C,hC,hNorm,hSmoothExists,hSmoothTrace,hApprox,hUnique⟩ := hData
  have hGreen := weak_green originalFlux Trace X tr
    (fun F a hF hc hr => (hSmoothTrace F a hF hc hr).1) hApprox
  refine ⟨X,hX,tr,C,hC,hNorm,hSmoothExists,hSmoothTrace,hApprox,hGreen,?_⟩
  intro columns c hSame hDiv hNormal
  have hScalar := scalar_normal_zero Trace X tr hGreen columns c hSame hDiv hNormal
  refine ⟨hScalar,?_⟩
  intro u hu hCompact
  exact bracket_normal_zero X columns c hSame hScalar
    OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear u hu


theorem the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, agrees F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
          (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
          (∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.1 x ∂μ) =
            -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
              (∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂σ)) ∧
        ∀ (columns : Fin 4 → X) (c : Fin 4 → Lp V 4 μ),
          (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => (columns i).val.1 x) →
          (∑ i : Fin 4, (columns i).val.2 i) = 0 →
          (fun θ : S => ∑ i : Fin 4, (θ : E4) i • (tr (columns i)).val.1 θ) =ᵐ[σ] 0 →
          let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
          (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) • c i x ∂μ) = 0) ∧
          ∀ (u : E4 → V), ContDiff ℝ ∞ u → HasCompactSupport u →
            (∫ x : E4, (∑ i : Fin 4, bracket (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0 := by
  exact bridgeOriginalFirstJets

#print axioms the_same_unit_ball_p3_weak_first_jets_have_their_actual_green_and_bracket_flux

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakFirstJetsHaveTheirActualGreenAndBracketFlux
