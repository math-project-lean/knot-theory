import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel
import Mathlib.MeasureTheory.Function.Holder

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

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace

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
private abbrev SecondJets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))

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


private abbrev weakSlot (f g : U) (i : Fin 4) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    (∫ x : E4, ψ x • g x ∂bulk) = -(∫ x : E4, dtest i ψ x • f x ∂bulk)

private abbrev weakFirstSet : Set FirstJets := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂bulk) =
      -(∫ x : E4, dtest i ψ x • a.1 x ∂bulk)}

private abbrev weakSecondSet : Set SecondJets := {a |
  (∀ i : Fin 4, weakSlot a.1 (a.2.1 i) i) ∧
    ∀ i j : Fin 4, weakSlot (a.2.1 i) (a.2.2 i j) j}

private abbrev TraceAmbient := B₀ × B₁

private abbrev traceGap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private abbrev traceGraph : Set TraceAmbient :=
  {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf] traceGap (fun q : Sphere => a.1 q)}

private theorem assemble_forward_green
    (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ SecondJets) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) (hW : (W : Set SecondJets) = weakSecondSet)
    (hXoriginal : (X : Set FirstJets) = weakFirstSet)
    (hSmoothFirst : ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F →
      represents F a.val → (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x => F (x : E4)))
    (hApprox : ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
      Tendsto c atTop (nhds a) ∧ Tendsto (fun n => tr (c n)) atTop (nhds (tr a)))
    (normal : (Fin 4 → Trace) →L[ℝ] Trace)
    (hNormalValue : ∀ τ : Fin 4 → Trace,
      (fun q : Sphere => (normal τ).val.1 q) =ᵐ[surf]
        (fun q => -(∑ i : Fin 4, coord i q • (τ i).val.1 q)))
    (flux : fluxFormula) :
    ∃ (G : W →L[ℝ] (Fin 4 → X)) (L : W →L[ℝ] (U × Trace)),
      (∀ (a : W) (i : Fin 4), (G a i).val = (a.val.2.1 i, a.val.2.2 i)) ∧
      (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
      (∀ a : W, (fun q : Sphere => (L a).2.val.1 q) =ᵐ[surf]
        (fun q => -(∑ i : Fin 4, coord i q • (tr (G a i)).val.1 q))) ∧
      (∀ a : W, (∫ x : E4, (L a).1 x ∂bulk) + (∫ q : Sphere, (L a).2.val.1 q ∂surf) = 0) ∧
      ∀ (a : W) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • (L a).1 x ∂bulk) +
          (∑ i : Fin 4, ∫ x : E4, dtest i ψ x • a.val.2.1 i x ∂bulk) =
          -(∫ q : Sphere, ψ (q : E4) • (L a).2.val.1 q ∂surf) := by
  let tail : W →L[ℝ] (Fin 4 → U) × (Fin 4 → Fin 4 → U) :=
    (ContinuousLinearMap.snd ℝ U ((Fin 4 → U) × (Fin 4 → Fin 4 → U))).comp W.subtypeL
  let bFirst : W →L[ℝ] (Fin 4 → U) :=
    (ContinuousLinearMap.fst ℝ (Fin 4 → U) (Fin 4 → Fin 4 → U)).comp tail
  let bSecond : W →L[ℝ] (Fin 4 → Fin 4 → U) :=
    (ContinuousLinearMap.snd ℝ (Fin 4 → U) (Fin 4 → Fin 4 → U)).comp tail
  let row (i : Fin 4) : W →L[ℝ] FirstJets :=
    ((ContinuousLinearMap.proj i).comp bFirst).prod ((ContinuousLinearMap.proj i).comp bSecond)
  have rowMem (i : Fin 4) (a : W) : row i a ∈ X := by
    change row i a ∈ (X : Set FirstJets)
    rw [hXoriginal]
    have h : a.val ∈ (W : Set SecondJets) := a.property
    rw [hW] at h
    intro ψ hψ hc hsupport j
    exact h.2 i j ψ hψ hc hsupport
  let rows (i : Fin 4) : W →L[ℝ] X := (row i).codRestrict X (rowMem i)
  let G : W →L[ℝ] (Fin 4 → X) := ContinuousLinearMap.pi rows
  let diag (i : Fin 4) : W →L[ℝ] U :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj i).comp bSecond)
  let Lap : W →L[ℝ] U := ∑ i : Fin 4, diag i
  let tracedRows : W →L[ℝ] (Fin 4 → Trace) :=
    ContinuousLinearMap.pi (fun i => tr.comp (rows i))
  let L : W →L[ℝ] (U × Trace) := Lap.prod (normal.comp tracedRows)
  have hRows (a : W) (i : Fin 4) : (G a i).val = (a.val.2.1 i, a.val.2.2 i) := rfl
  have hLap (a : W) : (L a).1 = ∑ i : Fin 4, a.val.2.2 i i := by
    change Lap a = _
    rw [sum_apply]
    rfl
  have hSigned (a : W) :
      (fun q : Sphere => (L a).2.val.1 q) =ᵐ[surf]
        fun q => -(∑ i : Fin 4, coord i q • (tr (G a i)).val.1 q) := by
    exact hNormalValue (tracedRows a)
  have green (a : W) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      (∫ x : E4, ψ x • (L a).1 x ∂bulk) +
        (∑ i : Fin 4, ∫ x : E4, dtest i ψ x • a.val.2.1 i x ∂bulk) =
        -(∫ q : Sphere, ψ (q : E4) • (L a).2.val.1 q ∂surf) := by
    have compGreen (i : Fin 4) :
        (∫ x : E4, ψ x • a.val.2.2 i i x ∂bulk) +
          (∫ x : E4, dtest i ψ x • a.val.2.1 i x ∂bulk) =
          ∫ q : Sphere, coordWeight i ψ q • (tr (G a i)).val.1 q ∂surf := by
      obtain ⟨F,c,hc,hlim,htrlim⟩ := hApprox (G a i)
      have h := original_flux_on_weak_jet flux X Trace tr (G a i) i ψ hψ
        hSmoothFirst F c hc hlim htrlim
      rw [hRows a i] at h
      exact h
    have bulk_sum : (∫ x : E4, ψ x • (L a).1 x ∂bulk) =
        ∑ i : Fin 4, ∫ x : E4, ψ x • a.val.2.2 i i x ∂bulk := by
      let hw := bulk_memLp hψ.continuous
      calc
        _ = weightedIntegral hw ((L a).1) := (weightedIntegral_apply hw _).symm
        _ = ∑ i : Fin 4, weightedIntegral hw (a.val.2.2 i i) := by rw [hLap, map_sum]
        _ = _ := by simp only [weightedIntegral_apply]
    have boundary_sum :
        (∑ i : Fin 4, ∫ q : Sphere, coordWeight i ψ q • (tr (G a i)).val.1 q ∂surf) =
          -(∫ q : Sphere, ψ (q : E4) • (L a).2.val.1 q ∂surf) := by
      have hin (i : Fin 4) : Integrable
          (fun q : Sphere => coordWeight i ψ q • (tr (G a i)).val.1 q) surf :=
        weighted_integrable (surf_memLp (continuous_coordWeight hψ i)) _
      rw [← integral_finsetSum _ (fun i _ => hin i), ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hSigned a] with q hq
      rw [hq, smul_neg, neg_neg, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [coordWeight, smul_smul]
    rw [bulk_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => compGreen i).trans boundary_sum
  refine ⟨G,L,hRows,hLap,hSigned,?_,green⟩
  · intro a
    have h := green a (fun _ => (1 : ℝ)) contDiff_const
    simp only [one_smul, dtest, fderiv_const_apply, zero_apply, zero_smul, integral_zero,
      Finset.sum_const_zero, add_zero] at h
    exact add_eq_zero_iff_eq_neg.mpr h


private abbrev actualTraceAgreement (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
    (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x => F (x : E4))

private abbrev actualTraceApproximation (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
    Tendsto c atTop (nhds a) ∧ Tendsto (fun n => tr (c n)) atTop (nhds (tr a))

private abbrev signedNormalValue (Trace : Submodule ℝ TraceAmbient)
    (N : (Fin 4 → Trace) →L[ℝ] Trace) : Prop :=
  ∀ τ : Fin 4 → Trace, (fun q : Sphere => (N τ).val.1 q) =ᵐ[surf]
    (fun q => -(∑ i : Fin 4, coord i q • (τ i).val.1 q))

set_option backward.isDefEq.respectTransparency true in
private theorem originalSmoothGreenFormula : fluxFormula :=
  fun F hF i => ((OriginalUnitBallHasItsActualSmoothRadialGreenFormula.the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula V).2 F hF i).2

set_option backward.isDefEq.respectTransparency true in
private theorem supplied_normal
    (Trace : Submodule ℝ TraceAmbient) (hTrace : (Trace : Set TraceAmbient) = traceGraph) :
    ∃ N : (Fin 4 → Trace) →L[ℝ] Trace, signedNormalValue Trace N := by
  obtain ⟨hChord,C,hC,_,hKernel⟩ := OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel
  have hParent := OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow.the_same_unit_ball_p3_trace_has_its_actual_normal_boundary_row V Trace hTrace C hC hChord hKernel
  obtain ⟨euclid,normal,hEuclid,_,_,hNormalValue,_,_⟩ := hParent
  refine ⟨normal euclid, ?_⟩
  intro τ
  have h := hNormalValue euclid τ
  rw [hEuclid] at h
  exact h

set_option backward.isDefEq.respectTransparency true in
private theorem supplied_trace
    (Trace : Submodule ℝ TraceAmbient) (hTrace : (Trace : Set TraceAmbient) = traceGraph)
    (hComplete : CompleteSpace Trace) :
    ∃ (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace),
      (X : Set FirstJets) = weakFirstSet ∧
      actualTraceAgreement Trace X tr ∧ actualTraceApproximation Trace X tr := by
  have hSupplier := OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension.the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension
  have hT := hSupplier Trace
  have hT' := hT hTrace
  have hFull := hT' hComplete
  obtain ⟨X,hXoriginal,hData⟩ := hFull
  obtain ⟨tr,_,_,_,_,hTraceOfSmooth,hApprox,_⟩ := hData
  exact ⟨X,tr,hXoriginal,fun F a hF hc hRep => (hTraceOfSmooth F a hF hc hRep).1,hApprox⟩



set_option backward.isDefEq.respectTransparency true in
private theorem bridgeForwardGreen :
  ∀ (Trace : Submodule ℝ TraceAmbient) (W : Submodule ℝ SecondJets),
    (Trace : Set TraceAmbient) = traceGraph → CompleteSpace Trace →
    (W : Set SecondJets) = weakSecondSet →
    ∃ (X : Submodule ℝ (U × (Fin 4 → U))) (tr : X →L[ℝ] Trace)
      (G : W →L[ℝ] (Fin 4 → X)) (L : W →L[ℝ] (U × Trace)),
      (X : Set (U × (Fin 4 → U))) = {a | ∀ i : Fin 4, weakSlot a.1 (a.2 i) i} ∧
      (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F →
        (fun x : E4 => a.val.1 x) =ᵐ[bulk] F →
        (∀ i : Fin 4, (fun x : E4 => a.val.2 i x) =ᵐ[bulk] (fun x : E4 => fderiv ℝ F x (basis i))) →
        (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x : Sphere => F (x : E4))) ∧
      (∀ (a : W) (i : Fin 4), (G a i).val = (a.val.2.1 i, a.val.2.2 i)) ∧
      (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
      (∀ a : W, (fun x : Sphere => (L a).2.val.1 x) =ᵐ[surf]
        (fun x : Sphere => -(∑ i : Fin 4, (x : E4) i • (tr (G a i)).val.1 x))) ∧
      (∀ a : W, (∫ x : E4, (L a).1 x ∂bulk) + (∫ x : Sphere, (L a).2.val.1 x ∂surf) = 0) ∧
      ∀ (a : W) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • (L a).1 x ∂bulk) +
          (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (basis i)) • a.val.2.1 i x ∂bulk) =
          -(∫ x : Sphere, ψ (x : E4) • (L a).2.val.1 x ∂surf) := by
  intro T Q hTGraph hTComplete hQ
  obtain ⟨X,tr,hXoriginal,hSmoothFirst,hApprox⟩ := supplied_trace T hTGraph hTComplete
  obtain ⟨normal,hNormalValue⟩ := supplied_normal T hTGraph
  obtain ⟨G,L,hRows,hLap,hSigned,hDefect,hGreen⟩ :=
    assemble_forward_green T Q X tr hQ hXoriginal hSmoothFirst hApprox
      normal hNormalValue originalSmoothGreenFormula
  refine ⟨X,tr,G,L,?_,?_,hRows,hLap,hSigned,hDefect,hGreen⟩
  · ext a
    rw [hXoriginal]
    exact ⟨fun h i ψ hψ hc hs => h ψ hψ hc hs i, fun h ψ hψ hc hs i => h i ψ hψ hc hs⟩
  · intro F a hF hc hf hd
    exact hSmoothFirst F a hF hc ⟨hf,hd⟩

set_option backward.isDefEq.respectTransparency true in
theorem the_same_unit_ball_p3_second_jets_have_their_actual_forward_green_trace :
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
  let weak := fun (f g : U) (i : Fin 4) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, (fderiv ℝ ψ x (b i)) • f x ∂μ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)} →
    ∃ (X : Submodule ℝ (U × (Fin 4 → U))) (tr : X →L[ℝ] Trace)
      (G : W →L[ℝ] (Fin 4 → X)) (L : W →L[ℝ] (U × Trace)),
      (X : Set (U × (Fin 4 → U))) = {a | ∀ i : Fin 4, weak a.1 (a.2 i) i} ∧
      (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F →
        (fun x : E4 => a.val.1 x) =ᵐ[μ] F →
        (∀ i : Fin 4, (fun x : E4 => a.val.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))) →
        (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4))) ∧
      (∀ (a : W) (i : Fin 4), (G a i).val = (a.val.2.1 i, a.val.2.2 i)) ∧
      (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
      (∀ a : W, (fun x : S => (L a).2.val.1 x) =ᵐ[σ]
        (fun x : S => -(∑ i : Fin 4, (x : E4) i • (tr (G a i)).val.1 x))) ∧
      (∀ a : W, (∫ x : E4, (L a).1 x ∂μ) + (∫ x : S, (L a).2.val.1 x ∂σ) = 0) ∧
      ∀ (a : W) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • (L a).1 x ∂μ) +
          (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.2.1 i x ∂μ) =
          -(∫ x : S, ψ (x : E4) • (L a).2.val.1 x ∂σ) := by
  exact bridgeForwardGreen

#print axioms the_same_unit_ball_p3_second_jets_have_their_actual_forward_green_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace
