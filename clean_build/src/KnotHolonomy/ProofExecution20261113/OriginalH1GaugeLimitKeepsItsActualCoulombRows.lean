import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 240000

namespace KnotHolonomy.ProofExecution20261113.OriginalH1GaugeLimitKeepsItsActualCoulombRows

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd curvatureRow)

abbrev L2Field := Fin 4 → Jet 2
abbrev L2Curvature := Fin 4 → Fin 4 → Lp V 2 μ

def ExpectedActualH1GaugeLimitKeepsItsCoulombTraceAndCurvature : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Γ : Type u) [Finite Γ] (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X),
    actualTraceGraph X tr → IsClosed (X : Set (Jet 2)) →
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G normal →
      ∀ (Aₙ : ℕ → L2Field) (A : L2Field) (aₙ : ℕ → (Fin 4 → X)) (a : L2Field)
         (Uₙ : ℕ → E4 → SU2) (vₙ : ℕ → GaugeSecondJet) (v : GaugeSecondJet)
         (A₄ₙ : ℕ → Fin 4 → Lp V 4 μ) (A₄ : Fin 4 → Lp V 4 μ)
         (a₃ₙ : ℕ → Fin 4 → Lp V 3 μ) (a₃ : Fin 4 → Lp V 3 μ)
         (a₄ₙ : ℕ → Fin 4 → Lp V 4 μ) (a₄ : Fin 4 → Lp V 4 μ)
         (Fₙ : ℕ → L2Curvature) (F : L2Curvature) (l : Filter ℕ) (R : ℕ → ℝ) (r : ℝ),
        l.NeBot → l ≤ atTop →
        (∀ φ : (L2Field × GaugeSecondJet) →L[ℝ] ℝ,
          Tendsto (fun n => φ ((fun i => (aₙ n i).val), vₙ n)) l (nhds (φ (a, v)))) →
        (∀ n, weakMatrixSecond (vₙ n) ∧ Measurable (Uₙ n) ∧
          ((fun x : E4 => (vₙ n).1 x) =ᵐ[μ] fun x => (Uₙ n x : Matrix2)) ∧
          (∀ γ, (fun x : E4 => Uₙ n (O γ x)) =ᵐ[μ] fun x => τ γ * Uₙ n x * (τ γ)⁻¹)) →
        (∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (v.1 x))) →
        (∀ n i, (fun x : E4 => A₄ₙ n i x) =ᵐ[μ] fun x => (Aₙ n i).1 x) →
        (∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] fun x => (A i).1 x) →
        Tendsto A₄ₙ atTop (nhds A₄) →
        (∀ n i, ((fun x : E4 => a₃ₙ n i x) =ᵐ[μ] fun x => (aₙ n i).val.1 x) ∧
          ((fun x : E4 => a₄ₙ n i x) =ᵐ[μ] fun x => (aₙ n i).val.1 x)) →
        (∀ i, ((fun x : E4 => a₃ i x) =ᵐ[μ] fun x => (a i).1 x) ∧
          ((fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).1 x)) →
        Tendsto a₃ₙ atTop (nhds a₃) →
        (∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => a₄ₙ n i x) atTop (nhds (a₄ i x))) →
        (∀ n, ∀ᵐ x ∂μ, ∀ i,
          (vₙ n).2.1 i x = (Uₙ n x : Matrix2) * matrixRead ((Aₙ n i).1 x) -
            matrixRead ((aₙ n i).val.1 x) * (Uₙ n x : Matrix2)) →
        (∀ n, traceNormal tr normal (aₙ n) =ᵐ[σ] (0 : Sphere → V)) →
        (∀ n, metricDelta ρ G (fun j => (aₙ n j).val) =ᵐ[μ] (0 : E4 → V)) →
        (∀ n, ∀ᵐ x ∂μ, ∀ i j,
          curvatureRow (fun k => (aₙ n k).val.1 x) (fun k j => (aₙ n j).val.2 k x) i j =
            actualAd (Uₙ n x) (Fₙ n i j x)) →
        Tendsto Fₙ atTop (nhds F) →
        Tendsto R l (nhds r) → (∀ᶠ n in l, ‖aₙ n‖ + ‖a₄ₙ n‖ ≤ R n) →
        ∃ (U : E4 → SU2) (a₀ : Fin 4 → X),
          (∀ i, (a₀ i).val = a i) ∧ weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ γ, (fun x : E4 => U (O γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x = (U x : Matrix2) * matrixRead ((A i).1 x) -
            matrixRead ((a i).1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a₀ =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta ρ G a =ᵐ[μ] (0 : E4 → V) ∧ ‖a₀‖ + ‖a₄‖ ≤ r ∧
          ∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).1 x) (fun k j => (a j).2 k x) i j =
              actualAd (U x) (F i j x)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def WeakAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (l : Filter ℕ) (x : E) : Prop :=
  ∀ φ : E →L[ℝ] ℝ, Tendsto (fun n => φ (u n)) l (nhds (φ x))

private theorem WeakAlong.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℕ → E} {l : Filter ℕ} {x : E}
    (hu : WeakAlong u l x) (T : E →L[ℝ] F) :
    WeakAlong (fun n => T (u n)) l (T x) :=
  fun φ => hu (φ.comp T)

private theorem weak_of_strong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : Filter ℕ} {x : E} (hu : Tendsto u l (nhds x)) : WeakAlong u l x :=
  fun φ => (φ.continuous.tendsto x).comp hu

private theorem WeakAlong.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : ℕ → E} {l : Filter ℕ} {x y : E} (hu : WeakAlong u l x) (hw : WeakAlong w l y) :
    WeakAlong (fun n => u n + w n) l (x + y) := by
  intro φ
  simpa only [map_add] using (hu φ).add (hw φ)

private theorem WeakAlong.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : ℕ → E} {l : Filter ℕ} {x y : E} (hu : WeakAlong u l x) (hw : WeakAlong w l y) :
    WeakAlong (fun n => u n - w n) l (x - y) := by
  intro φ
  simpa only [map_sub] using (hu φ).sub (hw φ)

private theorem WeakAlong.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : ℕ → E} {l : Filter ℕ} {x : E} (hu : WeakAlong u l x) (h : ∀ n, u n = w n) :
    WeakAlong w l x := by
  rwa [← funext h]

private theorem WeakAlong.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : Filter ℕ} [l.NeBot] {x y : E}
    (hx : WeakAlong u l x) (hy : WeakAlong u l y) : x = y := by
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector'' ℝ (x - y)
  rw [map_sub, tendsto_nhds_unique (hx φ) (hy φ), sub_self] at hφ
  exact sub_eq_zero.mp (norm_eq_zero.mp hφ.symm)

private theorem WeakAlong.eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : Filter ℕ} [l.NeBot] {x : E} (h : WeakAlong u l x)
    (hz : ∀ n, u n = 0) : x = 0 :=
  h.unique ((weak_of_strong (u := fun _ => (0 : E)) tendsto_const_nhds).congr
    fun n => (hz n).symm)

private theorem WeakAlong.mem_closed_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : Filter ℕ} [l.NeBot] {x : E} (h : WeakAlong u l x)
    (S : Submodule ℝ E) (hclosed : IsClosed (S : Set E)) (hs : ∀ n, u n ∈ S) :
    x ∈ S := by
  let _ : IsClosed (S : Set E) := hclosed
  have hq : S.mkQL x = 0 := (h.map S.mkQL).eq_zero fun n => (Submodule.Quotient.mk_eq_zero (p := S)).mpr (hs n)
  exact (Submodule.Quotient.mk_eq_zero (p := S)).mp hq

private theorem weak_lift_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : E →ₗᵢ[ℝ] F)
    {u : ℕ → E} {l : Filter ℕ} {x : E} (h : WeakAlong (fun n => I (u n)) l (I x)) :
    WeakAlong u l x := by
  intro φ
  let e := I.equivRange
  obtain ⟨ψ, hext, _⟩ := exists_extension_norm_eq (LinearMap.range I.toLinearMap)
    (φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have he (y : E) : ψ (I y) = φ y := by
    have hP := hext (e y)
    change ψ (I y) = φ (e.symm (e y)) at hP
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hP
  simpa only [he] using h ψ

private def jetInclusion [Fact (1 ≤ (2 : ℝ≥0∞))] (X : Submodule ℝ (Jet 2)) :
    (Fin 4 → X) →ₗᵢ[ℝ] L2Field where
  toFun a i := a i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' a := by
    change ‖fun i => ((a i : X) : Jet 2)‖ = ‖a‖
    rfl

open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta normalFromGram)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (matrixConjugate the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)
open private isClosed_actual_specialUnitary from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
open private unitary_matrix_bound from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
open private matrixConjugate_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction
open private continuous_dtest multiply_lp_coefficient include_at_two ae_closed_ball finite_bulk from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph

private theorem actual_gauge_representative (Uₙ : ℕ → E4 → SU2) (f : Lp Matrix2 2 μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (f x))) :
    ∃ U : E4 → SU2, Measurable U ∧ ((fun x : E4 => f x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (U x : Matrix2)) := by
  classical
  let S : Set Matrix2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
  let U (x : E4) : SU2 := if hx : f x ∈ S then ⟨f x, hx⟩ else 1
  have hMeas : Measurable (fun x : E4 => f x) := by
    change Measurable (fun (x : E4) (i j : Fin 2) => f x i j)
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      ((continuous_id.matrix_elem i j).comp_stronglyMeasurable (Lp.stronglyMeasurable f)).measurable
  have hClosed : IsClosed (S : Set (Fin 2 → Fin 2 → ℂ)) := isClosed_actual_specialUnitary
  have hS : MeasurableSet {x : E4 | f x ∈ S} := hMeas hClosed.measurableSet
  have hCast : Measurable (fun x : E4 => (U x : Matrix2)) := by
    have hRead : (fun x : E4 => (U x : Matrix2)) =
        {x : E4 | f x ∈ S}.piecewise (fun x => f x) (fun _ => 1) := by
      funext x
      by_cases hx : f x ∈ S <;> simp [U, hx]
    rw [hRead]
    exact hMeas.piecewise hS measurable_const
  have hEq : (fun x : E4 => f x) =ᵐ[μ] fun x => (U x : Matrix2) := by
    filter_upwards [h] with x hx
    have hmem : f x ∈ S :=
      isClosed_actual_specialUnitary.mem_of_tendsto hx (Eventually.of_forall fun n => (Uₙ n x).property)
    simp [U, hmem]
  refine ⟨U, hCast.subtype_mk, hEq, ?_⟩
  filter_upwards [h, hEq] with x hx he
  exact he ▸ hx

private theorem actual_deck_limit {Γ : Type u} (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (Uₙ : ℕ → E4 → SU2) (U : E4 → SU2)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (U x : Matrix2)))
    (hdeck : ∀ n γ, (fun x : E4 => Uₙ n (O γ x)) =ᵐ[μ] fun x => τ γ * Uₙ n x * (τ γ)⁻¹) :
    ∀ γ, (fun x : E4 => U (O γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹ := by
  intro γ
  have hpres := the_actual_orthogonal_unit_ball_preserves_its_restricted_volume (O γ)
  have hall : ∀ᵐ x ∂μ, ∀ n, Uₙ n (O γ x) = τ γ * Uₙ n x * (τ γ)⁻¹ :=
    ae_all_iff.mpr fun n => hdeck n γ
  filter_upwards [hlim, hpres.quasiMeasurePreserving.ae hlim, hall] with x hx hOx hE
  apply Subtype.ext
  change (U (O γ x) : Matrix2) = matrixConjugate (τ γ) (U x : Matrix2)
  apply tendsto_nhds_unique hOx
  convert ((matrixConjugate_continuous (τ γ)).tendsto (U x : Matrix2)).comp hx using 1
  funext n
  exact congrArg (fun g : SU2 => (g : Matrix2)) (hE n)

private def firstMatrix [Fact (1 ≤ (2 : ℝ≥0∞))] (i : Fin 4) :
    GaugeSecondJet →L[ℝ] Lp Matrix2 2 μ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

set_option backward.isDefEq.respectTransparency false in
private def secondMatrix [Fact (1 ≤ (2 : ℝ≥0∞))] (i j : Fin 4) :
    GaugeSecondJet →L[ℝ] Lp Matrix2 2 μ :=
  let T : GaugeSecondJet →L[ℝ] ((Fin 4 → Lp Matrix2 2 μ) × (Fin 4 → Fin 4 → Lp Matrix2 2 μ)) :=
    ContinuousLinearMap.snd ℝ _ _
  let T' : GaugeSecondJet →L[ℝ] (Fin 4 → Fin 4 → Lp Matrix2 2 μ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp T
  let P : (Fin 4 → Fin 4 → Lp Matrix2 2 μ) →L[ℝ] (Fin 4 → Lp Matrix2 2 μ) :=
    ContinuousLinearMap.proj i
  (ContinuousLinearMap.proj j).comp (P.comp T')

private theorem compact_test_map (ψ : E4 → ℝ) (hψ : Continuous ψ) :
    ∃ T : Lp Matrix2 2 μ →L[ℝ] Matrix2, ∀ f, T f = ∫ x : E4, ψ x • f x ∂μ := by
  let _ : IsFiniteMeasure μ := finite_bulk
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hψ.continuousOn
  have hMem : MemLp ψ 2 μ := (memLp_top_of_bound hψ.aestronglyMeasurable C
    (ae_closed_ball.mono fun x hx => hC x hx)).mono_exponent le_top
  let B : ℝ →L[ℝ] Matrix2 →L[ℝ] Matrix2 := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨B.lpPairing μ 2 2 (hMem.toLp ψ), fun f => ?_⟩
  refine (B.lpPairing_eq_integral (hMem.toLp ψ) f).trans ?_
  apply integral_congr_ae
  filter_upwards [hMem.coeFn_toLp] with x hx
  simp only [hx, B, ContinuousLinearMap.lsmul_apply]

private theorem weak_second_limit
    (u : ℕ → GaugeSecondJet) (v : GaugeSecondJet) (l : Filter ℕ) [l.NeBot]
    (h : WeakAlong u l v) (hs : ∀ n, weakMatrixSecond (u n)) :
    weakMatrixSecond v := by
  have pair_integrals (P Q : GaugeSecondJet →L[ℝ] Lp Matrix2 2 μ)
      (φ ψ : E4 → ℝ) (hf : Continuous φ) (hg : Continuous ψ)
      (hz : ∀ n, (∫ x : E4, φ x • P (u n) x ∂μ) = -(∫ x : E4, ψ x • Q (u n) x ∂μ)) :
      (∫ x : E4, φ x • P v x ∂μ) = -(∫ x : E4, ψ x • Q v x ∂μ) := by
    obtain ⟨T, hT⟩ := compact_test_map φ hf
    obtain ⟨S, hS⟩ := compact_test_map ψ hg
    have he := ((h.map (T.comp P)).add (h.map (S.comp Q))).eq_zero fun n => by
      change T (P (u n)) + S (Q (u n)) = 0
      rw [hT, hS, hz, neg_add_cancel]
    change T (P v) + S (Q v) = 0 at he
    rw [hT, hS] at he
    exact eq_neg_of_add_eq_zero_left he
  refine ⟨?_, ?_⟩
  · intro i φ hφ hc hsupp
    exact pair_integrals (firstMatrix i) (ContinuousLinearMap.fst ℝ (Lp Matrix2 2 μ) ((Fin 4 → Lp Matrix2 2 μ) × (Fin 4 → Fin 4 → Lp Matrix2 2 μ))) φ (direction φ i)
      hφ.continuous (continuous_dtest hφ i) fun n => (hs n).1 i φ hφ hc hsupp
  · intro i j φ hφ hc hsupp
    exact pair_integrals (secondMatrix i j) (firstMatrix i) φ (direction φ j)
      hφ.continuous (continuous_dtest hφ j) fun n => (hs n).2 i j φ hφ hc hsupp


private def valueAt [Fact (1 ≤ (2 : ℝ≥0∞))] (j : Fin 4) :
    L2Field →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj j)

private def derivativeAt [Fact (1 ≤ (2 : ℝ≥0∞))] (i j : Fin 4) :
    L2Field →L[ℝ] Lp V 2 μ :=
  let J : L2Field →L[ℝ] (Fin 4 → Lp V 2 μ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj j)
  (ContinuousLinearMap.proj i).comp J

private theorem continuous_actual_normal (g : MetricField) (ρ : E4 → ℝ) (G : MetricField)
    (normal : Sphere → Fin 4 → ℝ) (hg : ∀ i j, ContDiff ℝ ∞ fun x => g x i j)
    (hp : ∀ x ∈ ClosedBall, (g x).PosDef) (hr : physicalCoefficientRows g ρ G normal) :
    ∀ j, Continuous (fun θ : Sphere => normal θ j) := by
  have hg' : Continuous g := continuous_matrix fun i j => (hg i j).continuous
  have hθ (θ : Sphere) : (θ : E4) ∈ ClosedBall := Metric.sphere_subset_closedBall θ.property
  have hInv : Continuous (fun θ : Sphere => (g θ)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have h : ContinuousAt (Ring.inverse : ℝ → ℝ) (g θ).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hp θ (hθ θ)).det_pos.ne'
    have hAt : ContinuousAt (fun x : E4 => (g x)⁻¹) (θ : E4) :=
      (continuousAt_matrix_inv (g θ) h).comp hg'.continuousAt
    exact hAt.comp continuous_subtype_val.continuousAt
  let c (θ : Sphere) (i : Fin 4) : ℝ := (θ : E4) i
  let a (θ : Sphere) := ((g θ)⁻¹).mulVec (c θ)
  have hc (i : Fin 4) : Continuous (fun θ => c θ i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have ha (i : Fin 4) : Continuous (fun θ => a θ i) := by
    change Continuous (fun θ : Sphere => ∑ j : Fin 4, (g θ)⁻¹ i j * c θ j)
    exact continuous_finsetSum _ fun j _ => (hInv.matrix_elem i j).mul (hc j)
  have hDen : Continuous (fun θ => Real.sqrt (dotProduct (c θ) (a θ))) := by
    apply Real.continuous_sqrt.comp
    change Continuous (fun θ : Sphere => ∑ j : Fin 4, c θ j * a θ j)
    exact continuous_finsetSum _ fun j _ => (hc j).mul (ha j)
  have hDenNe (θ : Sphere) : Real.sqrt (dotProduct (c θ) (a θ)) ≠ 0 := by
    have hNo : c θ ≠ 0 := by
      intro he
      have hZ : (θ : E4) = 0 := by
        ext i
        exact congrFun he i
      have hD := θ.property
      rw [Metric.mem_sphere, hZ, dist_self] at hD
      norm_num at hD
    exact (Real.sqrt_pos.2 ((hp θ (hθ θ)).inv.dotProduct_mulVec_pos hNo)).ne'
  intro j
  convert (hDen.inv₀ hDenNe).mul (ha j) using 1
  funext θ
  rw [hr.2.2.2 θ]
  rfl

private theorem actual_normal_trace_map [Fact (1 ≤ (2 : ℝ≥0∞))]
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X) (normal : Sphere → Fin 4 → ℝ)
    (hn : ∀ j, Continuous fun θ => normal θ j) :
    ∃ T : (Fin 4 → X) →L[ℝ] Lp V 2 σ,
      ∀ a, (fun θ => T a θ) =ᵐ[σ] traceNormal tr normal a := by
  classical
  have hCompact : IsCompact (univ : Set Sphere) := isCompact_univ
  have hMaps (j : Fin 4) : ∃ M : Lp V 2 σ →L[ℝ] Lp V 2 σ,
      ∀ f, (fun θ => M f θ) =ᵐ[σ] fun θ => normal θ j • f θ := by
    obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn (hn j).continuousOn
    let B := max C 0
    obtain ⟨M, _, hM⟩ := multiply_lp_coefficient (p := 2) (normal · j) (le_max_right C 0)
      (hn j).measurable (ae_of_all σ fun θ => (hC θ (mem_univ θ)).trans (le_max_left C 0))
    exact ⟨M, hM⟩
  choose M hM using hMaps
  let L (j : Fin 4) : (Fin 4 → X) →L[ℝ] Lp V 2 σ :=
    (M j).comp (tr.comp (ContinuousLinearMap.proj j))
  refine ⟨∑ j, L j, fun a => ?_⟩
  have hReads : ∀ᵐ θ ∂σ, ∀ j, (L j a) θ = normal θ j • tr (a j) θ :=
    ae_all_iff.mpr fun j => hM j (tr (a j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => L j a), hReads] with θ hSum hPoint
  change ((∑ j : Fin 4, L j) a) θ = ∑ j : Fin 4, normal θ j • tr (a j) θ
  rw [_root_.sum_apply]
  simpa only [Finset.sum_apply, hPoint] using hSum

private theorem actual_delta_map [Fact (1 ≤ (2 : ℝ≥0∞))]
    (ρ : E4 → ℝ) (G : MetricField) (hρ : Continuous ρ)
    (hG : ∀ i j, ContDiff ℝ ∞ fun x => G x i j)
    (hPos : ∀ x ∈ ClosedBall, 0 < ρ x) :
    ∃ D : L2Field →L[ℝ] Lp V 2 μ, ∀ a, (fun x => D a x) =ᵐ[μ] metricDelta ρ G a := by
  classical
  let dG (i j : Fin 4) : E4 → ℝ := direction (fun x => G x i j) i
  have hdG (i j : Fin 4) : Continuous (dG i j) := continuous_dtest (hG i j) i
  have hinv : ContinuousOn (fun x => -(ρ x)⁻¹) ClosedBall :=
    (hρ.continuousOn.inv₀ fun x hx => (hPos x hx).ne').neg
  have bounded_map (w : E4 → ℝ) (hw : Continuous w) :
      ∃ M : Lp V 2 μ →L[ℝ] Lp V 2 μ,
        ∀ f, (fun x => M f x) =ᵐ[μ] fun x => (-(ρ x)⁻¹ * w x) • f x := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn
      (hinv.mul hw.continuousOn)
    obtain ⟨M, _, hM⟩ := multiply_lp_coefficient (p := 2) (fun x => -(ρ x)⁻¹ * w x)
      (le_max_right C 0) ((hρ.measurable.inv.neg).mul hw.measurable)
      (ae_closed_ball.mono fun x hx => (hC x hx).trans (le_max_left C 0))
    exact ⟨M, hM⟩
  choose H hH using fun i j => bounded_map (dG i j) (hdG i j)
  choose M hM using fun i j => bounded_map (fun x => G x i j) (hG i j).continuous
  let T (i j : Fin 4) : L2Field →L[ℝ] Lp V 2 μ :=
    (H i j).comp (valueAt j) + (M i j).comp (derivativeAt i j)
  refine ⟨∑ i, ∑ j, T i j, fun a => ?_⟩
  have hRead (i j : Fin 4) : (fun x => T i j a x) =ᵐ[μ]
      fun x => (-(ρ x)⁻¹ * dG i j x) • (a j).1 x +
        (-(ρ x)⁻¹ * G x i j) • (a j).2 i x := by
    filter_upwards [Lp.coeFn_add (H i j (valueAt j a)) (M i j (derivativeAt i j a)),
      hH i j (valueAt j a), hM i j (derivativeAt i j a)] with x hSum hFirst hSecond
    change (H i j (valueAt j a) + M i j (derivativeAt i j a)) x = _
    exact hSum.trans (congrArg₂ (· + ·) hFirst hSecond)
  have hInner (i : Fin 4) := Lp.coeFn_finsetSum Finset.univ (fun j => T i j a)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, T i j a),
    ae_all_iff.mpr hInner, ae_all_iff.mpr fun i => ae_all_iff.mpr (hRead i)] with x ho hi hr
  simp only [Finset.sum_apply] at ho hi
  simp only [_root_.sum_apply, ho, hi, hr, metricDelta, physicalDelta,
    Finset.smul_sum, smul_add, mul_smul, dG, direction]

private theorem eventual_norm_le_from_ae (a₄ₙ : ℕ → Fin 4 → Lp V 4 μ)
    (a₄ : Fin 4 → Lp V 4 μ)
    (hae : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => a₄ₙ n i x) atTop (nhds (a₄ i x)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ‖a₄‖ - ε ≤ ‖a₄ₙ n‖ := by
  have hrow (i : Fin 4) : ∀ᶠ n in atTop, ‖a₄ i‖ - ε ≤ ‖a₄ₙ n i‖ := by
    by_cases hz : ‖a₄ i‖ - ε ≤ 0
    · exact Eventually.of_forall fun n => hz.trans (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)
    have hp : 0 < ‖a₄ i‖ - ε := lt_of_not_ge hz
    have hf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4)
      (fun n => Lp.aestronglyMeasurable (a₄ₙ n i))
      (fun x => a₄ i x) (Lp.aestronglyMeasurable (a₄ i)) (hae.mono fun x hx => hx i)
    have h₁ : ENNReal.ofReal (‖a₄ i‖ - ε) < eLpNorm (a₄ i) 4 μ := by
      rw [← ENNReal.ofReal_toReal (Lp.memLp (a₄ i)).eLpNorm_ne_top, ← Lp.norm_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hp (sub_lt_self _ hε))).mpr (sub_lt_self _ hε)
    filter_upwards [eventually_lt_of_lt_liminf (h₁.trans_le hf)] with n hn
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (Lp.memLp (a₄ₙ n i)).eLpNorm_ne_top).mpr hn
    rw [ENNReal.toReal_ofReal hp.le, ← Lp.norm_def] at hh
    exact hh.le
  filter_upwards [eventually_all.mpr hrow] with n hn
  have hPi : ‖a₄‖ ≤ ‖a₄ₙ n‖ + ε := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hε.le)]
    intro i
    have hni := norm_le_pi_norm (a₄ₙ n) i
    linarith [hn i]
  linarith


open scoped NNReal

open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open private productLp_read add_read sub_read from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets

private theorem bounded_ae_limit_strong {W : Type*} [NormedAddCommGroup W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h0 : p ≠ 0) (ht : p ≠ ⊤) (f : ℕ → E4 → W) (g : E4 → W)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ n x, ‖f n x‖ ≤ 1) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    ∃ (w : ℕ → Lp W p μ) (W : Lp W p μ), Tendsto w atTop (nhds W) ∧
      (∀ n, (fun x => w n x) =ᵐ[μ] f n) ∧ (fun x => W x) =ᵐ[μ] g := by
  let _ : IsFiniteMeasure μ := finite_bulk
  have hMf (n : ℕ) : MemLp (f n) p μ :=
    (memLp_top_of_bound (hf n) 1 (ae_of_all μ (hfb n))).mono_exponent le_top
  have hMg : MemLp g p μ :=
    (memLp_top_of_bound hg 1 (ae_of_all μ hgb)).mono_exponent le_top
  refine ⟨fun n => (hMf n).toLp (f n), hMg.toLp g, ?_, fun n => (hMf n).coeFn_toLp, hMg.coeFn_toLp⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hMf g hMg).mpr
  have hp : 0 < p.toReal := ENNReal.toReal_pos h0 ht
  let h (n : ℕ) (x : E4) : ℝ≥0∞ := ‖f n x - g x‖ₑ ^ p.toReal
  have hAe (n : ℕ) : AEMeasurable (h n) μ :=
    ((hf n).sub hg).enorm.pow_const _
  have hBound (n : ℕ) : h n ≤ᵐ[μ] fun _ => (2 : ℝ≥0∞) ^ p.toReal := by
    apply ae_of_all
    intro x
    have hn : ‖f n x - g x‖ ≤ 2 := by
      calc
        _ ≤ ‖f n x‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hfb n x) (hgb x)
        _ = _ := by norm_num
    exact ENNReal.rpow_le_rpow (by
      rw [← ofReal_norm]
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hn) hp.le
  have hFin : (∫⁻ _ : E4, (2 : ℝ≥0∞) ^ p.toReal ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      (measure_ne_top μ univ)
  have hAt : ∀ᵐ x ∂μ, Tendsto (fun n => h n x) atTop (nhds (0 : ℝ≥0∞)) := by
    filter_upwards [hLim] with x hx
    have hx' : Tendsto (fun n => f n x - g x) atTop (nhds (0 : W)) := by
      simpa only [sub_self] using hx.sub (tendsto_const_nhds (x := g x))
    have hh := hx'.enorm
    rw [enorm_zero] at hh
    have hpow : Tendsto (fun n => ‖f n x - g x‖ₑ ^ p.toReal) atTop
        (nhds ((0 : ℝ≥0∞) ^ p.toReal)) :=
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp hh
    simpa only [h, ENNReal.zero_rpow_of_pos hp] using hpow
  have hIntegral := tendsto_lintegral_of_dominated_convergence' _ hAe hBound hFin hAt
  rw [lintegral_zero] at hIntegral
  have hPower := (ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).continuousAt.tendsto.comp hIntegral
  have hNorm (n : ℕ) : eLpNorm (f n - g) p μ = eLpNorm' (f n - g) p.toReal μ :=
    eLpNorm_eq_eLpNorm' h0 ht ((hf n).sub hg)
  simpa only [hNorm, eLpNorm', Pi.sub_apply, Function.comp_def, h, one_div,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using hPower

private theorem gauge_matrix_strong {p : ℝ≥0∞} [Fact (1 ≤ p)] (h0 : p ≠ 0) (ht : p ≠ ⊤)
    (Uₙ : ℕ → E4 → SU2) (U : E4 → SU2) (gₙ : ℕ → Lp Matrix2 2 μ) (g : Lp Matrix2 2 μ)
    (hM : ∀ n, (fun x => gₙ n x) =ᵐ[μ] fun x => (Uₙ n x : Matrix2))
    (hU : (fun x => g x) =ᵐ[μ] fun x => (U x : Matrix2))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (U x : Matrix2))) :
    ∃ (w : ℕ → Lp Matrix2 p μ) (W : Lp Matrix2 p μ), Tendsto w atTop (nhds W) ∧
      (∀ n, (fun x => w n x) =ᵐ[μ] fun x => (Uₙ n x : Matrix2)) ∧
      (fun x => W x) =ᵐ[μ] fun x => (U x : Matrix2) := by
  exact bounded_ae_limit_strong h0 ht _ _
    (fun n => (Lp.aestronglyMeasurable (gₙ n)).congr (hM n))
    ((Lp.aestronglyMeasurable g).congr hU)
    (fun n x => unitary_matrix_bound (Uₙ n x)) (fun x => unitary_matrix_bound (U x)) h

private theorem matrix_to_one :
    ∃ J : Lp Matrix2 2 μ →L[ℝ] Lp Matrix2 1 μ,
      ∀ f, (fun x => J f x) =ᵐ[μ] fun x => f x := by
  let _ : IsFiniteMeasure μ := finite_bulk
  let hC : MemLp (fun _ : E4 => (1 : ℝ)) 2 μ := memLp_const _
  let B : ℝ →L[ℝ] Matrix2 →L[ℝ] Matrix2 := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨B.holderL μ 2 2 1 (hC.toLp _), fun f => ?_⟩
  change (fun x => B.holder 1 (hC.toLp _) f x) =ᵐ[μ] _
  filter_upwards [B.coeFn_holder (r := 1) (hC.toLp _) f, hC.coeFn_toLp] with x hx hc
  simpa only [B, hc, ContinuousLinearMap.lsmul_apply, one_smul] using hx

private abbrev fourThirds : ℝ≥0∞ := ((4 / 3 : ℝ≥0) : ℝ≥0∞)

local instance : Fact (1 ≤ fourThirds) := ⟨by
  change ((1 : ℝ≥0) : ℝ≥0∞) ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞)
  exact ENNReal.coe_le_coe.mpr ((one_le_div (by norm_num : (0 : ℝ≥0) < 3)).mpr (by norm_num))⟩

local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 2 fourThirds where
  inv_add_inv_eq_inv := by
    change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ((4 / 3 : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (4 / 3 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num

local instance : ENNReal.HolderTriple fourThirds (4 : ℝ≥0∞) 1 where
  inv_add_inv_eq_inv := by
    change (((4 / 3 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ((1 : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [← ENNReal.coe_inv (by norm_num : (4 / 3 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num

private theorem actual_coefficient_strong {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hExp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
    (aₙ : ℕ → Fin 4 → Lp V p μ) (a : Fin 4 → Lp V p μ)
    (bₙ : ℕ → L2Field) (b : L2Field)
    (ha : Tendsto aₙ atTop (nhds a))
    (hₙ : ∀ n i, (fun x => aₙ n i x) =ᵐ[μ] fun x => (bₙ n i).1 x)
    (h : ∀ i, (fun x => a i x) =ᵐ[μ] fun x => (b i).1 x) :
    ∀ i, Tendsto (fun n => (bₙ n i).1) atTop (nhds (b i).1) := by
  obtain ⟨I, hI⟩ := include_at_two hp hExp
  let J : Lp V p μ →L[ℝ] Lp V 2 μ := I
  have hJ (f : Lp V p μ) : (fun x => J f x) =ᵐ[μ] fun x => f x := hI f
  intro i
  have hN (n : ℕ) : J (aₙ n i) = (bₙ n i).1 := Lp.ext ((hJ _).trans (hₙ n i))
  have hB : J (a i) = (b i).1 := Lp.ext ((hJ _).trans (h i))
  have hPi := (continuous_apply i).continuousAt.tendsto.comp ha
  have hLim : Tendsto (fun n => J (aₙ n i)) atTop (nhds (J (a i))) :=
    (J.continuous.tendsto (a i)).comp hPi
  simpa only [hN, hB] using hLim


private theorem bilinear_tendsto {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (M : E →L[ℝ] F →L[ℝ] G)
    {u : ℕ → E} {w : ℕ → F} {l : Filter ℕ} {x : E} {y : F}
    (hu : Tendsto u l (nhds x)) (hw : Tendsto w l (nhds y)) :
    Tendsto (fun n => M (u n) (w n)) l (nhds (M x y)) :=
  (M.continuous₂.tendsto (x, y)).comp (hu.prodMk_nhds hw)

private theorem reverse_gauge_rows_limit (l : Filter ℕ) [l.NeBot] (hTop : l ≤ atTop)
    (Aₙ b : ℕ → L2Field) (A a : L2Field) (vₙ : ℕ → GaugeSecondJet) (v : GaugeSecondJet)
    (Uₙ : ℕ → E4 → SU2) (U : E4 → SU2)
    (Wₙ : ℕ → Lp Matrix2 2 μ) (W : Lp Matrix2 2 μ)
    (readLp : Lp V 2 μ →L[ℝ] Lp Matrix2 2 μ)
    (m : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2)
    (hm : ∀ X Y, m X Y = X * Y)
    (J : Lp Matrix2 2 μ →L[ℝ] Lp Matrix2 1 μ)
    (hJ : ∀ f, (fun x => J f x) =ᵐ[μ] fun x => f x)
    (readLp_ae : ∀ f, (fun x => readLp f x) =ᵐ[μ] fun x => matrixRead (f x))
    (hv : WeakAlong vₙ l v) (hW : Tendsto Wₙ atTop (nhds W))
    (hWₙRead : ∀ n, (fun x => Wₙ n x) =ᵐ[μ] fun x => (Uₙ n x : Matrix2))
    (hWRead : (fun x => W x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hReadAStrong : ∀ i, Tendsto (fun n => readLp ((Aₙ n i).1)) atTop (nhds (readLp ((A i).1))))
    (hReadASStrong : ∀ i, Tendsto (fun n => readLp ((b n i).1)) atTop (nhds (readLp ((a i).1))))
    (hReverse : ∀ n, ∀ᵐ x ∂μ, ∀ i,
      (vₙ n).2.1 i x = (Uₙ n x : Matrix2) * matrixRead ((Aₙ n i).1 x) -
        matrixRead ((b n i).1 x) * (Uₙ n x : Matrix2)) :
    ∀ᵐ x ∂μ, ∀ i, v.2.1 i x = (U x : Matrix2) * matrixRead ((A i).1 x) -
      matrixRead ((a i).1 x) * (U x : Matrix2) := by
  let m₂ := m.holderL μ 2 2 1
  apply ae_all_iff.mpr
  intro i
  let rhs (g f h : Lp Matrix2 2 μ) := m₂ g f - m₂ h g
  have rhsStrong :
      Tendsto (fun n => rhs (Wₙ n) (readLp ((Aₙ n i).1)) (readLp ((b n i).1)))
        atTop (nhds (rhs W (readLp ((A i).1)) (readLp ((a i).1)))) :=
    (bilinear_tendsto m₂ hW (hReadAStrong i)).sub (bilinear_tendsto m₂ (hReadASStrong i) hW)
  have rhsRead {g f h : Lp Matrix2 2 μ} {u : E4 → SU2} {A a : Lp V 2 μ}
      (hg : (fun x => g x) =ᵐ[μ] fun x => (u x : Matrix2))
      (hf : (fun x => f x) =ᵐ[μ] fun x => matrixRead (A x))
      (hh : (fun x => h x) =ᵐ[μ] fun x => matrixRead (a x)) :
      (fun x => rhs g f h x) =ᵐ[μ] fun x => (u x : Matrix2) * matrixRead (A x) -
        matrixRead (a x) * (u x : Matrix2) :=
    sub_read (productLp_read m hm hg hf) (productLp_read m hm hh hg)
  have hN (n : ℕ) : J (firstMatrix i (vₙ n)) =
      rhs (Wₙ n) (readLp ((Aₙ n i).1)) (readLp ((b n i).1)) := by
    apply Lp.ext
    have hAE : (fun x => firstMatrix i (vₙ n) x) =ᵐ[μ] fun x =>
        (Uₙ n x : Matrix2) * matrixRead ((Aₙ n i).1 x) -
          matrixRead ((b n i).1 x) * (Uₙ n x : Matrix2) :=
      (hReverse n).mono fun x hx => hx i
    exact (hJ _).trans (hAE.trans
      (rhsRead (hWₙRead n) (readLp_ae (Aₙ n i).1) (readLp_ae (b n i).1)).symm)
  have hLeft := (hv.map (J.comp (firstMatrix i))).congr hN
  have hEq := hLeft.unique (weak_of_strong (rhsStrong.mono_left hTop))
  have h := (hJ (firstMatrix i v)).symm
  change (fun x => firstMatrix i v x) =ᵐ[μ] (fun x => J (firstMatrix i v) x) at h
  rw [show J (firstMatrix i v) = rhs W (readLp ((A i).1)) (readLp ((a i).1)) from hEq] at h
  exact h.trans (rhsRead hWRead (readLp_ae _) (readLp_ae _))

private theorem conjugate_curvature_limit (l : Filter ℕ) [l.NeBot] (hTop : l ≤ atTop)
    (b : ℕ → L2Field) (a : L2Field) (vₙ : ℕ → GaugeSecondJet) (v : GaugeSecondJet)
    (Uₙ : ℕ → E4 → SU2) (U : E4 → SU2) (Fₙ : ℕ → L2Curvature) (F : L2Curvature)
    (readLp : Lp V 2 μ →L[ℝ] Lp Matrix2 2 μ)
    (m : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2) (s : Matrix2 →L[ℝ] Matrix2)
    (hm : ∀ X Y, m X Y = X * Y) (hs : ∀ X, s X = star X)
    (J : Lp Matrix2 2 μ →L[ℝ] Lp Matrix2 1 μ)
    (hJ : ∀ f, (fun x => J f x) =ᵐ[μ] fun x => f x)
    (readLp_ae : ∀ f, (fun x => readLp f x) =ᵐ[μ] fun x => matrixRead (f x))
    (hb : WeakAlong b l a) (hF : Tendsto Fₙ atTop (nhds F))
    (hValue : ∀ n, (fun x => (vₙ n).1 x) =ᵐ[μ] fun x => (Uₙ n x : Matrix2))
    (hURead : (fun x => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hULim : ∀ᵐ x ∂μ, Tendsto (fun n => (Uₙ n x : Matrix2)) atTop (nhds (U x : Matrix2)))
    (hReadASStrong : ∀ i, Tendsto (fun n => readLp ((b n i).1)) atTop (nhds (readLp ((a i).1))))
    (hCurv : ∀ n, ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (b n k).1 x) (fun k j => (b n j).2 k x) i j =
        actualAd (Uₙ n x) (Fₙ n i j x)) :
    ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (a k).1 x) (fun k j => (a j).2 k x) i j =
        actualAd (U x) (F i j x) := by
  let m₂ := m.holderL μ 2 2 1
  obtain ⟨inj, hSub, hAdd, hBracket, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  obtain ⟨Hₙ, H, hH, hHₙRead, hHRead⟩ := gauge_matrix_strong
    (p := 4) (by norm_num) (by simp) Uₙ U (fun n => (vₙ n).1) v.1
    hValue hURead hULim
  let S := s.compLpL 4 μ
  have inverseRead {g : Lp Matrix2 4 μ} {u : E4 → SU2}
      (hu : (fun x => g x) =ᵐ[μ] fun x => (u x : Matrix2)) :
      (fun x => S g x) =ᵐ[μ] fun x => ((u x)⁻¹ : SU2) := by
    filter_upwards [s.coeFn_compLpL g, hu] with x hsg hx
    change S g x = (star (u x : Matrix2))
    exact hsg.trans ((congrArg (fun X : Matrix2 => s X) hx).trans (hs _))
  let LM : Lp Matrix2 4 μ →L[ℝ] Lp Matrix2 2 μ →L[ℝ] Lp Matrix2 fourThirds μ :=
    m.holderL μ 4 2 fourThirds
  let RM : Lp Matrix2 fourThirds μ →L[ℝ] Lp Matrix2 4 μ →L[ℝ] Lp Matrix2 1 μ :=
    m.holderL μ fourThirds 4 1
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  let der : L2Field →L[ℝ] Lp Matrix2 1 μ :=
    J.comp (readLp.comp (derivativeAt i j - derivativeAt j i))
  let quadratic (c : L2Field) : Lp Matrix2 1 μ :=
    m₂ (readLp ((c i).1)) (readLp ((c j).1)) - m₂ (readLp ((c j).1)) (readLp ((c i).1))
  let lhs (c : L2Field) : Lp Matrix2 1 μ := der c + quadratic c
  have hQuad : Tendsto (fun n => quadratic (b n)) atTop (nhds (quadratic a)) :=
    (bilinear_tendsto m₂ (hReadASStrong i) (hReadASStrong j)).sub
      (bilinear_tendsto m₂ (hReadASStrong j) (hReadASStrong i))
  have hLhsWeak : WeakAlong (fun n => lhs (b n)) l (lhs a) :=
    (hb.map der).add (weak_of_strong (hQuad.mono_left hTop))
  have hLhsRead (c : L2Field) : (fun x => lhs c x) =ᵐ[μ] fun x =>
      matrixRead (curvatureRow (fun k => (c k).1 x) (fun k j => (c j).2 k x) i j) := by
    have hDer := (hJ _).trans (readLp_ae
      ((derivativeAt i j - derivativeAt j i) c))
    have hDer' : (fun x => der c x) =ᵐ[μ] fun x =>
        matrixRead ((c j).2 i x) - matrixRead ((c i).2 j x) := by
      filter_upwards [hDer, Lp.coeFn_sub ((c j).2 i) ((c i).2 j)] with x hd hsub
      refine hd.trans ?_
      change matrixRead (((c j).2 i - (c i).2 j) x) = _
      rw [show ((c j).2 i - (c i).2 j) x = (c j).2 i x - (c i).2 j x from hsub, hSub]
    have hQuadRead : (fun x => quadratic c x) =ᵐ[μ] fun x =>
        matrixRead ((c i).1 x) * matrixRead ((c j).1 x) -
        matrixRead ((c j).1 x) * matrixRead ((c i).1 x) :=
      sub_read (productLp_read m hm (readLp_ae ((c i).1)) (readLp_ae ((c j).1)))
        (productLp_read m hm (readLp_ae ((c j).1)) (readLp_ae ((c i).1)))
    refine (add_read hDer' hQuadRead).trans (ae_of_all μ fun x => ?_)
    let P := (c j).2 i x
    let Q := (c i).2 j x
    let M := (c i).1 x
    let N := (c j).1 x
    let B := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket M N
    change (matrixRead P - matrixRead Q) + (matrixRead M * matrixRead N - matrixRead N * matrixRead M) =
      matrixRead (P - Q + B)
    exact (congrArg₂ (· + ·) (hSub P Q).symm (hBracket M N).symm).trans (hAdd (P - Q) B).symm
  let rhs (g : Lp Matrix2 4 μ) (f : Lp V 2 μ) : Lp Matrix2 1 μ :=
    RM (LM g (readLp f)) (S g)
  have hRhsRead {g : Lp Matrix2 4 μ} {f : Lp V 2 μ} {U : E4 → SU2}
      (hu : (fun x => g x) =ᵐ[μ] fun x => (U x : Matrix2)) :
      (fun x => rhs g f x) =ᵐ[μ] fun x => matrixRead (actualAd (U x) (f x)) :=
    (productLp_read m hm (productLp_read m hm hu (readLp_ae f)) (inverseRead hu)).trans
      (ae_of_all μ fun x => (hAd (U x) (f x)).symm)
  have hFRead : Tendsto (fun n => readLp (Fₙ n i j)) atTop (nhds (readLp (F i j))) :=
    (readLp.continuous.tendsto _).comp ((continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hF))
  have hRhsStrong : Tendsto (fun n => rhs (Hₙ n) (Fₙ n i j)) atTop (nhds (rhs H (F i j))) :=
    bilinear_tendsto RM (bilinear_tendsto LM hH hFRead) ((S.continuous.tendsto H).comp hH)
  have hN (n : ℕ) : lhs (b n) = rhs (Hₙ n) (Fₙ n i j) := by
    apply Lp.ext
    have hAE : (fun x => matrixRead
        (curvatureRow (fun k => (b n k).1 x) (fun k j => (b n j).2 k x) i j)) =ᵐ[μ]
        fun x => matrixRead (actualAd (Uₙ n x) (Fₙ n i j x)) :=
      (hCurv n).mono fun _ hx => congrArg matrixRead (hx i j)
    exact (hLhsRead _).trans (hAE.trans (hRhsRead (f := Fₙ n i j) (hHₙRead n)).symm)
  have hEq := (hLhsWeak.congr hN).unique (weak_of_strong (hRhsStrong.mono_left hTop))
  have hL := (hLhsRead a).symm
  rw [hEq] at hL
  exact (hL.trans (hRhsRead hHRead)).mono fun _ hx => inj hx

set_option backward.isDefEq.respectTransparency false in
theorem the_same_h1_gauge_limit_keeps_its_actual_coulomb_trace_and_curvature :
    ExpectedActualH1GaugeLimitKeepsItsCoulombTraceAndCurvature.{u} := by
  classical
  intro Γ _ O τ X tr hTraceGraph hClosed g G ρ N hg hPos hRows
    Aₙ A aₙ a Uₙ vₙ v A₄ₙ A₄ a₃ₙ a₃ a₄ₙ a₄ Fₙ F l R r
    hn hTop hWeak hvₙ hUAE hA₄ₙ hA₄ hA₄Strong ha₃ₙ ha₃ ha₃Strong ha₄AE
    hReverse hTrace hDelta hCurv hF hR hUpper
  let _ : l.NeBot := hn
  let b (n : ℕ) : L2Field := fun i => (aₙ n i).val
  have hPair : WeakAlong (fun n => (b n, vₙ n)) l (a, v) := hWeak
  have hb : WeakAlong b l a := by
    intro φ
    exact hPair (φ.comp (ContinuousLinearMap.fst ℝ L2Field GaugeSecondJet))
  have hv : WeakAlong vₙ l v := by
    intro φ
    exact hPair (φ.comp (ContinuousLinearMap.snd ℝ L2Field GaugeSecondJet))
  have haMem (i : Fin 4) : a i ∈ X :=
    (hb.map (ContinuousLinearMap.proj i : L2Field →L[ℝ] Jet 2)).mem_closed_submodule X hClosed
      (fun n => (aₙ n i).property)
  let a₀ (i : Fin 4) : X := ⟨a i, haMem i⟩
  have ha₀ : WeakAlong aₙ l a₀ := weak_lift_isometry (jetInclusion X) hb
  obtain ⟨U, hUMeas, hURead, hULim⟩ := actual_gauge_representative Uₙ v.1 hUAE
  have hVSecond : weakMatrixSecond v := weak_second_limit vₙ v l hv (fun n => (hvₙ n).1)
  have hDeck := actual_deck_limit O τ Uₙ U hULim (fun n γ => (hvₙ n).2.2.2 γ)
  obtain ⟨T, hT⟩ := actual_normal_trace_map tr N (continuous_actual_normal g ρ G N hg hPos hRows)
  have hTZ (n : ℕ) : T (aₙ n) = 0 :=
    Lp.ext ((hT _).trans ((hTrace n).trans (Lp.coeFn_zero V 2 σ).symm))
  have hTLimit : T a₀ = 0 := (ha₀.map T).eq_zero hTZ
  have hTraceLimit : traceNormal tr N a₀ =ᵐ[σ] (0 : Sphere → V) := by
    have h := (hT a₀).symm
    rw [hTLimit] at h
    exact h.trans (Lp.coeFn_zero V 2 σ)
  obtain ⟨D, hD⟩ := actual_delta_map ρ G hRows.1.continuous hRows.2.1
    (fun x hx => (hRows.2.2.1 x hx).1)
  have hDZ (n : ℕ) : D (b n) = 0 :=
    Lp.ext ((hD _).trans ((hDelta n).trans (Lp.coeFn_zero V 2 μ).symm))
  have hDLimit : D a = 0 := (hb.map D).eq_zero hDZ
  have hDeltaLimit : metricDelta ρ G a =ᵐ[μ] (0 : E4 → V) := by
    have h := (hD a).symm
    rw [hDLimit] at h
    exact h.trans (Lp.coeFn_zero V 2 μ)
  have hNorm : ‖a₀‖ + ‖a₄‖ ≤ r := by
    obtain ⟨φ, hφ, hnorm⟩ := exists_dual_vector'' ℝ a₀
    have hNormφ (n : ℕ) : φ (aₙ n) ≤ ‖aₙ n‖ := by
      calc
        _ ≤ ‖φ (aₙ n)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖aₙ n‖ := φ.le_opNorm _
        _ ≤ 1 * ‖aₙ n‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ = _ := one_mul _
    apply le_of_forall_pos_le_add
    intro ε hε
    have hLower := hTop (eventual_norm_le_from_ae a₄ₙ a₄ ha₄AE ε hε)
    have hEv : ∀ᶠ n in l, φ (aₙ n) + (‖a₄‖ - ε) ≤ R n := by
      filter_upwards [hLower, hUpper] with n hn hRn
      exact (add_le_add (hNormφ n) hn).trans hRn
    have hLim := le_of_tendsto_of_tendsto ((ha₀ φ).add tendsto_const_nhds) hR hEv
    have hnorm' : φ a₀ = ‖a₀‖ := hnorm
    rw [hnorm'] at hLim
    calc
      ‖a₀‖ + ‖a₄‖ = (‖a₀‖ + (‖a₄‖ - ε)) + ε := by ring
      _ ≤ r + ε := by simpa only [add_comm ε] using add_le_add_right hLim ε
  obtain ⟨read, _, hRead, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨m, s, _, hm, hs, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨J, hJ⟩ := matrix_to_one
  let readLp : Lp V 2 μ →L[ℝ] Lp Matrix2 2 μ := read.compLpL 2 μ
  have readLp_ae (f : Lp V 2 μ) :
      (fun x : E4 => readLp f x) =ᵐ[μ] fun x => matrixRead (f x) :=
    (read.coeFn_compLpL f).trans (ae_of_all μ fun x => hRead (f x))
  obtain ⟨Wₙ, W, hW, hWₙRead, hWRead⟩ := gauge_matrix_strong
    (p := 2) (by norm_num) (by simp) Uₙ U (fun n => (vₙ n).1) v.1
    (fun n => (hvₙ n).2.2.1) hURead hULim
  have hAStrong := actual_coefficient_strong (p := 4) (by norm_num) (by norm_num) A₄ₙ A₄
    Aₙ A hA₄Strong hA₄ₙ hA₄
  have haStrong := actual_coefficient_strong (p := 3) (by norm_num) (by norm_num) a₃ₙ a₃ b a
    ha₃Strong (fun n i => (ha₃ₙ n i).1) (fun i => (ha₃ i).1)
  have hReadAStrong (i : Fin 4) :
      Tendsto (fun n => readLp ((Aₙ n i).1)) atTop (nhds (readLp ((A i).1))) :=
    (readLp.continuous.tendsto _).comp (hAStrong i)
  have hReadASStrong (i : Fin 4) :
      Tendsto (fun n => readLp ((b n i).1)) atTop (nhds (readLp ((a i).1))) :=
    (readLp.continuous.tendsto _).comp (haStrong i)
  have hReverseLimit := reverse_gauge_rows_limit l hTop Aₙ b A a vₙ v Uₙ U Wₙ W
    readLp m hm J hJ readLp_ae hv hW hWₙRead hWRead hReadAStrong hReadASStrong hReverse
  have hCurvLimit := conjugate_curvature_limit l hTop b a vₙ v Uₙ U Fₙ F
    readLp m s hm hs J hJ readLp_ae hb hF (fun n => (hvₙ n).2.2.1) hURead hULim hReadASStrong hCurv
  exact ⟨U, a₀, fun _ => rfl, hVSecond, hUMeas, hURead, hDeck, hReverseLimit,
    hTraceLimit, hDeltaLimit, hNorm, hCurvLimit⟩



end KnotHolonomy.ProofExecution20261113.OriginalH1GaugeLimitKeepsItsActualCoulombRows
