import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta FieldJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd bracket curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume lebesgueWeakJet coordinateDerivative)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C pair3 signedPrincipal same_signed_principal_has_its_literal_trace_and_self_dual_rows)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
set_option maxHeartbeats 94000000
set_option maxRecDepth 33000
set_option synthInstance.maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 116000000
set_option maxHeartbeats 154000000
set_option maxRecDepth 52000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open private smooth_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- Each column is reconstructed in the original basis, without making a
second choice of coordinates on the adjoint space. -/
private theorem recover_columns (b : OrthonormalBasis (Fin 3) ℝ V) :
    ∃ D : Fin 4 → C →L[ℝ] V, ∀ (v : Fin 4 → V) (i : Fin 4),
      D i (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        colorRead b p.1 (v p.2))) = v i := by
  let read : Fin 3 → Fin 4 → C →L[ℝ] ℝ := fun c i =>
    PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) (c, i)
  let D : Fin 4 → C →L[ℝ] V := fun i =>
    ∑ c : Fin 3, (read c i).smulRight (b c)
  have value (z : C) (i : Fin 4) :
      D i z = ∑ c : Fin 3, z.ofLp (c, i) • b c := by
    unfold D
    rw [_root_.sum_apply]
    rfl
  refine ⟨D, ?_⟩
  intro v i
  rw [value]
  exact b.sum_repr (v i)

/-- An insertion includes the scalar row sign. Summing the four insertions
therefore realizes the signed encoding on an arbitrary vector of values. -/
private theorem signed_insertions (b : OrthonormalBasis (Fin 3) ℝ V) :
    ∃ S : Fin 4 → V →L[ℝ] C, ∀ F : Fin 4 → V,
      (∑ a : Fin 4, S a (F a)) =
        (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
          colorRead b p.1 ((if p.2 = 0 then (-1 : ℝ) else 1) • F p.2)) : C) := by
  let sign : Fin 4 → ℝ := fun a => if a = 0 then -1 else 1
  let row : Fin 4 → Fin 3 × Fin 4 → V →L[ℝ] ℝ := fun a p =>
    if p.2 = a then sign a • colorRead b p.1 else 0
  let L : Fin 4 → V →ₗ[ℝ] C := fun a =>
    { toFun := fun w => WithLp.toLp 2 (fun p => row a p w)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro p
        change row a p (v + w) = row a p v + row a p w
        exact map_add _ _ _
      map_smul' := by
        intro r w
        apply PiLp.ext
        intro p
        change row a p (r • w) = r • row a p w
        exact map_smul _ _ _ }
  let S : Fin 4 → V →L[ℝ] C := fun a => (L a).toContinuousLinearMap
  let P : Fin 3 × Fin 4 → C →L[ℝ] ℝ := fun p =>
    PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) p
  have project (p : Fin 3 × Fin 4) (a : Fin 4) (w : V) :
      P p (S a w) = row a p w := rfl
  refine ⟨S, ?_⟩
  intro F
  apply PiLp.ext
  intro p
  change P p (∑ a : Fin 4, S a (F a)) =
    colorRead b p.1 (sign p.2 • F p.2)
  rw [map_sum, Finset.sum_eq_single p.2]
  · rw [project]
    simp only [row, ite_true, _root_.smul_apply, map_smul]
  · intro a _ ha
    rw [project]
    simp only [row, ite_eq_right (Ne.symm ha), _root_.zero_apply]
  · simp

/-- The only differentiated coefficients in the correction are the
components of G in the fixed stereographic directions. -/
private theorem smooth_lower_rows (g G : MetricField) (ρ : E4 → ℝ)
    (N : Sphere → Fin 4 → ℝ) (h : physicalCoefficientRows g ρ G N)
    (a i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => lowerCorrection ρ G x a i) Ball := by
  have hρ : ContDiffOn ℝ ∞ (fun x => (ρ x)⁻¹) Ball := by
    apply h.1.contDiffOn.inv
    intro x hx
    exact (h.2.2.1 x (Metric.ball_subset_closedBall hx)).1.ne'
  have hpartial (j : Fin 4) :
      ContDiff ℝ ∞ (fun x =>
        fderiv ℝ (fun y => G y j i) x (S4StereographicMetric.basis j)) := by
    exact ((h.2.1 j i).fderiv_right (by simp)).clm_apply contDiff_const
  refine Fin.cases ?_ (fun r => ?_) a
  · simp only [lowerCorrection, Fin.cases_zero]
    apply hρ.mul
    apply ContDiffOn.sum
    intro j _
    exact (hpartial j).contDiffOn
  · simp only [lowerCorrection, Fin.cases_succ]
    exact contDiffOn_const

/-- Lift each scalar lower coefficient to a fixed map, then evaluate it
before combining the four signed rows. -/
private theorem lower_field (g G : MetricField) (ρ : E4 → ℝ)
    (N : Sphere → Fin 4 → ℝ) (h : physicalCoefficientRows g ρ G N)
    (D : Fin 4 → C →L[ℝ] V) (S : Fin 4 → V →L[ℝ] C) :
    ∃ A : E4 → C →L[ℝ] C, ContDiffOn ℝ ∞ A Ball ∧ ∀ (x : E4) (z : C),
      A x z = ∑ a : Fin 4, S a (∑ i : Fin 4, lowerCorrection ρ G x a i • D i z) := by
  let block : Fin 4 → Fin 4 → C →L[ℝ] C :=
    fun a i => (S a).comp (D i)
  let A : E4 → C →L[ℝ] C := fun x =>
    ∑ a : Fin 4, ∑ i : Fin 4, lowerCorrection ρ G x a i • block a i
  refine ⟨A, ?_, ?_⟩
  · unfold A
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro i _
    exact (smooth_lower_rows g G ρ N h a i).smul contDiffOn_const
  · intro x z
    unfold A
    rw [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [_root_.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [_root_.smul_apply, map_smul]
    rfl

set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The pair order is that of the native curvature. We keep both slots
independent up to the evaluation on the diagonal. -/
private theorem bracket_field (g : MetricField)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hp : ∀ x ∈ ClosedBall, (g x).PosDef)
    (D : Fin 4 → C →L[ℝ] V) (S : Fin 4 → V →L[ℝ] C) :
    ∃ T : E4 → C →L[ℝ] C →L[ℝ] C, ContDiffOn ℝ ∞ T Ball ∧
      ∀ (x : E4) (z : C),
        T x z z = ∑ a : Fin 4, S a (-quadraticRead (g x) (fun i => D i z) a) := by
  have hg' : ContDiffOn ℝ ∞ g Ball := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (hg i j).contDiffOn
  have hp' : ∀ x ∈ Ball, (g x).PosDef :=
    fun x hx => hp x (Metric.ball_subset_closedBall hx)
  let H : E4 → Fin 3 → Fin 6 → ℝ := fun x r p =>
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) (firstPairs r) p
  have hH (r : Fin 3) (p : Fin 6) :
      ContDiffOn ℝ ∞ (fun x => H x r p) Ball :=
    smooth_hodge hg' hp' (firstPairs r) p
  let B : Fin 6 → C →L[ℝ] C →L[ℝ] V := fun p =>
    bracket.bilinearComp (D (pairFirst p)) (D (pairSecond p))
  let K : Fin 4 → Fin 6 → C →L[ℝ] C →L[ℝ] C := fun a p =>
    (ContinuousLinearMap.compL ℝ C V C (S a)).comp (B p)
  let pairs : C → PairValues := fun z =>
    nativePairRead (fun i j => bracket (D i z) (D j z))
  have hK (a : Fin 4) (p : Fin 6) (z : C) :
      K a p z z = S a (pairs z p) := rfl
  let row : E4 → Fin 4 → C →L[ℝ] C →L[ℝ] C := fun x a =>
    Fin.cases 0 (fun r =>
      K r.succ (firstPairs r) + ∑ p : Fin 6, H x r p • K r.succ p) a
  have hsmooth (a : Fin 4) : ContDiffOn ℝ ∞ (fun x => row x a) Ball := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simp only [row, Fin.cases_zero]
      exact contDiffOn_const
    · simp only [row, Fin.cases_succ]
      apply contDiffOn_const.add
      apply ContDiffOn.sum
      intro p _
      have scalarSmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
          ContDiffOn ℝ ∞ (fun x => H x r p • v) Ball :=
        (hH r p).smul contDiffOn_const
      exact scalarSmooth (F := C →L[ℝ] C →L[ℝ] C) (K r.succ p)
  have heval (x : E4) (z : C) (a : Fin 4) :
      row x a z z = S a (quadraticRead (g x) (fun i => D i z) a) := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simp only [row, quadraticRead, Fin.cases_zero, _root_.zero_apply, map_zero]
    · simp only [row, quadraticRead, Fin.cases_succ]
      change (K r.succ (firstPairs r) + ∑ p : Fin 6, H x r p • K r.succ p) z z =
        S r.succ (pairs z (firstPairs r) + ∑ p : Fin 6, H x r p • pairs z p)
      simp only [_root_.add_apply, _root_.sum_apply,
        _root_.smul_apply, hK, map_add, map_sum, map_smul]
  let T : E4 → C →L[ℝ] C →L[ℝ] C := fun x => ∑ a : Fin 4, -row x a
  refine ⟨T, ?_, ?_⟩
  · unfold T
    apply ContDiffOn.sum
    intro a _
    exact (hsmooth a).neg
  · intro x z
    simp only [T, _root_.sum_apply, _root_.neg_apply,
      heval, map_neg]

theorem the_actual_signed_forcing_splits_as_the_projected_row_plus_smooth_linear_and_quadratic_terms :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V)
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ),
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let ext := fun R : PairValues => enc (fun a =>
      (if a = 0 then (-1 : ℝ) else 1) • forcingRead R a)
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G N →
    ∃ (A : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ A Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∀ x ∈ Ball, ∀ (v : Fin 4 → V) (R : PairValues),
        enc (fun a => (if a = 0 then (-1 : ℝ) else 1) •
          (forcingRead R a + (∑ i : Fin 4, lowerCorrection ρ G x a i • v i) -
            quadraticRead (g x) v a)) =
          ext R + A x (enc v) + T x (enc v) (enc v) := by
  intro b g G ρ N enc ext hg hp h
  obtain ⟨D, hD⟩ := recover_columns b
  obtain ⟨S, hS⟩ := signed_insertions b
  obtain ⟨A, hA, A_apply⟩ := lower_field g G ρ N h D S
  obtain ⟨T, hT, T_apply⟩ := bracket_field g hg hp D S
  refine ⟨A, T, hA, hT, ?_⟩
  intro x _ v R
  have decode (i : Fin 4) : D i (enc v) = v i := hD v i
  have encode_signed (F : Fin 4 → V) :
      enc (fun a => (if a = 0 then (-1 : ℝ) else 1) • F a) =
        ∑ a : Fin 4, S a (F a) := (hS F).symm
  let L : Fin 4 → V := fun a => ∑ i : Fin 4, lowerCorrection ρ G x a i • v i
  let Q : Fin 4 → V := quadraticRead (g x) v
  have linear : A x (enc v) = ∑ a : Fin 4, S a (L a) := by
    rw [A_apply]
    simp only [decode, L]
  have quad : T x (enc v) (enc v) = ∑ a : Fin 4, S a (-Q a) := by
    rw [T_apply]
    simp only [decode, Q]
  have proj : ext R = ∑ a : Fin 4, S a (forcingRead R a) :=
    encode_signed (forcingRead R)
  rw [encode_signed (fun a => forcingRead R a + L a - Q a), proj, linear, quad]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [sub_eq_add_neg, map_add, map_add]

end KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors
