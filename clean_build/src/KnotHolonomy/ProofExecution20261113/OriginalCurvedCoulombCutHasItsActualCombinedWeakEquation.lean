import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 210000
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram PairValues nativePairRead positiveProjectedPair curvedPrincipal principalError
   lowerCorrection flatPrincipal forcingRead quadraticRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead fieldColor derivativeColor)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 firstWeakJet weakFirstOrder)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)

namespace KnotHolonomy.ProofExecution20261113.OriginalCurvedCoulombCutHasItsActualCombinedWeakEquation

open private physical_volume_has_same_ae from
  KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing
open private hodge_coefficients_continuousOn inverse_matrix_continuousOn on_ball_aeMeasurable from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients
open private cutoff_packed from
  KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
open private adjoint_apply_smooth adjoint_apply_compact apply_coefficient_Lp from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

private abbrev Coord := Fin 2 × Fin 2
private abbrev Op := C4 →L[ℂ] C4

private theorem conjugateLp (U : E4 → SU2) (hU : Measurable U) (f : E4 → V)
    (hf : MemLp f 2 μ) : MemLp (fun x => actualAd (U x) (f x)) 2 μ := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  have hp : AEMeasurable (fun x => (U x,f x)) μ :=
    hU.aemeasurable.prodMk hf.aestronglyMeasurable.aemeasurable
  have h := OriginalGaugeCarriesItsActualSelfDualForcing.the_actual_gauge_adjoint_action_is_jointly_continuous
  refine hf.of_le_mul (c := 1) (h.measurable.comp_aemeasurable hp).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [(actualAd (U x)).norm_map,one_mul]

private theorem hodgeLp (g : MetricField)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) (p q : Fin 6) :
    MemLp (fun x => physicalHodgeCoefficient (g x) p q) ⊤ μ := by
  have hG : Continuous g := continuous_pi fun i => continuous_pi fun j => (hg i j).continuous
  have hInvMatrix := inverse_matrix_continuousOn g hG hPos
  have hInv (i j : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ i j) ClosedBall :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInvMatrix
  have hH := hodge_coefficients_continuousOn g hG hInv p q
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E4) 1).bddAbove_image hH.norm
  apply memLp_top_of_bound (on_ball_aeMeasurable _ hH).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet] with x hx
  exact hC ⟨x,Metric.ball_subset_closedBall hx,rfl⟩

private theorem finiteSumLp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w : Fin 6 → E4 → ℝ) (b : Fin 6 → E4 → W)
    (hw : ∀ q, MemLp (w q) ⊤ μ) (hb : ∀ q, MemLp (b q) 2 μ) :
    MemLp (fun x => ∑ q : Fin 6, w q x • b q x) 2 μ := by
  have h (q : Fin 6) : MemLp (fun x => w q x • b q x) 2 μ := (hw q).smul (hb q)
  exact memLp_finsetSum' Finset.univ fun q _ => h q

private theorem zeroOutsideCut {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E4 → W} {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hB : tsupport χ ⊆ Ball) (hf : MemLp f 2 μ) :
    MemLp (fun x => χ x • f x) 2 volume := by
  have hProd : MemLp (fun x => χ x • f x) 2 μ :=
    (hχ.continuous.memLp_top_of_hasCompactSupport hc μ).smul hf
  have hInd := (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2 hProd
  have hEq : Ball.indicator (fun x => χ x • f x) = fun x => χ x • f x := by
    funext x
    by_cases hx : x ∈ Ball
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hB h)),zero_smul]
  rwa [hEq] at hInd

private theorem cutPhysical (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hB : tsupport χ ⊆ Ball) (f : E4 → V) (hf : MemLp f 2 μ) :
    MemLp (fun x => χ x • f x) 2 volume :=
  zeroOutsideCut (W := V) (f := f) (χ := χ) hχ hc hB hf

private theorem physicalHodgeLp (g : MetricField)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef)
    (F : Fin 4 → Fin 4 → Lp V 2 μ) (p : Fin 6) :
    MemLp (fun x => positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p) 2 μ := by
  let b := fun (q : Fin 6) (x : E4) => nativePairRead (fun i j => F i j x) q
  have hb (q : Fin 6) : MemLp (b q) 2 μ :=
    Lp.memLp (F (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst q)
      (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond q))
  let w := fun (q : Fin 6) (x : E4) => physicalHodgeCoefficient (g x) p q
  have hsum := finiteSumLp (W := V) w b (hodgeLp g hg hPos p) hb
  exact ((hb p).add hsum).const_smul (1/2 : ℝ)

private theorem regroup {W : Type} [AddCommGroup W] (T R C L B : W)
    (h : T = R + (T - C) + L - B) : C + -L = R - B := by
  calc
    C + -L = (C + -L) + ((R + (T - C) + L - B) - T) := by rw [← h,sub_self,add_zero]
    _ = R - B := by abel

def ExpectedActualCombinedGaugeRowsB3014 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → Lp V 2 μ) (U : E4 → SU2)
    (ZK ZU Ω : E4 → PairValues) (X : Submodule ℝ (Jet 2))
    (tr : BoundaryTrace 2 X) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (χ : E4 → ℝ),
    let ζ := fun x => ZK x + ZU x + Ω x
    let ξ := fun x => -ζ x
    let ξU := fun x => conjugateForcing (U x) (ξ x)
    let A := fun i x => (a i).val.1 x
    let J := fun j i x => (a i).val.2 j x
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G n → Measurable U →
    actualTraceGraph X tr →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] A i) →
    metricDelta ρ G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun i => A i x) (fun j i => J j i x) i j =
      actualAd (U x) (F i j x)) →
    (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p + ζ x p = 0) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ball →
    (∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => A i x) (fun j i => J j i x))) p = ξU x p) ∧
    (∀ p, MemLp (fun x => ξU x p) 2 μ ∧
      MemLp (fun x => χ x • ξU x p) 2 volume) ∧
    ∀ᵐ x ∂μ, ∀ k : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) k j i • J j i x) +
        (∑ i : Fin 4, (-lowerCorrection ρ G x k i) • A i x) =
      forcingRead (ξU x) k - quadraticRead (g x) (fun i => A i x) k

theorem the_same_combined_gauge_has_its_curved_physical_rows :
    ExpectedActualCombinedGaugeRowsB3014 := by
  intro g G ρ n F U ZK ZU Ω X tr a a₄ χ ζ ξ ξU A J
    hg hPos hRows hU _ _ hDelta hCurv hZero hχ hc hB
  have hProj : ∀ᵐ x ∂μ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p := by
    filter_upwards [(physical_volume_has_same_ae g G ρ n hRows).2.ae_le hZero] with x hx
    exact fun p => eq_neg_of_add_eq_zero_left (hx p)
  have hUProj : ∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => A i x) (fun j i => J j i x))) p = ξU x p := by
    filter_upwards [hCurv,hProj] with x hax hpx
    have he : nativePairRead (curvatureRow (fun i => A i x) (fun j i => J j i x)) =
        conjugateForcing (U x) (nativePairRead (fun i j => F i j x)) :=
      funext fun _ => hax _ _
    rw [he,← OriginalGaugeCarriesItsActualSelfDualForcing.the_same_actual_gauge_commutes_with_its_physical_selfdual_projection.1]
    exact fun p => congrArg (actualAd (U x)) (hpx p)
  refine ⟨hUProj,?_,?_⟩
  · intro p
    have hξ : MemLp (fun x => ξ x p) 2 μ :=
      (physicalHodgeLp g hg hPos F p).ae_eq (hProj.mono fun x hx => hx p)
    have hconj : MemLp (fun x => ξU x p) 2 μ := conjugateLp U hU (fun x => ξ x p) hξ
    exact ⟨hconj,cutPhysical χ hχ hc hB (fun x => ξU x p) hconj⟩
  · have h := OriginalCoulombGaugeHasItsActualFourCoordinateRows.the_same_coulomb_gauge_has_its_actual_weak_four_coordinate_rows
      g G ρ n (fun i => (a i).val) ξU hRows hDelta hUProj
    filter_upwards [h] with x hx
    intro k
    have he : (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal k j i • J j i x) =
        forcingRead (ξU x) k +
        (∑ j : Fin 4, ∑ i : Fin 4, principalError (g x) k j i • J j i x) +
        (∑ i : Fin 4, lowerCorrection ρ G x k i • A i x) -
        quadraticRead (g x) (fun i => A i x) k := hx k
    simp only [principalError,sub_smul,Finset.sum_sub_distrib] at he
    simp only [neg_smul,Finset.sum_neg_distrib]
    let R := forcingRead (ξU x) k
    let C := ∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) k j i • J j i x
    let L := ∑ i : Fin 4, lowerCorrection ρ G x k i • A i x
    let T := ∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal k j i • J j i x
    let B := quadraticRead (g x) (fun i => A i x) k
    change C + -L = R - B
    change T = R + (T - C) + L - B at he
    exact regroup T R C L B he

private theorem packRows
    (e : Coord ≃ Fin 4) (P : Fin 4 → Op) (Q : Op)
    (M : Fin 4 → Fin 4 → Fin 4 → ℝ) (N : Fin 4 → Fin 4 → ℝ)
    (hP : ∀ j (v : C4) s, (P j v) s = ∑ i : Coord, (M (e s) j (e i) : ℂ) * v i)
    (hQ : ∀ (v : C4) s, (Q v) s = ∑ i : Coord, (N (e s) (e i) : ℂ) * v i)
    (J : Fin 4 → Fin 4 → ℝ) (A R : Fin 4 → ℝ)
    (h : ∀ k, (∑ j : Fin 4, ∑ i : Fin 4, M k j i * J j i) +
      (∑ i : Fin 4, N k i * A i) = R k) :
    (∑ j : Fin 4, P j (WithLp.toLp 2 (fun s : Coord => (J j (e s) : ℂ)))) +
      Q (WithLp.toLp 2 (fun s : Coord => (A (e s) : ℂ))) =
      (WithLp.toLp 2 (fun s : Coord => (R (e s) : ℂ)) : C4) := by
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply]
  change (∑ j : Fin 4, P j (WithLp.toLp 2 (fun t : Coord => (J j (e t) : ℂ)))) s +
    (Q (WithLp.toLp 2 (fun t : Coord => (A (e t) : ℂ)))) s = (R (e s) : ℂ)
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ j : Fin 4, (P j (WithLp.toLp 2 (fun t : Coord => (J j (e t) : ℂ)))) s) +
    (Q (WithLp.toLp 2 (fun t : Coord => (A (e t) : ℂ)))) s = (R (e s) : ℂ)
  simp only [hP,hQ]
  have hM (j : Fin 4) :
      (∑ i : Coord, (M (e s) j (e i) : ℂ) * (J j (e i) : ℂ)) =
        ∑ i : Fin 4, (M (e s) j i : ℂ) * (J j i : ℂ) :=
    e.sum_comp (fun i : Fin 4 => (M (e s) j i : ℂ) * (J j i : ℂ))
  have hN :
      (∑ i : Coord, (N (e s) (e i) : ℂ) * (A (e i) : ℂ)) =
        ∑ i : Fin 4, (N (e s) i : ℂ) * (A i : ℂ) :=
    e.sum_comp (fun i : Fin 4 => (N (e s) i : ℂ) * (A i : ℂ))
  simp_rw [hM,hN]
  exact_mod_cast h (e s)

private theorem innerL2 {f g : E4 → C4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem curvedByParts
    (P : Fin 4 → E4 → Op) (Q : E4 → Op)
    (hP : ∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j))
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (v f : E4 → C4) (J : Fin 4 → E4 → C4)
    (hv : MemLp v 2 volume)
    (hj : ∀ j, MemLp (J j) 2 volume ∧ firstWeakJet v (J j) j)
    (he : (fun x => (∑ j : Fin 4, P j x (J j x)) + Q x (v x)) =ᵐ[volume] f) :
    MemLp f 2 volume ∧ weakFirstOrder P Q v f := by
  have hpj (j) : MemLp (fun x => P j x (J j x)) 2 volume :=
    apply_coefficient_Lp (hP j).1 (hP j).2 (hj j).1
  have hps : MemLp (fun x => ∑ j : Fin 4, P j x (J j x)) 2 volume :=
    memLp_finsetSum' Finset.univ (fun j _ => hpj j)
  have hqv : MemLp (fun x => Q x (v x)) 2 volume :=
    apply_coefficient_Lp hQ hQc hv
  have hf : MemLp f 2 volume := (hps.add hqv).ae_eq he
  refine ⟨hf,?_⟩
  intro φ hφ hc
  let t := fun j x => (P j x).adjoint (φ x)
  let b := fun x => (Q x).adjoint (φ x)
  have ht (j) : ContDiff ℝ ∞ (t j) := adjoint_apply_smooth (hP j).1 hφ
  have htc (j) : HasCompactSupport (t j) := adjoint_apply_compact (P j) hc
  have hd (j) : MemLp (D (t j) j) 2 volume := by
    have hdt : ContDiff ℝ ∞ (D (t j) j) :=
      (ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis j)).contDiff.comp
        ((ht j).fderiv_right (by simp))
    exact hdt.continuous.memLp_of_hasCompactSupport ((htc j).fderiv_apply ℝ (S4StereographicMetric.basis j))
  have hds : MemLp (fun x => -(∑ j, D (t j) j x)) 2 volume :=
    (memLp_finsetSum' Finset.univ (fun j _ => hd j)).neg
  have hb : MemLp b 2 volume := (adjoint_apply_smooth hQ hφ).continuous.memLp_of_hasCompactSupport
    (adjoint_apply_compact Q hc)
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  let adj := fun x => -(∑ j, D (t j) j x) + b x
  change Integrable (fun x => inner ℂ (φ x) (f x)) volume ∧
    Integrable (fun x => inner ℂ (adj x) (v x)) volume ∧
    (∫ x, inner ℂ (φ x) (f x)) = ∫ x, inner ℂ (adj x) (v x)
  refine ⟨innerL2 hφL hf,innerL2 (hds.add hb) hv,?_⟩
  have hh (j : Fin 4) :
      (∫ x, inner ℂ (φ x) (P j x (J j x))) = -(∫ x, inner ℂ (D (t j) j x) (v x)) := by
    have h := (hj j).2 (t j) (ht j) (htc j)
    simpa only [t,D,ContinuousLinearMap.adjoint_inner_left] using h
  rw [← integral_congr_ae (he.mono fun x hx => congrArg (inner ℂ (φ x)) hx)]
  change (∫ x, inner ℂ (φ x) ((∑ j : Fin 4, P j x (J j x)) + Q x (v x))) =
    ∫ x, inner ℂ (-(∑ j : Fin 4, D (t j) j x) + b x) (v x)
  simp only [inner_add_right,inner_add_left]
  rw [integral_add (innerL2 hφL hps) (innerL2 hφL hqv),
    integral_add (innerL2 hds hv) (innerL2 hb hv)]
  simp only [inner_sum,inner_neg_left,sum_inner,integral_neg,b,
    ContinuousLinearMap.adjoint_inner_left]
  rw [integral_finsetSum _ (fun j _ => innerL2 hφL (hpj j)),
    integral_finsetSum _ (fun j _ => innerL2 (hd j) hv),← Finset.sum_neg_distrib]
  simp only [hh]

def ExpectedActualCurvedCutWeakEquationB3014 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → Lp V 2 μ) (U : E4 → SU2)
    (ZK ZU Ω : E4 → PairValues) (X : Submodule ℝ (Jet 2))
    (tr : BoundaryTrace 2 X) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (χ : E4 → ℝ),
    let ζ := fun x => ZK x + ZU x + Ω x
    let ξ := fun x => -ζ x
    let ξU := fun x => conjugateForcing (U x) (ξ x)
    let A := fun i x => (a i).val.1 x
    let J := fun j i x => (a i).val.2 j x
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G n → Measurable U →
    actualTraceGraph X tr →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] A i) →
    metricDelta ρ G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun i => A i x) (fun j i => J j i x) i j =
      actualAd (U x) (F i j x)) →
    (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p + ζ x p = 0) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ball →
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m)
      (e : (Fin 2 × Fin 2) ≃ Fin 4)
      (P : Fin 4 → E4 → C4 →L[ℂ] C4) (Q : E4 → C4 →L[ℂ] C4),
      (∀ j, ContDiff ℝ ∞ (P j) ∧ HasCompactSupport (P j)) →
      ContDiff ℝ ∞ Q → HasCompactSupport Q →
      (∀ x ∈ tsupport χ, ∀ j (v : C4) s, (P j x v) s =
        ∑ i : Fin 2 × Fin 2, (curvedPrincipal (g x) (e s) j (e i) : ℂ) * v i) →
      (∀ x ∈ tsupport χ, ∀ (v : C4) s, (Q x v) s =
        ∑ i : Fin 2 × Fin 2, ((-lowerCorrection ρ G x (e s) (e i) : ℝ) : ℂ) * v i) →
      let row := fun (u : Fin 4 → V) =>
        (WithLp.toLp 2 (fun s : Fin 2 × Fin 2 => (colorRead b c (u (e s)) : ℂ)) : C4)
      let z := fun x => row (fun i => A i x)
      let v := fun x => (χ x : ℂ) • z x
      let dv := fun j x => Complex.ofReal (D χ j x) • z x + (χ x : ℂ) • row (fun i => J j i x)
      let R := fun x => row (fun k => forcingRead (ξU x) k -
        quadraticRead (g x) (fun i => A i x) k)
      let f := fun x => (χ x : ℂ) • R x + ∑ j : Fin 4, P j x (Complex.ofReal (D χ j x) • z x)
      (∀ p, MemLp (fun x => χ x • ξU x p) 2 volume) ∧
      (Function.support v ⊆ tsupport χ ∧ MemLp v 2 volume) ∧
      (Function.support f ⊆ tsupport χ ∧ MemLp f 2 volume) ∧
      (∀ j, MemLp (dv j) 2 volume ∧ firstWeakJet v (dv j) j) ∧
      ((fun x => (∑ j : Fin 4, P j x (dv j x)) + Q x (v x)) =ᵐ[volume] f) ∧
      weakFirstOrder P Q v f

theorem the_same_curved_cut_has_its_actual_combined_weak_equation :
    ExpectedActualCurvedCutWeakEquationB3014 := by
  intro g G ρ n F U ZK ZU Ω X tr a a₄ χ ζ ξ ξU A J
    hg hPos hRows hU hGraph hRead hDelta hCurv hZero hχ hc hB
    m b c e P Q hP hQ hQc hPe hQe row z v dv R f
  have ha := the_same_combined_gauge_has_its_curved_physical_rows
    g G ρ n F U ZK ZU Ω X tr a a₄ χ hg hPos hRows hU hGraph hRead hDelta hCurv hZero hχ hc hB
  have he : ∀ᵐ x ∂μ, ∀ k : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) k j i • J j i x) +
        (∑ i : Fin 4, (-lowerCorrection ρ G x k i) • A i x) =
      forcingRead (ξU x) k - quadraticRead (g x) (fun i => A i x) k := ha.2.2
  obtain ⟨hField,hJet⟩ :=
    OriginalCoulombGraphKeepsItsActualPhysicalColorJets.the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets
      m b X tr a a₄ hGraph hRead
  let aR := fun s => fieldColor b a c (e s)
  let jR := fun j s => derivativeColor b a c j (e s)
  letI : IsFiniteMeasure μ := ⟨by
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,Measure.restrict_apply_univ]
    exact (measure_mono (show Ball ⊆ ClosedBall from Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : E4) 1).measure_lt_top⟩
  have h0 (s) : MemLp (aR s) 2 μ := (hField c (e s)).1.mono_exponent (by norm_num)
  have h1 (j s) : MemLp (jR j s) 2 μ := (hJet c j (e s)).1
  have hCut : MemLp v 2 volume ∧ ∀ j, MemLp (dv j) 2 volume ∧ firstWeakJet v (dv j) j := by
    refine cutoff_packed (W := Ball) (a := aR) (ja := jR) Metric.isOpen_ball.measurableSet hχ hc hB h0 h1 ?_
    intro j s ψ hψ hψc hψB
    have h := ((hJet c j (e s)).2 ψ hψ hψc hψB).2.2
    simpa only [aR,jR,D,OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative,
      mul_comm] using h
  have hout (x : E4) (hx : x ∉ tsupport χ) :
      v x = 0 ∧ (∀ j, dv j x = 0) ∧ f x = 0 := by
    have hχ0 := image_eq_zero_of_notMem_tsupport hx
    have hd (j : Fin 4) : D χ j x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hx (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis j) h))
    simp [v,dv,f,hχ0,hd]
  have hValue : (fun x => (∑ j : Fin 4, P j x (dv j x)) + Q x (v x)) =ᵐ[volume] f := by
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp he] with x hx
    by_cases hxχ : x ∈ tsupport χ
    · have raw := hx (hB hxχ)
      have hcol (k : Fin 4) :
          (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) k j i * colorRead b c (J j i x)) +
            (∑ i : Fin 4, -lowerCorrection ρ G x k i * colorRead b c (A i x)) =
          colorRead b c (forcingRead (ξU x) k - quadraticRead (g x) (fun i => A i x) k) := by
        simpa only [map_add,map_sum,map_smul,smul_eq_mul] using congrArg (colorRead b c) (raw k)
      have hpack : (∑ j : Fin 4, P j x (row (fun i => J j i x))) + Q x (z x) = R x :=
        packRows e (fun j => P j x) (Q x) (curvedPrincipal (g x))
          (fun k i => -lowerCorrection ρ G x k i) (hPe x hxχ) (hQe x hxχ)
          (fun j i => colorRead b c (J j i x)) (fun i => colorRead b c (A i x))
          (fun k => colorRead b c (forcingRead (ξU x) k -
            quadraticRead (g x) (fun i => A i x) k)) hcol
      change (∑ j : Fin 4, P j x (Complex.ofReal (D χ j x) • z x + (χ x : ℂ) • row (fun i => J j i x))) +
        Q x ((χ x : ℂ) • z x) =
        (χ x : ℂ) • R x + ∑ j : Fin 4, P j x (Complex.ofReal (D χ j x) • z x)
      rw [← hpack]
      simp only [map_add,map_smul,Finset.sum_add_distrib,smul_add,Finset.smul_sum]
      abel
    · obtain ⟨hv,hj,hf⟩ := hout x hxχ
      simp only [hv,hj,hf,map_zero,Finset.sum_const_zero,add_zero]
  obtain ⟨hf,hWeak⟩ := curvedByParts P Q hP hQ hQc v f dv hCut.1 hCut.2 hValue
  exact ⟨fun p => (ha.2.1 p).2,⟨fun x hx => by
    by_contra hx';exact hx (hout x hx').1,hCut.1⟩,⟨fun x hx => by
    by_contra hx';exact hx (hout x hx').2.2,hf⟩,hCut.2,hValue,hWeak⟩

end KnotHolonomy.ProofExecution20261113.OriginalCurvedCoulombCutHasItsActualCombinedWeakEquation
