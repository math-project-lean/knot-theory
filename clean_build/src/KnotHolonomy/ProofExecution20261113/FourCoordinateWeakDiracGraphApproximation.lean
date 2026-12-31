import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsPointwiseIdentity
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracGraphApproximation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped InnerProductSpace
open scoped BoundedContinuousFunction
open scoped NNReal
open scoped Pointwise

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Matrix := Fiber →L[ℂ] Fiber
private abbrev Coefficient := BoundedContinuousFunction E4 Matrix
private abbrev volume4 : Measure E4 := volume
local notation "L2Coeffs" => Lp Fiber 2 volume4

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B342:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem compact_norm_envelope {V : Type} [NormedAddCommGroup V]
    {f : E4 → V} (hCont : Continuous f) (hCompact : HasCompactSupport f) :
    ∃ M : ℝ≥0, ∀ x : E4, ‖f x‖ ≤ (M : ℝ) := by
  obtain ⟨M, hM⟩ := hCompact.bddAbove_image hCont.norm.continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, fun x => ?_⟩
  change ‖f x‖ ≤ max M 0
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private def packCoefficient {f : E4 → Matrix} (hCont : Continuous f)
    (hCompact : HasCompactSupport f) : Coefficient :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hCont
    ((compact_norm_envelope hCont hCompact).choose : ℝ)
    (compact_norm_envelope hCont hCompact).choose_spec

private theorem smooth_compact_lipschitz {f : E4 → Matrix}
    (hSmooth : ContDiff ℝ ∞ f) (hCompact : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨L, hL⟩ := compact_norm_envelope (hSmooth.continuous_fderiv (by simp))
    (HasCompactSupport.fderiv ℝ hCompact)
  exact ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hSmooth.differentiable (by simp)) hL⟩

run_cmd recordBoundary "ACTUAL_COMPACT_COEFFICIENT_PACKAGING_AND_LIPSCHITZ_END"

private theorem smooth_dirac_apply (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (hA : ∀ i : Fin 4, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    {m : E4 → Fiber} (hm : ContDiff ℝ ∞ m) :
    let F := fun x : E4 =>
      (∑ i : Fin 4, A i x (fderiv ℝ m x (basis i))) + B x (m x)
    ContDiff ℝ ∞ F ∧ tsupport F ⊆ tsupport m := by
  intro F
  have hD (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => fderiv ℝ m x (basis i)) :=
    (ContinuousLinearMap.apply ℝ Fiber (basis i)).contDiff.comp (hm.fderiv_right (by simp))
  let restrict : Matrix →L[ℝ] (Fiber →L[ℝ] Fiber) :=
    ContinuousLinearMap.restrictScalarsL ℂ Fiber Fiber ℝ ℝ
  have hRealA (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => restrict (A i x)) :=
    restrict.contDiff.comp (hA i)
  have hRealB : ContDiff ℝ ∞ (fun x : E4 => restrict (B x)) :=
    restrict.contDiff.comp hB
  have hTerms (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => A i x (fderiv ℝ m x (basis i))) :=
    (hRealA i).clm_apply (hD i)
  have hSmoothSum : ContDiff ℝ ∞ (fun x : E4 => ∑ i : Fin 4, A i x (fderiv ℝ m x (basis i))) :=
    ContDiff.sum (fun i _ => hTerms i)
  have hLower : ContDiff ℝ ∞ (fun x : E4 => B x (m x)) := hRealB.clm_apply hm
  refine ⟨hSmoothSum.add hLower, closure_minimal ?_ (isClosed_tsupport m)⟩
  intro x hx
  by_contra hxOutside
  have hmZero : m x = 0 := image_eq_zero_of_notMem_tsupport hxOutside
  have hDZero (i : Fin 4) : fderiv ℝ m x (basis i) = 0 := by
    have hSubset : tsupport (fun y : E4 => fderiv ℝ m y (basis i)) ⊆ tsupport m :=
      tsupport_fderiv_apply_subset ℝ (basis i)
    have hNot : x ∉ tsupport (fun y : E4 => fderiv ℝ m y (basis i)) :=
      fun hy => hxOutside (hSubset hy)
    exact image_eq_zero_of_notMem_tsupport (f := fun y : E4 => fderiv ℝ m y (basis i)) hNot
  apply hx
  simp only [F, hmZero, hDZero, map_zero, Finset.sum_const_zero, add_zero]

private theorem translated_ae_for_integrals {u v : E4 → Fiber}
    (huv : u =ᵐ[volume4] v) (ε : ℝ) :
    ∀ᵐ x ∂volume4, ∀ᵐ z ∂volume4, u (x - ε • z) = v (x - ε • z) := by
  let shift := fun p : E4 × E4 => p.1 - ε • p.2
  have hShift : Continuous shift :=
    continuous_fst.sub ((continuous_const : Continuous (fun _ : E4 × E4 => ε)).smul continuous_snd)
  have hPreserve : Measure.QuasiMeasurePreserving shift (volume4.prod volume4) volume4 :=
    QuasiMeasurePreserving.prod_of_left hShift.measurable
      (ae_of_all volume4 fun z => (measurePreserving_sub_right volume4 (ε • z)).quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hPreserve.ae_eq_comp huv)

private def principal (A : Fin 4 → E4 → Matrix) (k : E4 → ℝ)
    (ε : ℝ) (f : E4 → Fiber) (i : Fin 4) (x z : E4) : Fiber :=
  (fderiv ℝ k z (basis i) / ε) • (A i x - A i (x - ε • z)) (f (x - ε • z)) +
    k z • (fderiv ℝ (A i) (x - ε • z) (basis i)) (f (x - ε • z))

private def lower (B : E4 → Matrix) (k : E4 → ℝ)
    (ε : ℝ) (f : E4 → Fiber) (x z : E4) : Fiber :=
  k z • (B x - B (x - ε • z)) (f (x - ε • z))

private def remainderValue (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (k : E4 → ℝ) (ε : ℝ) (f : E4 → Fiber) (x : E4) : Fiber :=
  (∑ i : Fin 4, ∫ z : E4, principal A k ε f i x z ∂volume4) +
    ∫ z : E4, lower B k ε f x z ∂volume4

private theorem remainder_value_congr (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (k : E4 → ℝ) (ε : ℝ) {u v : E4 → Fiber} (huv : u =ᵐ[volume4] v) :
    remainderValue A B k ε u =ᵐ[volume4] remainderValue A B k ε v := by
  filter_upwards [translated_ae_for_integrals huv ε] with x hx
  unfold remainderValue
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    simp only [principal, hz]
  · apply integral_congr_ae
    filter_upwards [hx] with z hz
    simp only [lower, hz]

run_cmd recordBoundary "ACTUAL_SMOOTH_DIRAC_SUPPORT_AND_HAAR_REPRESENTATIVES_END"

theorem original_weak_dirac_compact_graph_approximation :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let H := Lp C 2 μ;
      ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C),
        (∀ i : Fin 4, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
        ContDiff ℝ ∞ B → HasCompactSupport B →
      ∀ (K : Set E4) (v g : E4 → C), IsCompact K →
        Function.support v ⊆ K → Function.support g ⊆ K →
      ∀ (hv : MemLp v 2 μ) (hg : MemLp g 2 μ),
        let testAdj := fun (φ : E4 → C) (x : E4) =>
          -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
            (B x).adjoint (φ x);
        let P := fun (ψ : E4 → C) (x : E4) =>
          (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
        (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (testAdj φ x) (v x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = ∫ x : E4, inner ℂ (testAdj φ x) (v x) ∂μ) →
        ∃ (k : E4 → ℝ) (V G : ℝ → H),
          ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ tsupport k = Metric.closedBall (0 : E4) 1 ∧
          (∀ z : E4, 0 ≤ k z ∧ k (-z) = k z) ∧ (∫ z : E4, k z ∂μ) = 1 ∧
          (∀ ε : ℝ, 0 < ε →
            let m := fun x : E4 => ∫ z : E4, k z • v (x - ε • z) ∂μ;
            ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ tsupport m ⊆ K + Metric.closedBall (0 : E4) ε ∧
            ContDiff ℝ ∞ (P m) ∧ tsupport (P m) ⊆ K + Metric.closedBall (0 : E4) ε ∧
            (fun x : E4 => V ε x) =ᵐ[μ] m ∧ (fun x : E4 => G ε x) =ᵐ[μ] P m) ∧
          Tendsto V (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (hv.toLp v)) ∧
          Tendsto G (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (hg.toLp g)) := by
  intro C μ H A B hA hBS hBC K v g hK hvK hgK hv hg testAdj P hWeak
  let a (i : Fin 4) : Coefficient := packCoefficient (hA i).1.continuous (hA i).2
  let c : Coefficient := packCoefficient hBS.continuous hBC
  let D (i : Fin 4) (x : E4) : Matrix := fderiv ℝ (A i) x (basis i)
  have hDContinuous (i : Fin 4) : Continuous (D i) :=
    (ContinuousLinearMap.apply ℝ Matrix (basis i)).continuous.comp
      ((hA i).1.continuous_fderiv (by simp))
  have hDCompact (i : Fin 4) : HasCompactSupport (D i) :=
    HasCompactSupport.fderiv_apply ℝ (hA i).2 (basis i)
  let b (i : Fin 4) : Coefficient := packCoefficient (hDContinuous i) (hDCompact i)
  have hLips (i : Fin 4) : ∃ L : ℝ≥0, LipschitzWith L (A i) :=
    smooth_compact_lipschitz (hA i).1 (hA i).2
  let L (i : Fin 4) : ℝ≥0 := Classical.choose (hLips i)
  have hALip (i : Fin 4) : LipschitzWith (L i) (a i) := Classical.choose_spec (hLips i)
  have hAS (i : Fin 4) : ContDiff ℝ ∞ (a i) := (hA i).1
  have hCS : ContDiff ℝ ∞ c := hBS
  have hDA (i : Fin 4) (x : E4) : b i x = fderiv ℝ (a i) x (basis i) := rfl
  obtain ⟨k, T, hkS, hkSupp, hkC, hkEven, hkIntegral, hTAE, hTC, _, _, hApprox⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  have hkUnit : tsupport k ⊆ Metric.closedBall (0 : E4) 1 := hkSupp.le
  obtain ⟨R, hR, hRlimit⟩ :=
    FourCoordinateFriedrichsRemainderConvergence.original_friedrichs_remainder_strong_l2_limit
      T hTAE hTC k hkS hkC hkUnit hApprox a b c L hALip hAS hCS hDA
  let average (u : L2Coeffs) (ε : ℝ) : L2Coeffs :=
    ∫ z : E4, k z • T (ε • z) u ∂volume4
  let V := average (hv.toLp v)
  let G (ε : ℝ) : L2Coeffs := average (hg.toLp g) ε + R ε (hv.toLp v)
  refine ⟨k, V, G, hkS, hkC, hkSupp, hkEven, hkIntegral, ?_, ?_, ?_⟩
  · intro ε hε m
    let mg (x : E4) := ∫ z : E4, k z • g (x - ε • z) ∂volume4
    obtain ⟨hmSmooth, hmCompact, hmSupp, hm, hmLp⟩ :=
      S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
        k T hkS hkUnit hTAE hTC K v hv ε hK hvK hε
    obtain ⟨_, _, _, hmG, hmGLp⟩ :=
      S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
        k T hkS hkUnit hTAE hTC K g hg ε hK hgK hε
    have hVRep : (fun x : E4 => V ε x) =ᵐ[volume4] m := by
      have hEq : hm.toLp m = V ε := hmLp
      rw [← hEq]
      exact hm.coeFn_toLp
    have hAvgGRep : (fun x : E4 => average (hg.toLp g) ε x) =ᵐ[volume4] mg := by
      have hEq : hmG.toLp mg = average (hg.toLp g) ε := hmGLp
      rw [← hEq]
      exact hmG.coeFn_toLp
    have hRRep : (fun x : E4 => R ε (hv.toLp v) x) =ᵐ[volume4]
        remainderValue A B k ε (fun x => hv.toLp v x) :=
      ((hR ε hε).2 (hv.toLp v)).mono (fun _ hx => hx.2.2)
    have hRRaw : (fun x : E4 => R ε (hv.toLp v) x) =ᵐ[volume4] remainderValue A B k ε v :=
      hRRep.trans (remainder_value_congr A B k ε hv.coeFn_toLp)
    have hActual (x : E4) : P m x = mg x + remainderValue A B k ε v x := by
      have hIdentity :=
        (FourCoordinateFriedrichsPointwiseIdentity.original_weak_dirac_mollifier_commutator_identity
          A B (fun i => (hA i).1) hBS v g hv hg hWeak k hkS hkC ε hε x).2.2
      simpa only [P, m, mg, remainderValue, principal, lower, add_assoc] using hIdentity
    have hGRep : (fun x : E4 => G ε x) =ᵐ[volume4] P m := by
      filter_upwards [Lp.coeFn_add (average (hg.toLp g) ε) (R ε (hv.toLp v)), hAvgGRep, hRRaw]
        with x hx hxg hxr
      calc
        _ = average (hg.toLp g) ε x + R ε (hv.toLp v) x := hx
        _ = mg x + remainderValue A B k ε v x := congrArg₂ (· + ·) hxg hxr
        _ = P m x := (hActual x).symm
    obtain ⟨hPS, hPSub⟩ := smooth_dirac_apply A B (fun i => (hA i).1) hBS hmSmooth
    exact ⟨hmSmooth, hmCompact, hmSupp, hPS, hPSub.trans hmSupp, hVRep, hGRep⟩
  · exact (hApprox (hv.toLp v)).mono_left nhdsWithin_le_nhds
  · have hLim : Tendsto (average (hg.toLp g)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (hg.toLp g)) :=
      (hApprox (hg.toLp g)).mono_left nhdsWithin_le_nhds
    simpa only [G, add_zero] using hLim.add (hRlimit (hv.toLp v))

run_cmd recordBoundary "ACTUAL_COMPACT_WEAK_GRAPH_STRONG_APPROXIMATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracGraphApproximation
