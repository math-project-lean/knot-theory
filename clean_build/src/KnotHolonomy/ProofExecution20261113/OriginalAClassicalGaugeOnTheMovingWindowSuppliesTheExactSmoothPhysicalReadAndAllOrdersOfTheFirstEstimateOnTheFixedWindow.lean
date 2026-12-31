import KnotHolonomy.ProofExecution20261113.OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation
import KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix actualAd)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
open private gauge_on_chart_velocity gauge_with_local_matrix_values from
  KnotHolonomy.ProofExecution20261113.OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation
private abbrev classicalTransportNormedGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] classicalTransportNormedGroup
set_option maxHeartbeats 190000000
set_option maxRecDepth 73500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalAClassicalGaugeOnTheMovingWindowSuppliesTheExactSmoothPhysicalReadAndAllOrdersOfTheFirstEstimateOnTheFixedWindow

private def readLinear : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' r v := by
    ext i j
    rfl

private theorem row_bound {U : Matrix2} (hu : U * star U = 1) : ‖U‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have hdiag := congrArg (fun C : Matrix2 => (C i i).re) hu
  change ((U * Uᴴ) i i).re = ((1 : Matrix2) i i).re at hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two, Complex.add_re,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hdiag
  have hrow : ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hdiag]
  have hs : ‖U i j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow, ← hrow]
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_sq_le_sq hs zero_le_one

private def implemented (t : V →L[ℝ] V) : Prop :=
  ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
    ∀ v : V, matrixRead (t v) = D * matrixRead v * star D

private theorem closed_implemented : IsClosed {t | implemented t} := by
  let K := Metric.closedBall (0 : Matrix2) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let d := fun p : (V →L[ℝ] V) × K => (p.2 : Matrix2)
  have hd : Continuous d := continuous_subtype_val.comp continuous_snd
  let S := {p : (V →L[ℝ] V) × K | d p * star (d p) = 1 ∧ star (d p) * d p = 1 ∧
    ∀ v : V, matrixRead (p.1 v) = d p * matrixRead v * star (d p)}
  have hs : IsClosed S := by
    have hread : IsClosed {p : (V →L[ℝ] V) × K | ∀ v : V,
        matrixRead (p.1 v) = d p * matrixRead v * star (d p)} := by
      rw [Set.ofPred_forall (fun (v : V) (p : (V →L[ℝ] V) × K) =>
        matrixRead (p.1 v) = d p * matrixRead v * star (d p))]
      apply isClosed_iInter
      intro v
      have hv : Continuous (fun p : (V →L[ℝ] V) × K => matrixRead (p.1 v)) :=
        readLinear.toContinuousLinearMap.continuous.comp
          (continuous_fst.clm_apply continuous_const)
      exact isClosed_eq hv ((hd.mul continuous_const).mul hd.star)
    exact (isClosed_eq (hd.mul hd.star) continuous_const).inter
      ((isClosed_eq (hd.star.mul hd) continuous_const).inter hread)
  have heq : {t | implemented t} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨D, hD, hD', hr⟩
      have hm : D ∈ K := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right] using row_bound hD
      exact ⟨(t, ⟨D, hm⟩), ⟨hD, hD', hr⟩, rfl⟩
    · rintro ⟨⟨s, D⟩, ⟨hD, hD', hr⟩, rfl⟩
      exact ⟨D.val, hD, hD', hr⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hs

private theorem implementation_everywhere (W : Set E4) (T : E4 → V →L[ℝ] V)
    (ho : IsOpen W) (hc : ContinuousOn T W)
    (ha : ∀ᵐ x ∂(volume : Measure E4).restrict W, implemented (T x)) :
    ∀ x ∈ W, implemented (T x) := by
  intro x hx
  by_contra h
  have hn : ∀ᶠ y in 𝓝 x, ¬ implemented (T y) :=
    (hc.continuousAt (ho.mem_nhds hx)) (closed_implemented.isOpen_compl.mem_nhds h)
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict ha)
  have hf := mem_closure_iff_frequently.mp (hd x)
  have hw : ∀ᶠ y in 𝓝 x, y ∈ W := ho.mem_nhds hx
  obtain ⟨y, hy, hyW, hyN⟩ := (hf.and_eventually (hw.and hn)).exists
  exact hyN (hy hyW)

private theorem same_action (g u : SU2) (s : V ≃ₗᵢ[ℝ] V) (D : Matrix2)
    (hl : star D * D = 1) (hg : (g : Matrix2) = D * (u : Matrix2) * star D)
    (hs : ∀ v : V, matrixRead (s v) = D * matrixRead v * star D) (v : V) :
    actualAd g (s v) = s (actualAd u v) := by
  have ha := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  rw [ha g, hs v, hs (actualAd u v), ha u]
  change (g : Matrix2) * _ * star (g : Matrix2) =
    D * ((u : Matrix2) * matrixRead v * star (u : Matrix2)) * star D
  have cancel (B : Matrix2) : star D * (D * B) = B := by rw [← mul_assoc, hl, one_mul]
  simp only [hg, star_mul, star_star, mul_assoc, cancel]

private theorem section_equation (T : E4 → V →L[ℝ] V) (x w : E4) (r a : V)
    (hd : DifferentiableAt ℝ T x) (h : fderiv ℝ T x w a = bracket (T x a) r) :
    fderiv ℝ (fun y => T y a) x w + bracket r (T x a) =
      T x (fderiv ℝ (fun _ : E4 => a) x w + bracket 0 a) := by
  have heval := hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hv : fderiv ℝ (fun y => T y a) x w = fderiv ℝ T x w a := by
    have happ := congrArg (fun H : E4 →L[ℝ] V => H w) heval.fderiv
    simpa only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] using happ
  rw [hv, h]
  simp only [fderiv_const_apply, _root_.zero_apply, map_zero, zero_add]
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  have hb := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.1
  have hz : matrixRead 0 = 0 := readLinear.map_zero
  rw [the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1, hb, hb, hz]
  abel

private theorem read_sum (p : Fin 4 → ℝ) (a : Fin 4 → V) :
    (∑ j, p j • matrixRead (a j)) = matrixRead (∑ j, p j • a j) := by
  change (∑ j, p j • readLinear (a j)) = readLinear (∑ j, p j • a j)
  rw [map_sum]
  simp only [map_smul]


theorem one_smooth_affine_pullback_transports_the_whole_classical_equation_and_the_actual_gauge_action_with_the_same_holder_orders :
  ∀ (W O : Set E4) (H : E4 → E4) (σ : E4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let T := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    let P := fun (i j : Fin 4) z => (fderiv ℝ H z (e i)).ofLp j
    let pull := fun (A : E4 → Fin 4 → V) z i =>
      σ z (∑ j, P i j z • A (H z) j) + R i z
    let control := fun (Z : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → Fin 4 → V) =>
      (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ Z, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    IsOpen W → IsOpen O → MapsTo H W O → ContDiffOn ℝ ∞ H W →
    ContDiffOn ℝ ∞ T W → (∀ i, ContDiffOn ℝ ∞ (R i) W) →
    (∀ᵐ z ∂(volume : Measure E4).restrict W, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (σ z v) = M * matrixRead v * star M) →
    (∀ᵐ z ∂(volume : Measure E4).restrict W, ∀ i v, (fderiv ℝ T z (e i)) v = bracket (σ z v) (R i z)) →
    (∀ (A : E4 → Fin 4 → V), (∀ i, ContinuousOn (fun z => A z i) O) →
      ∀ i, ContinuousOn (fun z => pull A z i) W) ∧
    (∀ (K : Set E4), IsCompact K → Convex ℝ K → K ⊆ W →
      ∀ (p : ℝ) (nextStep : Prop) (L : ℝ), 0 < p → p ≤ 1 → 0 ≤ L →
      ∃ C : ℝ, 0 < C ∧ ∀ B : E4 → Fin 4 → V,
        control (H '' K) p nextStep L B → control K p nextStep C (pull B)) ∧
    ∀ (u : E4 → SU2) (A B : E4 → Fin 4 → V),
      let U := fun z => (u z : Matrix2)
      ContDiffOn ℝ 1 U O →
      (∀ z ∈ O, ∀ i, fderiv ℝ U z (e i) =
        U z * matrixRead (A z i) - matrixRead (B z i) * U z) →
      ∃ g : E4 → SU2,
        let Q := fun z => (g z : Matrix2)
        ContDiffOn ℝ 1 Q W ∧
        (∀ z ∈ W, ∀ i, fderiv ℝ Q z (e i) =
          Q z * matrixRead (pull A z i) - matrixRead (pull B z i) * Q z) ∧
        (∀ z ∈ W, ∀ v, actualAd (g z) (σ z v) = σ z (actualAd (u (H z)) v)) := by
  intro W O H σ R e T P pull control hW hO hmap hH hT hR hu hd
  let F := fun p : E4 × (Fin 4 → V) => fun i : Fin 4 =>
    T p.1 (∑ j, P i j p.1 • p.2 j) + R i p.1
  let S := W ×ˢ (Set.univ : Set (Fin 4 → V))
  have hfirst : ContDiffOn ℝ ∞ Prod.fst S := contDiff_fst.contDiffOn
  have hm : MapsTo Prod.fst S W := fun _ hp => hp.1
  have hF : ContDiffOn ℝ ∞ F S := by
    apply contDiffOn_pi.mpr
    intro i
    have hP (j : Fin 4) : ContDiffOn ℝ ∞ (P i j) W := by
      have hvel : ContDiffOn ℝ ∞ (fun z => fderiv ℝ H z (e i)) W :=
        (hH.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hvel
    have hsum : ContDiffOn ℝ ∞ (fun p : E4 × (Fin 4 → V) =>
        ∑ j, P i j p.1 • p.2 j) S := by
      refine ContDiffOn.sum fun j _ => ?_
      exact ((hP j).comp hfirst hm).smul ((contDiff_apply ℝ V j).comp contDiff_snd).contDiffOn
    exact ((hT.comp hfirst hm).clm_apply hsum).add ((hR i).comp hfirst hm)
  refine ⟨?_, ?_, ?_⟩
  · intro A hA i
    have hc : ContinuousOn A O := continuousOn_pi.mpr hA
    have hpair : ContinuousOn (fun z => (z, A (H z))) W :=
      continuousOn_id.prodMk (hc.comp hH.continuousOn hmap)
    have hh : ContinuousOn (fun z => F (z, A (H z))) W :=
      hF.continuousOn.comp hpair (fun _ hz => ⟨hz, trivial⟩)
    exact continuousOn_pi.mp hh i
  · intro K hk hc hs p step L hp hp1 hl
    obtain ⟨C, hC, hread⟩ :=
      the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates
        W K hW hk hc hs H F hH hF p L hp hp1 hl
    refine ⟨C, hC, ?_⟩
    intro B hb
    obtain ⟨hval, hdiff, hnext⟩ := hread B hb.1 hb.2.1
    refine ⟨hval, hdiff, ?_⟩
    intro hstep
    obtain ⟨hder, hinc⟩ := hnext (hb.2.2 hstep).1 (hb.2.2 hstep).2
    exact ⟨fun x hx => ⟨(hder x hx).1, (hder x hx).2.2⟩, hinc⟩
  have hp : ∀ z ∈ W, implemented (T z) := by
    apply implementation_everywhere W T hW hT.continuousOn
    filter_upwards [hu] with z hz
    obtain ⟨D, hl, hr, he⟩ := hz
    exact ⟨D, hr, hl, he⟩
  have hdiff (i : Fin 4) (v : V) (z : E4) (hz : z ∈ W) :
      fderiv ℝ T z (e i) v = bracket (T z v) (R i z) := by
    have hleft : ContinuousOn (fun y => fderiv ℝ T y (e i) v) W :=
      ((hT.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply
        continuousOn_const).clm_apply continuousOn_const
    have hfix : ContinuousOn (fun y => T y v) W :=
      hT.continuousOn.clm_apply continuousOn_const
    have hright : ContinuousOn (fun y => bracket (T y v) (R i y)) W :=
      (bracket.continuous.comp_continuousOn hfix).clm_apply (hR i).continuousOn
    exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4))
      (hd.mono fun y hy => hy i v) hW hleft hright hz
  obtain ⟨M, C, hM, _, hval, hat⟩ :=
    the_same_adjoint_observation_transports_all_the_classical_gauge_equations_with_one_smooth_shift
      W σ hW hT hp
  intro u A B U hU heq
  obtain ⟨g, hg⟩ := gauge_with_local_matrix_values W M H u hW
    (fun z hz => (hat z hz).2.1)
  let G := fun y => M y (U (H y))
  have hG : ContDiffOn ℝ 1 G W :=
    (hM.of_le (by simp)).clm_apply (hU.comp (hH.of_le (by simp)) hmap)
  refine ⟨g, ?_⟩
  intro Q
  have hlocal (z : E4) (hz : z ∈ W) : Q =ᶠ[𝓝 z] G := hg z hz
  refine ⟨hG.congr (fun z hz => (hlocal z hz).eq_of_nhds), ?_, ?_⟩
  · intro z hz i
    have dH := (hH.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have dT := (hT.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    obtain ⟨du, hvel⟩ := gauge_on_chart_velocity O H U (fun j y => A y j)
      (fun j y => B y j) hO hU heq z (hmap hz) dH
    have hsections : ∀ a : V, ∃ X Y : E4 → V, X z = a ∧
        DifferentiableAt ℝ X z ∧ DifferentiableAt ℝ Y z ∧
        (∀ᶠ y in 𝓝 z, Y y = σ y (X y)) ∧
        fderiv ℝ Y z (e i) + bracket (R i z) (Y z) =
          σ z (fderiv ℝ X z (e i) + bracket 0 (X z)) := by
      intro a
      exact ⟨fun _ => a, fun y => T y a, rfl, differentiableAt_const _,
        dT.clm_apply (differentiableAt_const _), Eventually.of_forall fun _ => rfl,
        section_equation T z (e i) (R i z) a dT (hdiff i a z hz)⟩
    obtain ⟨hc, he⟩ := (hat z hz).2.2 (e i) 0 (R i z) hsections
    have hc' : C z (e i) = matrixRead (R i z) := by simpa only [map_zero, sub_zero] using hc
    let m := fun a : E4 → Fin 4 → V => ∑ j, P i j z • matrixRead (a (H z) j)
    have hmread (a : E4 → Fin 4 → V) :
        M z (m a) + C z (e i) = matrixRead (pull a z i) := by
      unfold m pull
      rw [read_sum (fun j => P i j z) (a (H z)), hval, hc',
        the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1]
    have hv : fderiv ℝ G z (e i) =
        G z * (M z (m A) + C z (e i)) - (M z (m B) + C z (e i)) * G z :=
      (he (U ∘ H) (m A) (m B) du (hvel (e i))).2
    rw [(hlocal z hz).fderiv_eq, (hlocal z hz).eq_of_nhds, ← hmread A, ← hmread B]
    exact hv
  · intro z hz v
    obtain ⟨D, hr, hl, hrds⟩ := hp z hz
    have hgz : Q z = D * U (H z) * star D :=
      (hlocal z hz).eq_of_nhds.trans ((hat z hz).1 D hr hrds (U (H z)))
    exact same_action (g z) (u (H z)) (σ z) D hl hgz hrds v

end KnotHolonomy.ProofExecution20261113.OriginalAClassicalGaugeOnTheMovingWindowSuppliesTheExactSmoothPhysicalReadAndAllOrdersOfTheFirstEstimateOnTheFixedWindow
