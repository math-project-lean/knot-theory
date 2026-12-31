import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
import KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation

/-! Physical first-jet reconstruction on each selected original regular end chart. -/

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularNormalizedChartsControlTheirActualPhysicalJets

open CovariantSobolev
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData regularDomain)
open OriginalEndScalarOneFormCurlIsItsActualChartDerivative
  (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative)
open ChartLeviCivita (christoffel_smooth)

open private chartRead Gamma chart_vector_smooth_in_fixed_chart
  actual_jet_of_fixed_chart_directions scalar_row_eval_le bilinear_row_eval_le from
    KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
open private coordinate_frame_bound from
    KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate

open scoped Classical in
/-- The estimate on the entire selected closed ball, with its direct version for the
original chart-domain zero extension appearing in the regular first-jet estimate. -/
def ExpectedWholeB2384 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let J := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ (q : P) (F : RegularChartData K n hn q),
      let c := extChartAt (𝓡 3) q
      let z := fun w : E => c q + F.L w
      let point := fun w : E => c.symm (z w)
      let t := fun (w : E) (i : Fin 3) => mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (b i))
      let U := regularDomain q F.L F.r
      let coord := fun p : P => F.L.symm (c p - c q)
      ∃ C' : ℝ, 0 < C' ∧
        ∀ a : (p : P) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
          let T := fun p : P => ContinuousMultilinearMap.ofSubsingleton ℝ
            (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)
          SmoothTensor ℝ T →
          let A := fun (i : Fin 3) (w : E) => a (point w) (t w i)
          let Jflat := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (A ij.2) w (b ij.1)) : J)
          let readZero := fun p : P => (WithLp.toLp 2 (fun i : Fin 3 => a p (e p i)) : E)
          let readJet := fun p : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            jetAt ℝ g D T 1 p ![e p ij.1,e p ij.2]) : J)
          let coef := fun (i : Fin 3) (w : E) =>
            if w ∈ Metric.ball (0 : E) F.r then A i w else 0
          let Dflat := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (coef ij.2) w (b ij.1)) : J)
          (∀ w ∈ Metric.closedBall (0 : E) F.r,
            ‖readJet (point w)‖ ≤ C' * (‖Jflat w‖ + ‖readZero (point w)‖)) ∧
          ∀ p ∈ U, ‖readJet p‖ ≤ C' * (‖Dflat (coord p)‖ + ‖readZero p‖)

private theorem jet_norm_le_of_entries
    (J : EuclideanSpace ℝ (Fin 3 × Fin 3)) (d : ℝ) (h : ∀ ij, |J ij| ≤ d) :
    ‖J‖ ≤ 9 * d := by
  let b := EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ
  have hsum : ∑ ij : Fin 3 × Fin 3, J ij • b ij = J := by
    dsimp only [b]
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ).sum_repr J
  calc
    ‖J‖ = ‖∑ ij : Fin 3 × Fin 3, J ij • b ij‖ := congrArg norm hsum.symm
    _ ≤ ∑ ij : Fin 3 × Fin 3, ‖J ij • b ij‖ := norm_sum_le _ _
    _ ≤ ∑ _ij : Fin 3 × Fin 3, d := Finset.sum_le_sum (fun ij _ => by
      simpa only [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] using h ij)
    _ = 9 * d := by simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]

/-- Both coordinate derivatives act on the same selected chart and the same physical tensor. -/
theorem the_same_original_end_regular_normalized_charts_control_their_actual_physical_jets :
    ExpectedWholeB2384 := by
  classical
  intro K n hn P E J g e D b q F c z point t U coord
  let S : Set E := Metric.closedBall (0 : E) F.r
  let Ω : Set E := z ⁻¹' c.target
  have hr : 0 < F.r := F.estimate.1
  have hTarget (w : E) (hw : w ∈ S) : z w ∈ c.target :=
    (F.estimate.2.2.2.2.2.1 w hw).1
  have hValid : S ⊆ Ω := hTarget
  have hCompact : IsCompact S := isCompact_closedBall _ _
  have hzSmooth : ContDiff ℝ ∞ z := contDiff_const.add F.L.toContinuousLinearMap.contDiff
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target q).preimage hzSmooth.continuous

  let R (w : E) (i : Fin 3) : E := F.L.symm (chartVector q (fun p => e p i) (z w))
  let G (w : E) (i j : Fin 3) : E := F.L.symm (Gamma g q (z w) (F.L (R w i)) (F.L (R w j)))
  have hR (i : Fin 3) : ContinuousOn (fun w => R w i) Ω := by
    have h := chart_vector_smooth_in_fixed_chart q (fun p => e p i)
      (patchedConeFrame_contMDiff K hn 1 i)
    exact F.L.symm.continuous.comp_continuousOn
      (h.continuousOn.comp hzSmooth.continuous.continuousOn (fun _ hw => hw))
  have hRBack (w : E) (hw : w ∈ Ω) (i : Fin 3) :
      mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (R w i)) = e (point w) i := by
    change mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w)
      (F.L (F.L.symm (chartVector q (fun p => e p i) (z w)))) = _
    rw [F.L.apply_symm_apply]
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3)
      (x := q) (show z w ∈ c.target from hw)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact DFunLike.congr_fun h (e (point w) i)

  have hRCoord (i k : Fin 3) : ContinuousOn (fun w => F.L (R w i) k) Ω :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      (F.L.continuous.comp_continuousOn (hR i))
  have hG (i j : Fin 3) : ContinuousOn (fun w => G w i j) Ω := by
    apply F.L.symm.continuous.comp_continuousOn
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro o
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _
    have hΓ : ContinuousOn (fun w => christoffel g q (z w) o k l) Ω :=
      (christoffel_smooth g q o k l).continuousOn.comp hzSmooth.continuous.continuousOn
        (fun _ hw => hw)
    exact (hΓ.mul (hRCoord i k)).mul (hRCoord j l)
  have hRC : ContinuousOn R Ω := continuousOn_pi.mpr hR
  have hGC : ContinuousOn G Ω := continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hG i))
  obtain ⟨rBound, hRBound⟩ := hCompact.exists_bound_of_continuousOn (hRC.mono hValid)
  obtain ⟨gBound, hGBound⟩ := hCompact.exists_bound_of_continuousOn (hGC.mono hValid)
  let Rmax := max rBound 1
  let Gmax := max gBound 1
  have hRmax : 0 < Rmax := zero_lt_one.trans_le (le_max_right _ _)
  have hGmax : 0 < Gmax := zero_lt_one.trans_le (le_max_right _ _)
  have hRi (w : E) (hw : w ∈ S) (i : Fin 3) : ‖R w i‖ ≤ Rmax :=
    (norm_le_pi_norm (R w) i).trans ((hRBound w hw).trans (le_max_left _ _))
  have hGij (w : E) (hw : w ∈ S) (i j : Fin 3) : ‖G w i j‖ ≤ Gmax :=
    (norm_le_pi_norm (G w i) j).trans
      ((norm_le_pi_norm (G w) i).trans ((hGBound w hw).trans (le_max_left _ _)))
  obtain ⟨Vmax, hVmax, hValues⟩ := coordinate_frame_bound n hn q F.L F.r hr hTarget
  let X := 9 * Rmax * Rmax
  let Y := 3 * Gmax * Vmax
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  let C' := 9 * (X + Y)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro a T hT A Jflat readZero readJet coef Dflat

  let N (w : E) : E →L[ℝ] ℝ := (chartRead a q (z w)).comp F.L.toContinuousLinearMap
  have hBase : ContDiffOn ℝ ∞ (chartRead a q) c.target :=
    (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn a hT q).1
  have hN : ContDiffOn ℝ ∞ N Ω := by
    let precompose : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
      (ContinuousLinearMap.compL ℝ E E ℝ).flip F.L.toContinuousLinearMap
    exact precompose.contDiff.comp_contDiffOn
      (hBase.comp hzSmooth.contDiffOn (fun _ hw => hw))
  have hPhysical (w : E) (hw : w ∈ S) :
      ‖readJet (point w)‖ ≤ C' * (‖Jflat w‖ + ‖readZero (point w)‖) := by
    let B := fderiv ℝ N w
    have hNDiff : DifferentiableAt ℝ N w :=
      ((hN w (hValid hw)).contDiffAt (hΩ.mem_nhds (hValid hw))).differentiableAt (by simp)
    have hEval (s t' : E) : B s t' = fderiv ℝ (fun w' => N w' t') w s := by
      let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t'
      have h := (eval.hasFDerivAt.comp w hNDiff.hasFDerivAt).fderiv
      exact (DFunLike.congr_fun h s).symm
    have hzDeriv : HasFDerivAt z F.L.toContinuousLinearMap w :=
      F.L.toContinuousLinearMap.hasFDerivAt.const_add (c q)
    have hChain (s t' : E) :
        B s t' = fderiv ℝ (fun y => chartRead a q y (F.L t')) (z w) (F.L s) := by
      have hFixed : ContDiffOn ℝ ∞ (fun y => chartRead a q y (F.L t')) c.target :=
        hBase.clm_apply contDiffOn_const
      have hFixedD : DifferentiableAt ℝ (fun y => chartRead a q y (F.L t')) (z w) :=
        ((hFixed (z w) (hTarget w hw)).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hTarget w hw))).differentiableAt (by simp)
      have h := (hFixedD.hasFDerivAt.comp w hzDeriv).fderiv
      exact (hEval s t').trans (DFunLike.congr_fun h s)
    have hJet (i j : Fin 3) :
        readJet (point w) (i,j) = B (R w i) (R w j) - N w (G w i j) := by
      have h := actual_jet_of_fixed_chart_directions g a hT q (z w) (F.L (R w i)) (F.L (R w j))
        (hTarget w hw)
      change jetAt ℝ g D T 1 (point w)
        ![mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (R w i)),
          mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (F.L (R w j))] =
          fderiv ℝ (fun y => chartRead a q y (F.L (R w j))) (z w) (F.L (R w i)) -
            chartRead a q (z w) (Gamma g q (z w) (F.L (R w i)) (F.L (R w j))) at h
      rw [hRBack w (hValid hw) i, hRBack w (hValid hw) j, ← hChain] at h
      change jetAt ℝ g D T 1 (point w)
        ![e (point w) i, e (point w) j] =
        B (R w i) (R w j) -
          chartRead a q (z w) (F.L (F.L.symm (Gamma g q (z w) (F.L (R w i)) (F.L (R w j)))))
      rw [F.L.apply_symm_apply]
      exact h
    have hFlat (i j : Fin 3) : B (b i) (b j) = Jflat w (i,j) := hEval (b i) (b j)
    let u : E := WithLp.toLp 2 (fun i : Fin 3 => A i w)
    have hVal : ‖u‖ ≤ Vmax * ‖readZero (point w)‖ := hValues a w hw
    have hValEntry (i : Fin 3) : |N w (b i)| ≤ ‖u‖ := by
      change |u i| ≤ ‖u‖
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

    have hFirst (i j : Fin 3) : |B (R w i) (R w j)| ≤ X * ‖Jflat w‖ := by
      calc
        _ ≤ 9 * ‖R w i‖ * ‖R w j‖ * ‖Jflat w‖ :=
          bilinear_row_eval_le B (Jflat w) hFlat (R w i) (R w j)
        _ ≤ X * ‖Jflat w‖ := by
          dsimp only [X]
          gcongr
          · exact hRi w hw i
          · exact hRi w hw j
    have hSecond (i j : Fin 3) : |N w (G w i j)| ≤ Y * ‖readZero (point w)‖ := by
      calc
        _ ≤ 3 * ‖G w i j‖ * ‖u‖ := scalar_row_eval_le (N w) (G w i j) ‖u‖ hValEntry
        _ ≤ 3 * Gmax * (Vmax * ‖readZero (point w)‖) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hGij w hw i j) (by norm_num))
            hVal (norm_nonneg _) (by positivity)
        _ = Y * ‖readZero (point w)‖ := by dsimp only [Y]; ring
    let bound := X * ‖Jflat w‖ + Y * ‖readZero (point w)‖
    have hEntry (ij : Fin 3 × Fin 3) : |readJet (point w) ij| ≤ bound := by
      rcases ij with ⟨i,j⟩
      rw [hJet i j]
      calc
        _ ≤ |B (R w i) (R w j)| + |N w (G w i j)| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (B (R w i) (R w j)) (N w (G w i j))
        _ ≤ bound := add_le_add (hFirst i j) (hSecond i j)
    calc
      ‖readJet (point w)‖ ≤ 9 * bound := jet_norm_le_of_entries _ bound hEntry
      _ ≤ C' * (‖Jflat w‖ + ‖readZero (point w)‖) := by
        dsimp only [C', bound]
        nlinarith only [mul_nonneg hX.le (norm_nonneg (readZero (point w))),
          mul_nonneg hY.le (norm_nonneg (Jflat w))]
  refine ⟨hPhysical, ?_⟩
  intro p hp
  have hpSource : p ∈ c.source := hp.1
  have hw : coord p ∈ Metric.ball (0 : E) F.r := hp.2
  have hPoint : point (coord p) = p := by
    change c.symm (c q + F.L (F.L.symm (c p - c q))) = p
    rw [F.L.apply_symm_apply, add_comm (c q), sub_add_cancel, c.left_inv hpSource]
  have hEq (i : Fin 3) : coef i =ᶠ[𝓝 (coord p)] A i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
    exact ite_eq_left hv
  have hDerivative : Dflat (coord p) = Jflat (coord p) := by
    apply WithLp.ofLp_injective 2
    funext ij
    change fderiv ℝ (coef ij.2) (coord p) (b ij.1) = fderiv ℝ (A ij.2) (coord p) (b ij.1)
    rw [(hEq ij.2).fderiv_eq]
  simpa only [hDerivative, hPoint] using hPhysical (coord p) (Metric.ball_subset_closedBall hw)

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularNormalizedChartsControlTheirActualPhysicalJets
