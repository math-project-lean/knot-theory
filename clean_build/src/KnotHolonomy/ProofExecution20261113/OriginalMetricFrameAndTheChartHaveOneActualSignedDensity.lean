import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricFrameAndTheChartHaveOneActualSignedDensity

universe u

open private native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private gram_matrix_of_frame_change from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

/- The columns are indexed by the argument slots of the top form.  In particular
   the metric normalization acts on the right of the coordinate matrix. -/
private def columns (V : Fin 4 → Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => (V k).ofLp i

private theorem coordinate_determinant (V : Fin 4 → Model 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det V = (columns V).det := by
  have hcols : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix V = columns V := by
    apply Matrix.ext
    intro i k
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).coe_toBasis_repr_apply (V k) i
  rw [Module.Basis.det_apply, hcols]

private theorem columns_of_linear_combinations
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (j : E →L[ℝ] Model 4) (v : Fin 4 → E) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    columns (fun i => j (∑ k, R k i • v k)) = columns (fun i => j (v i)) * R := by
  apply Matrix.ext
  intro a i
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj a).comp j
  change L (∑ k, R k i • v k) = (columns (fun k => j (v k)) * R) a i
  rw [map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change L (R k i • v k) = L (v k) * R k i
  rw [map_smul, smul_eq_mul, mul_comm]

/- The square root in metricFrame is the positive square root of the native
   Gram matrix.  Its inverse changes the size of a determinant by a positive
   factor, so it cannot introduce an orientation reversal. -/
private theorem inverse_root_determinant
    (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.PosDef) :
    0 < ((CFC.sqrt H)⁻¹).det ∧
      H.det * ((CFC.sqrt H)⁻¹).det ^ 2 = 1 := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := CFC.sqrt H
  have hnn : 0 ≤ H := hH.posSemidef.nonneg
  have hR : R.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff H hnn).mpr hH.isUnit)
  have hprod : R * R = H := CFC.sqrt_mul_sqrt_self H hnn
  have hsq : R.det ^ 2 = H.det := by
    rw [pow_two, ← Matrix.det_mul, hprod]
  change 0 < (R⁻¹).det ∧ H.det * (R⁻¹).det ^ 2 = 1
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  refine ⟨inv_pos.mpr hR.det_pos, ?_⟩
  rw [← hsq, ← mul_pow, mul_inv_cancel₀ hR.det_pos.ne', one_pow]

/- H is the metric in the preferred tangent frame, A in the chart frame.
   T carries the former into coordinates and D carries the metric frame.
   Positivity of H also forces positivity of the chart determinant. -/
private theorem determinant_normalization
    (H A T D : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.PosDef)
    (hGram : H = Tᵀ * A * T) (hD : D = T * (CFC.sqrt H)⁻¹) :
    0 < Real.sqrt A.det ∧
    (Real.sqrt A.det * D.det) ^ 2 = 1 ∧
    ∃ a : ℝ, 0 < a ∧ Real.sqrt A.det * D.det = T.det * a := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := (CFC.sqrt H)⁻¹
  have hsize : H.det = T.det ^ 2 * A.det := by
    rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have ha : 0 < A.det := by
    have hpos : 0 < T.det ^ 2 * A.det := by
      rw [← hsize]
      exact hH.det_pos
    exact pos_of_mul_pos_right hpos (sq_nonneg T.det)
  have hr := Real.sqrt_pos.mpr ha
  obtain ⟨hR, hunit⟩ := inverse_root_determinant H hH
  have hdet : D.det = T.det * R.det := by
    rw [hD, Matrix.det_mul]
  refine ⟨hr, ?_, Real.sqrt A.det * R.det, mul_pos hr hR, ?_⟩
  · calc
      (Real.sqrt A.det * D.det) ^ 2 = A.det * (T.det * R.det) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha.le, hdet]
      _ = H.det * R.det ^ 2 := by rw [hsize]; ring
      _ = 1 := hunit
  · rw [hdet]
    ring

/- The sign from the tangent frame is multiplied by the signed Jacobian.
   Certifying positivity after multiplication by the chart coefficient avoids
   taking a square root with an implicit orientation choice. -/
private theorem sign_from_nonzero_coefficient (f w t d : ℝ)
    (hf : f ≠ 0) (hchange : f = w * t) (hunit : d ^ 2 = 1)
    (hscale : ∃ a : ℝ, 0 < a ∧ d = t * a) :
    (if 0 < f then (1 : ℝ) else -1) * d = (if 0 < w then (1 : ℝ) else -1) ∧
    w ≠ 0 := by
  let ε := if 0 < f then (1 : ℝ) else -1
  have hwt : w * t ≠ 0 := by rw [← hchange]; exact hf
  have hw : w ≠ 0 := (mul_ne_zero_iff.mp hwt).1
  have hε : 0 < ε * f := by
    rcases lt_or_gt_of_ne hf with h | h
    · change 0 < (if 0 < f then (1 : ℝ) else -1) * f
      rw [ite_eq_right h.not_gt, neg_one_mul]
      exact neg_pos.mpr h
    · change 0 < (if 0 < f then (1 : ℝ) else -1) * f
      rw [ite_eq_left h, one_mul]
      exact h
  have hεsq : ε ^ 2 = 1 := by
    unfold ε
    split <;> norm_num
  obtain ⟨a, ha, hd⟩ := hscale
  have hpos : 0 < (ε * d) * w := by
    calc
      0 < (ε * f) * a := mul_pos hε ha
      _ = (ε * d) * w := by rw [hchange, hd]; ring
  have hsq : (ε * d) ^ 2 = 1 := by rw [mul_pow, hεsq, hunit, one_mul]
  refine ⟨?_, hw⟩
  change ε * d = (if 0 < w then (1 : ℝ) else -1)
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h, one_mul] at hpos
    rw [h, ite_eq_left hpos]
  · rw [h, neg_one_mul, neg_pos] at hpos
    rw [h, ite_eq_right hpos.not_gt]

/- Both halves of the actual trivialization are needed at the same point.
   The inverse derivative in chartFrame is unrestricted because the model
   has no boundary.  The last step uses c (c.symm z) = z on the target. -/
private theorem chart_trivialization_at_target
    {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p
    let q := c.symm z
    let tr := trivializationAt (Model 4) (TangentSpace (𝓡 4)) p
    q ∈ tr.baseSet ∧
    tr.continuousLinearMapAt ℝ q = mfderiv (𝓡 4) (𝓡 4) c q ∧
    (fun i => tr.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ i)) = chartFrame p z := by
  intro c q tr
  have hq : q ∈ (chartAt (Model 4) p).source := by
    rw [← extChartAt_source (I := 𝓡 4)]
    exact c.map_target hz
  have hb : q ∈ tr.baseSet := by
    rw [show tr.baseSet = (chartAt (Model 4) p).source from
      TangentBundle.trivializationAt_baseSet (I := 𝓡 4) p]
    exact hq
  refine ⟨hb, TangentBundle.continuousLinearMapAt_trivializationAt
    (I := 𝓡 4) (x₀ := p) (x := q) hq, ?_⟩
  let W : Model 4 →L[ℝ] Model 4 := tr.symmL ℝ q
  have hW : W = (mfderivWithin (𝓡 4) (𝓡 4) c.symm
      (range (𝓡 4)) (c q) : Model 4 →L[ℝ] Model 4) :=
    TangentBundle.symmL_trivializationAt (I := 𝓡 4) (x₀ := p) (x := q) hq
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hW
  let J : Model 4 → Model 4 →L[ℝ] Model 4 :=
    fun y => mfderiv (𝓡 4) (𝓡 4) c.symm y
  have hJ : W = J z := hW.trans (congrArg J (c.right_inv hz))
  funext i
  exact DFunLike.congr_fun hJ (EuclideanSpace.basisFun (Fin 4) ℝ i)

private theorem chart_tangent_gram
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (p : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p
    let q := c.symm z
    let j : TangentSpace (𝓡 4) q →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c q
    let T : Matrix (Fin 4) (Fin 4) ℝ := columns (fun i => j (ASDGeometry.tangentFrame G q i))
    ASDGeometry.metricGram G g q = Tᵀ * ASDGeometry.chartMetricGram G g p z * T := by
  intro c q j T
  have hframe (i : Fin 4) :
      ASDGeometry.tangentFrame G q i = ∑ k, T k i • chartFrame p z k := by
    let Y := fun y => ASDGeometry.tangentFrame G y i
    have hentry (k : Fin 4) : T k i = (CovariantSobolev.chartVector p Y z) k := rfl
    calc
      ASDGeometry.tangentFrame G q i =
          ∑ k, (CovariantSobolev.chartVector p Y z) k • chartFrame p z k :=
        (FirstCovariantTensor.chartFrame_reconstruct (n := 4) p Y z hz).symm
      _ = ∑ k, T k i • chartFrame p z k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hentry]
  exact gram_matrix_of_frame_change (g.tensor q)
    (chartFrame p z) (ASDGeometry.tangentFrame G q) T hframe

private theorem chart_metric_columns
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (j : TangentSpace (𝓡 4) q →L[ℝ] Model 4) :
    columns (fun i => j (CovariantSobolev.metricFrame g q i)) =
      columns (fun i => j (ASDGeometry.tangentFrame G q i)) *
        (CFC.sqrt (ASDGeometry.metricGram G g q))⁻¹ :=
  columns_of_linear_combinations j (ASDGeometry.tangentFrame G q)
    (CFC.sqrt (ASDGeometry.metricGram G g q))⁻¹

/- The preferred frame can change discontinuously with q.  Continuity is
   asserted only for the evaluation on the fixed inverse-chart frame. -/
private theorem orientation_in_one_chart
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (p : ASDGeometry.Complement G) :
    let P := ASDGeometry.Complement G
    let c := extChartAt (𝓡 4) p
    let w := fun z => ASDGeometry.orientationForm G (c.symm z) (chartFrame p z)
    let tr := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) p
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let W := fun (q : P) i => tr.symmL ℝ q (b i)
    let coeff := fun q : P => ASDGeometry.orientationForm G q (W q)
    (ContinuousOn coeff tr.baseSet ∧ ∀ q ∈ tr.baseSet,
      ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) =
        coeff q * b.toBasis.det
          (fun i => tr.continuousLinearMapAt ℝ q (ASDGeometry.tangentFrame G q i))) →
    ContinuousOn w c.target ∧
    ∀ z ∈ c.target,
      let q := c.symm z
      let j : TangentSpace (𝓡 4) q →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c q
      ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) =
        w z * (columns (fun i => j (ASDGeometry.tangentFrame G q i))).det := by
  intro P c w tr b W coeff hread
  have hmaps : MapsTo c.symm c.target tr.baseSet :=
    fun z hz => (chart_trivialization_at_target p z hz).1
  have heq (z : Model 4) (hz : z ∈ c.target) : coeff (c.symm z) = w z :=
    congrArg (ASDGeometry.orientationForm G (c.symm z))
      (chart_trivialization_at_target p z hz).2.2
  constructor
  · have hc : ContinuousOn coeff tr.baseSet := hread.1
    have hcomp : ContinuousOn (coeff ∘ c.symm) c.target :=
      hc.comp (continuousOn_extChartAt_symm (I := 𝓡 4) p) hmaps
    exact hcomp.congr (fun z hz => (heq z hz).symm)
  · intro z hz q j
    have hj : tr.continuousLinearMapAt ℝ q = j :=
      (chart_trivialization_at_target p z hz).2.1
    have hdet : ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) =
        coeff (c.symm z) * b.toBasis.det
          (fun i => tr.continuousLinearMapAt ℝ q (ASDGeometry.tangentFrame G q i)) :=
      hread.2 q (hmaps hz)
    rw [heq z hz, hj] at hdet
    exact hdet.trans (congrArg (fun t : ℝ => w z * t)
      (coordinate_determinant (fun i => j (ASDGeometry.tangentFrame G q i))))

theorem metric_frame_and_the_chart_have_one_actual_signed_density :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let chartOrientation := fun z => ASDGeometry.orientationForm G (c.symm z) (chartFrame p z);
    ContinuousOn chartOrientation c.target ∧
    ∀ z ∈ c.target,
      0 < ρ z ∧ (ρ z * Matrix.det (mat (F z))) ^ 2 = 1 ∧
      ε (c.symm z) * (ρ z * Matrix.det (mat (F z))) =
        (if 0 < chartOrientation z then (1 : ℝ) else -1) ∧ chartOrientation z ≠ 0 := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g ε e hFrames p c j F mat ρ chartOrientation
  have hread :=
    (OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hFrames).1 p
  obtain ⟨hChartOrientation, hcoord⟩ := orientation_in_one_chart G p hread
  refine ⟨hChartOrientation, ?_⟩
  intro z hz
  let q := c.symm z
  let v := ASDGeometry.tangentFrame G q
  let f := ASDGeometry.orientationForm G q v
  let T : Matrix (Fin 4) (Fin 4) ℝ := mat (fun i => j q (v i))
  let D : Matrix (Fin 4) (Fin 4) ℝ := mat (F z)
  let H : Matrix (Fin 4) (Fin 4) ℝ := ASDGeometry.metricGram G g q
  let A : Matrix (Fin 4) (Fin 4) ℝ := ASDGeometry.chartMetricGram G g p z
  have hf : f ≠ 0 := native_ambient_inclusion_orientation_ne_zero G q
  have hchange : f = chartOrientation z * T.det := hcoord z hz
  have hH : H.PosDef :=
    @CFCMetricReadout.metricGram_posDef 4 P _
      (ASDGeometry.complementCharts G) (ASDGeometry.complementManifold G) g q
  have hGram : H = Tᵀ * A * T := chart_tangent_gram G g p z hz
  have hD : D = T * (CFC.sqrt H)⁻¹ := chart_metric_columns G g q (j q)
  obtain ⟨hr, hunit, hscale⟩ := determinant_normalization H A T D hH hGram hD
  exact ⟨hr, hunit, sign_from_nonzero_coefficient f (chartOrientation z) T.det (ρ z * D.det)
    hf hchange hunit hscale⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let chartOrientation := fun z => ASDGeometry.orientationForm G (c.symm z) (chartFrame p z);
    ContinuousOn chartOrientation c.target ∧
    ∀ z ∈ c.target,
      0 < ρ z ∧ (ρ z * Matrix.det (mat (F z))) ^ 2 = 1 ∧
      ε (c.symm z) * (ρ z * Matrix.det (mat (F z))) =
        (if 0 < chartOrientation z then (1 : ℝ) else -1) ∧ chartOrientation z ≠ 0 := metric_frame_and_the_chart_have_one_actual_signed_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalMetricFrameAndTheChartHaveOneActualSignedDensity
