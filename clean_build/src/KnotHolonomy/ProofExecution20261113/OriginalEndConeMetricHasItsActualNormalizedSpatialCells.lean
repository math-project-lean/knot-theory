import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame

noncomputable section

open Set Function Filter Topology Manifold Matrix
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells

def ExpectedWholeB2353 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ q : P,
      let c := extChartAt (𝓡 3) q
      let x := c q
      ∃ L : E ≃L[ℝ] E,
        (∀ i : Fin 3, mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm x (L (b i)) = e q i) ∧
        let z := fun w : E => x + L w
        let t := fun (w : E) (i : Fin 3) => mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (b i))
        let A : E → Matrix (Fin 3) (Fin 3) ℝ := fun w : E =>
          (fun i j : Fin 3 => g.tensor (c.symm (z w)) (t w i) (t w j) : Matrix (Fin 3) (Fin 3) ℝ)
        A 0 = 1 ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
            (∀ w ∈ Metric.closedBall (0 : E) r, z w ∈ c.target) ∧
            (∀ w ∈ Metric.closedBall (0 : E) r, IsUnit (A w).det) ∧
            (∀ i j : Fin 3,
              ContDiffOn ℝ ∞ (fun w => A w i j) (Metric.closedBall (0 : E) r) ∧
              ContDiffOn ℝ ∞ (fun w => (A w)⁻¹ i j) (Metric.closedBall (0 : E) r)) ∧
            ∀ w ∈ Metric.closedBall (0 : E) r, ∀ i j : Fin 3,
              |A w i j - (if i = j then 1 else 0)| < ε ∧
              |(A w)⁻¹ i j - (if i = j then 1 else 0)| < ε ∧
              ∀ k : Fin 3, ‖fderiv ℝ (fun v => A v i j) w (b k)‖ ≤ C

open KnotHolonomy.FullContracts20261013.CovariantSobolev (chartMetric)
open ChartMetricCoefficients (chartMetric_bilinear)

open private matrix_det_smooth from KnotHolonomy.ProofExecution20261113.ChartLeviCivita

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev ConeMatrix := Matrix (Fin 3) (Fin 3) ℝ

set_option backward.isDefEq.respectTransparency false in
private theorem actual_end_frame_equiv
    (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : KnotHolonomy.Family.KnotComplement.Complement K) :
    ∃ F : E3 ≃L[ℝ] TangentSpace (𝓡 3) q, ∀ i : Fin 3,
      F (EuclideanSpace.basisFun (Fin 3) ℝ i) = patchedConeFrame K (n : ℝ) 1 q i := by
  let frameMap := patchedConeFrameMap K (n : ℝ) 1 q
  let coframe (v : TangentSpace (𝓡 3) q) (i : Fin 3) : ℝ :=
    BoundaryConeMetric.tensor K (n : ℝ) q (patchedConeFrame K (n : ℝ) 1 q i) v
  have hBasis (i : Fin 3) : frameMap (Pi.single i (1 : ℝ)) = patchedConeFrame K (n : ℝ) 1 q i := by
    change patchedConeFrameMap K (n : ℝ) 1 q (Pi.single i (1 : ℝ)) = _
    rw [patchedConeFrameMap_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hLeft : LeftInverse coframe frameMap := by
    intro v
    funext i
    change BoundaryConeMetric.tensor K (n : ℝ) q (patchedConeFrame K (n : ℝ) 1 q i) (frameMap v) = v i
    rw [BoundaryConeMetric.tensor_apply, ← hBasis i]
    change patchedConeInner K (n : ℝ) q
      (patchedConeFrameMap K (n : ℝ) 1 q (Pi.single i (1 : ℝ)))
      (patchedConeFrameMap K (n : ℝ) 1 q v) = v i
    rw [patchedConeFrameMap_inner K hn, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hRight : RightInverse coframe frameMap := by
    intro v
    obtain ⟨vk, hvk⟩ := patchedConeFrameMap_surjective K hn 1 q v
    change frameMap vk = v at hvk
    rw [← hvk, hLeft]
  let frameEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] TangentSpace (𝓡 3) q :=
    { frameMap with invFun := coframe, left_inv := hLeft, right_inv := hRight }
  let F : E3 ≃L[ℝ] TangentSpace (𝓡 3) q :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans frameEquiv).toContinuousLinearEquiv
  refine ⟨F, ?_⟩
  intro i
  change frameMap (WithLp.ofLp (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
  rw [EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  exact hBasis i

/-- Smooth actual matrices at the identity have one common ball for the
entries, inverse entries, and all the first directional derivatives. -/
private theorem normalized_matrix_small_cell
    (A : E3 → ConeMatrix) (U : Set E3) (hU : IsOpen U) (h0U : (0 : E3) ∈ U)
    (hA : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun w => A w i j) U)
    (hA0 : A 0 = 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.closedBall (0 : E3) r ⊆ U ∧
        (∀ w ∈ Metric.closedBall (0 : E3) r, IsUnit (A w).det) ∧
        (∀ i j : Fin 3,
          ContDiffOn ℝ ∞ (fun w => A w i j) (Metric.closedBall (0 : E3) r) ∧
          ContDiffOn ℝ ∞ (fun w => (A w)⁻¹ i j) (Metric.closedBall (0 : E3) r)) ∧
        ∀ w ∈ Metric.closedBall (0 : E3) r, ∀ i j : Fin 3,
          |A w i j - (if i = j then 1 else 0)| < ε ∧
          |(A w)⁻¹ i j - (if i = j then 1 else 0)| < ε ∧
          ∀ k : Fin 3, ‖fderiv ℝ (fun v => A v i j) w (EuclideanSpace.basisFun (Fin 3) ℝ k)‖ ≤ C := by
  classical
  intro ε hε
  have hd : ContDiffOn ℝ ∞ (fun w => (A w).det) U := matrix_det_smooth A U hA
  let V := U ∩ (fun w => (A w).det) ⁻¹' ({0} : Set ℝ)ᶜ
  have hV : IsOpen V := hd.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have h0V : (0 : E3) ∈ V := by
    refine ⟨h0U, ?_⟩
    simp [hA0]
  have hVU : V ⊆ U := Set.inter_subset_left
  have hNonzero (w : E3) (hw : w ∈ V) : (A w).det ≠ 0 := by
    simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using hw.2
  have hInv (i j : Fin 3) : ContDiffOn ℝ ∞ (fun w => (A w)⁻¹ i j) V := by
    have hAdj : ContDiffOn ℝ ∞ (fun w => (A w).adjugate i j) V := by
      simp_rw [Matrix.adjugate_apply]
      apply matrix_det_smooth (fun w : E3 => (A w).updateRow j (Pi.single i (1 : ℝ))) V
      intro k l
      by_cases hk : k = j
      · subst k
        simp only [Matrix.updateRow_self]
        exact contDiffOn_const
      · simpa only [Matrix.updateRow_apply, hk, ite_false] using (hA k l).mono hVU
    have hDinv : ContDiffOn ℝ ∞ (fun w : E3 => ((A w).det)⁻¹) V :=
      (hd.mono hVU).inv hNonzero
    have h : ContDiffOn ℝ ∞ (fun w : E3 => ((A w).det)⁻¹ * (A w).adjugate i j) V :=
      hDinv.mul hAdj
    apply h.congr
    intro w _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  have closeAt (f : E3 → ℝ) (d : ℝ) (hf : ContinuousAt f 0) (hfd : f 0 = d) :
      ∀ᶠ w in 𝓝 (0 : E3), |f w - d| < ε := by
    have hc : ContinuousAt (fun w => |f w - d|) (0 : E3) := (hf.sub continuousAt_const).abs
    have hNear : ∀ᶠ y in 𝓝 |f 0 - d|, y < ε :=
      Iio_mem_nhds (by simpa only [hfd, sub_self, abs_zero] using hε)
    exact hc.tendsto.eventually hNear
  have hNear (i j : Fin 3) : ∀ᶠ w in 𝓝 (0 : E3),
      |A w i j - (if i = j then 1 else 0)| < ε ∧
      |(A w)⁻¹ i j - (if i = j then 1 else 0)| < ε := by
    have hFirst := closeAt (fun w => A w i j) (if i = j then 1 else 0)
      ((hA i j).continuousOn.continuousAt (hU.mem_nhds h0U)) (by rw [hA0, Matrix.one_apply])
    have hSecond := closeAt (fun w => (A w)⁻¹ i j) (if i = j then 1 else 0)
      ((hInv i j).continuousOn.continuousAt (hV.mem_nhds h0V))
      (by rw [hA0, inv_one, Matrix.one_apply])
    exact hFirst.and hSecond
  let good : Set E3 := {w | w ∈ V ∧ ∀ i j : Fin 3,
    |A w i j - (if i = j then 1 else 0)| < ε ∧
    |(A w)⁻¹ i j - (if i = j then 1 else 0)| < ε}
  have hEntries : ∀ᶠ w in 𝓝 (0 : E3), ∀ i j : Fin 3,
      |A w i j - (if i = j then 1 else 0)| < ε ∧
      |(A w)⁻¹ i j - (if i = j then 1 else 0)| < ε :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hNear i)
  have hGood : good ∈ 𝓝 (0 : E3) := by
    filter_upwards [hV.mem_nhds h0V, hEntries] with w hw he
    exact ⟨hw, he⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hGood
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hClosed : Metric.closedBall (0 : E3) r ⊆ good :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hClosedV : Metric.closedBall (0 : E3) r ⊆ V := fun _ hw => (hClosed hw).1
  have hClosedU : Metric.closedBall (0 : E3) r ⊆ U := hClosedV.trans hVU
  let D (w : E3) (i j k : Fin 3) : ℝ :=
    fderiv ℝ (fun v => A v i j) w (EuclideanSpace.basisFun (Fin 3) ℝ k)
  have hD : ContDiffOn ℝ ∞ D U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro k
    exact ((hA i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hNonempty : (Metric.closedBall (0 : E3) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨wMax, hwMax, hMax⟩ := (isCompact_closedBall (0 : E3) r).exists_isMaxOn hNonempty
    (hD.continuousOn.norm.mono hClosedU)
  let C := ‖D wMax‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨r, C, hr, hC, hClosedU, ?_, ?_, ?_⟩
  · intro w hw
    exact isUnit_iff_ne_zero.mpr (hNonzero w (hClosedV hw))
  · intro i j
    exact ⟨(hA i j).mono hClosedU, (hInv i j).mono hClosedV⟩
  · intro w hw i j
    have hwRows := (hClosed hw).2 i j
    refine ⟨hwRows.1, hwRows.2, ?_⟩
    intro k
    calc
      ‖fderiv ℝ (fun v => A v i j) w (EuclideanSpace.basisFun (Fin 3) ℝ k)‖ = ‖D w i j k‖ := rfl
      _ ≤ ‖D w i j‖ := norm_le_pi_norm (D w i j) k
      _ ≤ ‖D w i‖ := norm_le_pi_norm (D w i) j
      _ ≤ ‖D w‖ := norm_le_pi_norm (D w) i
      _ ≤ ‖D wMax‖ := hMax hw
      _ ≤ C := le_add_of_nonneg_right zero_le_one

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem the_same_original_end_cone_metric_has_its_actual_normalized_spatial_cells :
    ExpectedWholeB2353 := by
  classical
  intro K n hn P E g e b q c x
  have hSource : q ∈ c.source := mem_extChartAt_source q
  have hx : x ∈ c.target := c.map_source hSource
  have hCenter : c.symm x = q := c.left_inv hSource
  obtain ⟨F, hF⟩ := actual_end_frame_equiv K n hn q
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 3) (x := q) hSource
  let L : E ≃L[ℝ] E :=
    (F.trans D).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
  have hAxes (i : Fin 3) : mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm x (L (b i)) = e q i := by
    have hComp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓡 3) (x := q) hSource
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hComp
    change (mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm x) (D (F (b i))) = e q i
    rw [show F (b i) = e q i from hF i]
    have hDVal (v : TangentSpace (𝓡 3) q) :
        D v = mfderiv (𝓡 3) 𝓘(ℝ,E) c q v := DFunLike.congr_fun hD v
    rw [hDVal]
    exact DFunLike.congr_fun hComp (e q i)
  refine ⟨L, hAxes, ?_⟩
  intro z t A
  have hz0 : z 0 = x := by simp [z]
  have ht0 (i : Fin 3) : t 0 i = e q i := by
    change mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z 0) (L (b i)) = _
    rw [hz0]
    exact hAxes i
  have hA0 : A 0 = 1 := by
    ext i j
    change g.tensor (c.symm (z 0)) (t 0 i) (t 0 j) = (1 : ConeMatrix) i j
    rw [hz0, hCenter, ht0 i, ht0 j, Matrix.one_apply]
    change BoundaryConeMetric.tensor K (n : ℝ) q (e q i) (e q j) = _
    rw [BoundaryConeMetric.tensor_apply]
    exact patchedConeFrame_inner K hn 1 q i j
  let U : Set E := z ⁻¹' c.target
  have hzSmooth : ContDiff ℝ ∞ z := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hU : IsOpen U := (isOpen_extChartAt_target q).preimage hzSmooth.continuous
  have h0U : (0 : E) ∈ U := by
    change z 0 ∈ c.target
    rwa [hz0]
  have hPush (y v : E) :
      (∑ k : Fin 3, v k • chartFrame q y k) = mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm y v := by
    have hExpand : (∑ k : Fin 3, v k • b k) = v := by
      simpa only [b, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v)
    change (∑ k : Fin 3, v k • mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm y (b k)) =
      mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm y v
    have h := congrArg (fun v : E => mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm y v) hExpand
    simpa only [map_sum, map_smul] using h
  have hGram (w : E) (i j : Fin 3) :
      A w i j = ∑ k : Fin 3, ∑ l : Fin 3,
        chartMetric g q (z w) k l * L (b i) k * L (b j) l := by
    have h := (chartMetric_bilinear g q (z w) (fun k : Fin 3 => L (b i) k)
      (fun l : Fin 3 => L (b j) l)).symm
    rw [hPush (z w) (L (b i)), hPush (z w) (L (b j))] at h
    exact h
  have hMetric (k l : Fin 3) : ContDiffOn ℝ ∞ (fun w => chartMetric g q (z w) k l) U := by
    have h : ContDiffOn ℝ ∞ (fun y : E => chartMetric g q y k l) c.target :=
      BoundaryConeMetric.tensor_coefficients_smooth K (n : ℝ) q k l
    exact h.comp hzSmooth.contDiffOn (fun _ hw => hw)
  have hSmooth (i j : Fin 3) : ContDiffOn ℝ ∞ (fun w => A w i j) U := by
    have hForm : ContDiffOn ℝ ∞ (fun w : E => ∑ k : Fin 3, ∑ l : Fin 3,
        chartMetric g q (z w) k l * L (b i) k * L (b j) l) U := by
      apply ContDiffOn.sum
      intro k _
      apply ContDiffOn.sum
      intro l _
      exact ((hMetric k l).mul contDiffOn_const).mul contDiffOn_const
    exact hForm.congr (fun w _ => hGram w i j)
  exact ⟨hA0, normalized_matrix_small_cell A U hU h0U hSmooth hA0⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells
