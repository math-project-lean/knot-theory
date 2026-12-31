import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
import KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric

noncomputable section
open Set Filter Function Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open PhysicalTangentMetric ChartMetricCoefficients
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 19000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison

universe u

private abbrev Params := ℝ × (ℝ × ℂ)
local notation "IX" => 𝓘(ℝ, Params)
local notation "I4" => 𝓘(ℝ, Model 4)

private def positiveClock (t : ℝ) : Completion.PositiveTime :=
  if h : 0 < t then ⟨t,h⟩ else ⟨2, by change (0 : ℝ) < 2; norm_num⟩

private theorem smooth_positiveClock (t : ℝ) (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ positiveClock t := by
  apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen positiveClock t).mp
  refine (contMDiffAt_id : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ id t).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact congrArg Subtype.val (dite_eq_left hr)

private theorem literal_torus_smooth
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions) (hν : (ν : ℝ) ≠ 0)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Q : Params → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    ∀ x, 1 < x.2.1 → ‖x.2.2‖ ≤ 1 → ContMDiffAt IX (𝓡 4) ∞ Q x := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro Q x hx hz
  let Y := EndBase K e
  obtain ⟨off, _, hF, _, _⟩ :=
    OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile.the_original_end_self_dual_field_has_its_actual_smooth_cylinder_profile
      S hS hν e
  let F := fun p : Y × Completion.PositiveTime => ASDGeometry.endPoint S.completion e
    (p.1.val,p.2) (off p)
  let J : Params → ℝ × ℂ := fun x => (x.1,x.2.2)
  let L : Params → Y × Completion.PositiveTime :=
    fun x => (G.tori.q i (J x),positiveClock x.2.1)
  have hJ : ContMDiff IX 𝓘(ℝ,ℝ × ℂ) ∞ J :=
    (show ContDiff ℝ ∞ J from contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contMDiff
  have hT : ContMDiff IX 𝓘(ℝ,ℝ) ∞ (fun x : Params => x.2.1) :=
    (show ContDiff ℝ ∞ (fun x : Params => x.2.1) from contDiff_fst.comp contDiff_snd).contMDiff
  have hL : ContMDiffAt IX Completion.ambientEndModel ∞ L x :=
    ((G.tori.smooth_at i x.1 x.2.2 hz).comp x hJ.contMDiffAt).prodMk
      ((smooth_positiveClock x.2.1 (zero_lt_one.trans hx)).comp x hT.contMDiffAt)
  have hF' : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F := hF
  refine ((hF' (L x)).comp x hL).congr_of_eventuallyEq ?_
  have hEvent : ∀ᶠ z : Params in 𝓝 x, 1 < z.2.1 :=
    hT.continuous.continuousAt.eventually_mem (Ioi_mem_nhds hx)
  filter_upwards [hEvent] with z ht
  apply Subtype.ext
  change (Q z).val = (F (L z)).val
  rw [show (Q z).val = canonicalEndPoint (disk := d) e
      (endTimeCylinder K e (z.2.1,G.tori.q i (z.1,z.2.2))) from hc.1 _]
  simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left ht,
    F, L, J, positiveClock, ASDGeometry.endPoint, dite_eq_left (zero_lt_one.trans ht)]

private theorem inverse_columns {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (a : P) (z v : Model 4) :
    (∑ i : Fin 4, v i • chartFrame a z i) =
      mfderiv I4 (𝓡 4) (extChartAt (𝓡 4) a).symm z v := by
  let L := mfderiv I4 (𝓡 4) (extChartAt (𝓡 4) a).symm z
  change (∑ i : Fin 4, v i • L (EuclideanSpace.basisFun (Fin 4) ℝ i)) = L v
  simp_rw [← L.map_smul]
  rw [← map_sum L]
  apply congrArg L
  simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem actual_speed_square_continuous_at
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (g : SmoothMetric (n := 4) P) (Q : Params → P)
    (U : Set (Params × Params)) (hU : ∀ z ∈ U, ContMDiffAt IX (𝓡 4) ∞ Q z.1) :
    ContinuousOn (fun z : Params × Params =>
      g.tensor (Q z.1) (mfderiv IX (𝓡 4) Q z.1 z.2) (mfderiv IX (𝓡 4) Q z.1 z.2)) U := by
  intro p hpU
  have hp := hU p hpU
  let a := Q p.1
  let c := extChartAt (𝓡 4) a
  let A : Params → Model 4 := c ∘ Q
  have hSource (y : P) (hy : y ∈ c.source) :
      ContMDiffAt (𝓡 4) I4 ∞ c y := by
    have hy' : y ∈ (chartAt (Model 4) a).source :=
      (extChartAt_source (I := 𝓡 4) a) ▸ hy
    have hN : (chartAt (Model 4) a).source ∈ 𝓝 y :=
      (extChartAt_source (I := 𝓡 4) a) ▸ ((isOpen_extChartAt_source a).mem_nhds hy)
    exact ((contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)) y hy').contMDiffAt hN
  have hpS : Q p.1 ∈ c.source := mem_extChartAt_source a
  have hA : ContDiffAt ℝ ∞ A p.1 :=
    contMDiffAt_iff_contDiffAt.mp ((hSource _ hpS).comp p.1 hp)
  let D : Params × Params → Model 4 := fun z => fderiv ℝ A z.1 z.2
  have hD : ContinuousAt D p :=
    ((hA.continuousAt_fderiv (by simp)).comp continuous_fst.continuousAt).clm_apply
      continuous_snd.continuousAt
  have hAtT : A p.1 ∈ c.target := c.map_source hpS
  have hB (i j : Fin 4) :
      ContinuousAt (fun z : Params × Params => chartMetric g a (A z.1) i j) p := by
    have ht := ((chartMetric_smooth g a i j) _ hAtT).continuousWithinAt.continuousAt
      ((isOpen_extChartAt_target a).mem_nhds hAtT)
    exact (ht.comp hA.continuousAt).comp continuous_fst.continuousAt
  have hD' (i : Fin 4) : ContinuousAt (fun z => D z i) p :=
    (EuclideanSpace.proj i).continuous.continuousAt.comp hD
  have hs : ContinuousAt (fun z : Params × Params =>
      ∑ i : Fin 4, ∑ j : Fin 4, chartMetric g a (A z.1) i j * D z i * D z j) p := by
    have finite_sum {κ : Type} (I : Finset κ) (f : κ → (Params × Params) → ℝ)
        (hf : ∀ i, ContinuousAt (f i) p) :
        ContinuousAt (fun a => ∑ i ∈ I, f i a) p := by
      classical
      induction I using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : Params × Params => (0 : ℝ)) p)
      | insert i I hi hI =>
        simp only [Finset.sum_insert hi]
        exact (hf i).add hI
    exact finite_sum Finset.univ _ (fun i =>
      finite_sum Finset.univ _ (fun j => ((hB i j).mul (hD' i)).mul (hD' j)))
  apply hs.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hpU
  have hQ : ∀ᶠ z : Params × Params in 𝓝[U] p, Q z.1 ∈ c.source :=
    ((hp.continuousAt.comp continuous_fst.continuousAt).eventually_mem
      ((isOpen_extChartAt_source a).mem_nhds hpS)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hQ, self_mem_nhdsWithin] with z hz hzU
  have hAz : D z = mfderiv (𝓡 4) I4 c (Q z.1) (mfderiv IX (𝓡 4) Q z.1 z.2) := by
    have hAtZ := mfderiv_comp_apply (I := IX) (I' := 𝓡 4) (I'' := I4) z.1
      ((hSource _ hz).mdifferentiableAt (by simp)) ((hU z hzU).mdifferentiableAt (by simp))
      (show TangentSpace IX z.1 from z.2)
    rw [mfderiv_eq_fderiv] at hAtZ
    exact hAtZ
  have hBack := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 4) (x := a) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hBack
  have hV :
      mfderiv I4 (𝓡 4) c.symm (A z.1) (D z) = mfderiv IX (𝓡 4) Q z.1 z.2 := by
    rw [hAz]
    exact DFunLike.congr_fun hBack (mfderiv IX (𝓡 4) Q z.1 z.2)
  have hi : (extChartAt (𝓡 4) a).symm (A z.1) = Q z.1 := c.left_inv hz
  rw [chartMetric_bilinear, inverse_columns, hV, hi]

/-- On the literal, unrescaled physical end tube, a compact native window
has a single physical metric bound for every velocity in both slots. -/
theorem the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity),
    let Q : ℝ × (ℝ × ℂ) → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    (∀ x, 1 < x.2.1 → ‖x.2.2‖ ≤ 1 →
      ContMDiffAt 𝓘(ℝ,ℝ × (ℝ × ℂ)) (𝓡 4) ∞ Q x) ∧
    ∀ (l u : ℝ), 1 < l →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ x : ℝ × (ℝ × ℂ), x.1 ∈ Icc (-1 : ℝ) 1 → x.2.1 ∈ Icc l u →
          ‖x.2.2‖ ≤ 1 → ∀ v : ℝ × (ℝ × ℂ),
          ‖((PhysicalTangent.toNative S.metricData.metric (Q x)).symm
              (mfderiv 𝓘(ℝ,ℝ × (ℝ × ℂ)) (𝓡 4) Q x v))‖ ≤ B * ‖v‖ := by
  classical
  intro K d ν omega S hS hν
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i Q
  have hQ := literal_torus_smooth S hS hν e c hc G i
  refine ⟨hQ,?_⟩
  intro l u hl
  let g := S.metricData.metric
  let P₀ : Set Params := Icc (-1 : ℝ) 1 ×ˢ (Icc l u ×ˢ Metric.closedBall (0 : ℂ) 1)
  let W : Set (Params × Params) := P₀ ×ˢ Metric.closedBall (0 : Params) 1
  let E : Params × Params → ℝ := fun z =>
    g.tensor (Q z.1) (mfderiv IX (𝓡 4) Q z.1 z.2) (mfderiv IX (𝓡 4) Q z.1 z.2)
  have hW : IsCompact W :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).prod
      (isCompact_closedBall _ _)
  have hE : ContinuousOn E W := by
    apply actual_speed_square_continuous_at g Q W
    intro z hz
    exact hQ z.1 (hl.trans_le hz.1.2.1.1)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1.2.2)
  obtain ⟨L,hL⟩ := hW.bddAbove_image hE
  let B : ℝ := max 1 L
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro x hx ht hz v
  let T := (PhysicalTangent.toNativeCL g (Q x)).symm.toContinuousLinearMap.comp
    (mfderiv IX (𝓡 4) Q x)
  change ‖T v‖ ≤ B * ‖v‖
  by_cases hv : v = 0
  · simp [hv]
  let w : Params := ‖v‖⁻¹ • v
  have hvp := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
  have hwW : (x,w) ∈ W :=
    ⟨⟨hx,ht,by simpa only [Metric.mem_closedBall, dist_zero_right] using hz⟩,
      by simp [Metric.mem_closedBall, hw]⟩
  have hwB : ‖T w‖ ^ 2 ≤ B := by
    rw [PhysicalTangent.norm_sq_eq_g]
    exact (hL ⟨(x,w),hwW,rfl⟩).trans (le_max_right _ _)
  have hBnn : 0 ≤ B := by linarith
  have hwNorm : ‖T w‖ ≤ B := le_of_sq_le_sq (hwB.trans (by
    nlinarith [mul_nonneg hBnn (sub_nonneg.mpr hB)])) hBnn
  have hScale : ‖v‖ • w = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
  calc
    ‖T v‖ = ‖v‖ * ‖T w‖ := by
      calc
        ‖T v‖ = ‖T (‖v‖ • w)‖ := congrArg (fun v => ‖T v‖) hScale.symm
        _ = _ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hvp.le]
    _ ≤ B * ‖v‖ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hwNorm hvp.le

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison

