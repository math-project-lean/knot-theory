import KnotHolonomy.ProofExecution20261113.OriginalReciprocalScalarEquationHasItsActualMultiplierTest
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open private incoming_off_axis_point closed_original_ambient_tail from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
open private profile_smoothOn_cover from KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
open private scalar_germ_mvfderiv from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
open private actual_uniformizing_open_image from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualTrueEndWeightOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

universe u

private theorem actualRamp :
    let f := fun t : ℝ => ∫ s in (4 : ℝ)..t, Real.smoothTransition (s - 4)
    ContDiff ℝ ∞ f ∧
    (∀ t, HasDerivAt f (Real.smoothTransition (t - 4)) t) ∧
    (∀ t, t ≤ 4 → f t = 0) ∧
    (∀ t, 5 ≤ t → f t = f 5 + (t - 5)) := by
  intro f
  let g := fun t : ℝ => Real.smoothTransition (t - 4)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 4 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuous.continuousAt
  refine ⟨?_,hf,?_,?_⟩
  · refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hf t).differentiableAt,?_⟩
    rwa [show deriv f = g from funext (fun t => (hf t).deriv)]
  · intro t ht
    have ez : EqOn g (fun _ => (0 : ℝ)) (uIcc 4 t) := by
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.2)
    change (∫ s in (4 : ℝ)..t, g s) = 0
    rw [intervalIntegral.integral_congr ez,intervalIntegral.integral_zero]
  · intro t ht
    have eo : EqOn g (fun _ => (1 : ℝ)) (uIcc 5 t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
    have e : (∫ s in (4 : ℝ)..5, g s) + (∫ s in (5 : ℝ)..t, g s) = (∫ s in (4 : ℝ)..t, g s) := intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable 4 5) (hg.continuous.intervalIntegrable 5 t)
    rw [intervalIntegral.integral_congr eo,intervalIntegral.integral_const,
      smul_eq_mul,mul_one] at e
    exact e.symm

/- The profile is not compact on the long side. Its closed support lies
   strictly inside the open end; only there is ambient height smooth. -/
private theorem actualAmbientRamp {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (f : ℝ → ℝ) (hd : ContDiff ℝ ∞ f) (hz : ∀ t ≤ 4, f t = 0) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    let em := ASDGeometry.openEndMap (d := disk) e;
    let Ω := em '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
    ∃ b : Completion.Ambient disk → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ b ∧ tsupport b ⊆ Ω ∧
      (∀ z, b (em z) = f z.2.val) ∧
      ∀ x ∈ Ω, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (actualCompletedHeight disk) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro em Ω
  classical
  obtain ⟨p₀,_⟩ := incoming_off_axis_point G
  let z₀ : UnitS3 × Completion.PositiveTime := (p₀,⟨2,by change (0 : ℝ) < 2; norm_num⟩)
  obtain ⟨E,hValue,hSource,_,hSmooth⟩ :=
    original_actual_open_end_has_smooth_inverse_coordinates G e z₀
  let b := E.target.indicator (fun x => f (E.symm x).2.val)
  have hSrc (z : UnitS3 × Completion.PositiveTime) : z ∈ E.source := by
    rw [hSource]
    exact mem_univ z
  have hRead (z : UnitS3 × Completion.PositiveTime) : b (em z) = f z.2.val := by
    change b (ASDGeometry.openEndMap (d := disk) e z) = _
    rw [← hValue z]
    simp only [b,indicator_of_mem (E.map_source (hSrc z)),E.left_inv (hSrc z)]
  let tail := em '' {z : UnitS3 × Completion.PositiveTime | 4 ≤ z.2.val}
  have hClosed : IsClosed tail := closed_original_ambient_tail e 4 (by norm_num)
  have hZero (x : Completion.Ambient disk) (hx : x ∉ tail) : b x = 0 := by
    by_cases ht : x ∈ E.target
    · simp only [b, indicator_of_mem ht]
      apply hz
      apply le_of_not_ge
      exact fun hh => hx ⟨E.symm x,hh,(hValue _).symm.trans (E.right_inv ht)⟩
    · exact indicator_of_notMem ht _
  have hSupport : tsupport b ⊆ tail := by
    apply closure_minimal _ hClosed
    intro x hx
    by_contra hn
    exact (mem_support.mp hx) (hZero x hn)
  have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun z : UnitS3 × Completion.PositiveTime => z.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  refine ⟨b,?_,?_,hRead,?_⟩
  · intro x
    by_cases ht : x ∈ E.target
    · have hstep := hd.contMDiff.contMDiffAt.comp x (htime.contMDiffAt.comp x (hSmooth x ht))
      apply hstep.congr_of_eventuallyEq
      have hnear : ∀ᶠ y in 𝓝 x, y ∈ E.target := E.open_target.mem_nhds ht
      exact hnear.mono fun y hy => indicator_of_mem hy _
    · have hxt : x ∉ tail := by
        rintro ⟨z,_,rfl⟩
        have hh := E.map_source (hSrc z)
        rw [hValue z] at hh
        exact ht hh
      have hnear : ∀ᶠ y in 𝓝 x, y ∉ tail := hClosed.isOpen_compl.mem_nhds hxt
      exact contMDiffAt_const.congr_of_eventuallyEq (hnear.mono hZero)
  · intro x hx
    obtain ⟨z,hz',he⟩ := hSupport hx
    exact ⟨z,lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) hz',he⟩
  · intro x hx
    have ht : x ∈ E.target := by
      obtain ⟨z,_,rfl⟩ := hx
      have hh := E.map_source (hSrc z)
      rw [hValue z] at hh
      exact hh
    apply (htime.contMDiffAt.comp x (hSmooth x ht)).congr_of_eventuallyEq
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ E.target := E.open_target.mem_nhds ht
    filter_upwards [hnear] with y hy
    have hread := actualCompletedHeight_openEnd disk e (E.symm y)
    rw [← hValue _,E.right_inv hy] at hread
    exact hread

/- Read the time coordinate of the actual lifted unit vector. In particular
   this does not identify the Pi sup norm with a Euclidean norm. -/
private theorem actualEndUnitTime {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    let time := fun q : ASDGeometry.Complement G => actualCompletedHeight disk q.val;
    ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G e z hz;
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) time q →
      ∀ i : Fin 4, |mvfderiv (𝓡 4) time q (metricFrame D.metric q i)| ≤ 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro time e z ht hz q hq i
  let v := metricFrame D.metric q i
  obtain ⟨u,hu,huTime⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
    G ν D hD e z ht hz v (le_of_eq (original_preferred_metric_frame_has_native_unit_length D.metric q i))
  obtain ⟨U,f,hU,hzU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G e z hz
  have hgerm : time ∘ f =ᶠ[𝓝 z] fun p : UnitS3 × Completion.PositiveTime => p.2.val := by
    have hnear : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hzU
    filter_upwards [hnear] with y hy
    change actualCompletedHeight disk (f y).val = _
    rw [hval y hy,actualCompletedHeight_openEnd]
  have hpoint : f z = q := Subtype.ext (hval z hzU)
  have hchain := mvfderiv_comp_apply z
    (show MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) time (f z) from hpoint.symm ▸ hq)
    ((hf z hzU).mdifferentiableAt (by simp)) u
  have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_scalar_germ hgerm) u
  have htransport := congrArg (fun p : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) time p (show Model 4 from ASDGeometry.endVector G e z hz u)) hpoint
  have hs := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen z.2).comp z
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) z)
  have hd := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.2.val (L u)) hs.mfderiv
  have hread : mvfderiv (𝓡 4) time q v = u.2 := by
    rw [← hu]
    calc
      _ = mvfderiv (𝓡 4) time (f z) (ASDGeometry.endVector G e z hz u) := htransport.symm
      _ = mvfderiv Completion.ambientEndModel (time ∘ f) z u := by
        simpa only [hdf u] using hchain.symm
      _ = mvfderiv Completion.ambientEndModel
          (fun p : UnitS3 × Completion.PositiveTime => p.2.val) z u := hder
      _ = u.2 := hd
  change |mvfderiv (𝓡 4) time q v| ≤ 1
  rwa [hread]

private theorem actualRealDerivative {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (t F : M → ℝ) (p : M) (η : ℝ → ℝ) (c : ℝ)
    (ht : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) t p)
    (hη : HasDerivAt η c (t p)) (he : F =ᶠ[𝓝 p] η ∘ t) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) F p v = c * mvfderiv (𝓡 4) t p v := by
  rw [scalar_germ_mvfderiv p he]
  have hd := hη.hasFDerivAt
  refine (mvfderiv_comp_apply p hd.differentiableAt.mdifferentiableAt ht v).trans ?_
  rw [mvfderiv_eq_fderiv,hd.fderiv]
  change mvfderiv (𝓡 4) t p v * c = _
  exact mul_comm _ _

/- Compactness is in the ambient space, not in its regular-locus subtype.
   Use the genuine finite uniformizers at the missing axis. -/
private theorem actualBodyBound {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    let M := Completion.Ambient disk;
    ∀ w : P → ℝ, Continuous w →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ f : Model 4 → ℝ, ContinuousOn f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z))) →
    ∃ B ≥ (0 : ℝ), ∀ p : P, p.val ∈ originalCompletionCompactBody disk 5 → ‖w p‖ ≤ B := by
  classical
  intro G P M w hw hLift
  let Good := fun (O : Set M) (b : ℝ) => ∀ p : P, p.val ∈ O → ‖w p‖ ≤ b
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let cover := ASDGeometry.uniformizingMap G ν C.chart
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
      have hAxisData :=
        @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
          K disk ν omega S s
      have hx₀ : x₀ ∈ U := hAxisData.1
      have hx₀read : cover x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
      have hU : IsOpen U := C.uniformizing_open
      obtain ⟨f,hf,hfr⟩ := hLift s
      let b := ‖f x₀‖ + 1
      let V := U ∩ (fun z => ‖f z‖) ⁻¹' Set.Iio b
      have ho : IsOpen V := hf.norm.isOpen_inter_preimage hU isOpen_Iio
      have hi : x₀ ∈ V := ⟨hx₀,lt_add_one ‖f x₀‖⟩
      have hVU : V ⊆ U := Set.inter_subset_left
      have hO : IsOpen (cover '' V) := actual_uniformizing_open_image G ν hν C.chart V ho hVU
      refine ⟨cover '' V,hO,⟨x₀,hi,hx₀read⟩,b,by dsimp [b]; positivity,?_⟩
      intro p hp
      obtain ⟨z,hz,hzp⟩ := hp
      have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
        refine ⟨hVU hz,?_⟩
        change cover z ∉ Set.range (Completion.surfaceMap disk)
        rw [hzp]
        exact p.property
      let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
      have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
      have read : f z = w p := (hfr liftPoint).trans (congrArg w hpLift)
      rw [← read]
      exact le_of_lt (show ‖f z‖ < b from hz.2)
    · let q : P := ⟨x,hx⟩
      let b := ‖w q‖ + 1
      let V := (fun p => ‖w p‖) ⁻¹' Set.Iio b
      have ho : IsOpen V := isOpen_Iio.preimage hw.norm
      have hi : q ∈ V := lt_add_one ‖w q‖
      have hO : IsOpen ((Subtype.val : P → M) '' V) :=
        G.complementOpen.isOpen.isOpenMap_subtype_val V ho
      refine ⟨_,hO,⟨q,hi,rfl⟩,b,by dsimp [b]; positivity,?_⟩
      intro p hp
      obtain ⟨a,ha,hap⟩ := hp
      have hpV : p ∈ V := (Subtype.ext hap : a = p) ▸ ha
      exact le_of_lt (show ‖w p‖ < b from hpV)
  choose O hO hIn B hB hBound using hLocal
  have hCover : originalCompletionCompactBody disk 5 ⊆ ⋃ x : M, O x :=
    fun x _ => mem_iUnion.mpr ⟨x,hIn x⟩
  obtain ⟨t,ht⟩ := (original_completion_compact_body_isCompact disk 5).elim_finite_subcover O hO hCover
  refine ⟨∑ x ∈ t, B x,Finset.sum_nonneg fun x _ => hB x,?_⟩
  intro p hp
  obtain ⟨x,hx⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨hxt,hxp⟩ := mem_iUnion.mp hx
  exact (hBound x p hxp).trans (Finset.single_le_sum (f := B) (fun y _ => hB y) hxt)

theorem the_same_actual_low_equation_uses_the_true_two_end_clipped_reciprocal_weight :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let M := Completion.Ambient disk;
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  let good := fun (w : P → ℝ) =>
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z)) ∧
        ∀ j : ℤ, ∀ z ∈ U, f (ASDAdjoint.deckCoordinates ν j z) = f z;
  let α := fun (w : P → ℝ) (p : P) => (φ p * φ p) * w p;
  let «ω» := fun (w : P → ℝ) (p : P) (i : Fin 4) =>
    ((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) (α w) p (CovariantSobolev.metricFrame g p i);
  let drop := fun (w : P → ℝ) (z : H) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (scalarFirstJetProductLower ASDDomains.coefficientDimension («ω» w p) (z.val.ofLp 0 p));
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let time := fun p : P => height p.val;
  let dt := fun (p : P) (i : Fin 4) =>
    mvfderiv (𝓡 4) time p (CovariantSobolev.metricFrame g p i);
  let cut := fun t : ℝ => ∫ s in (4 : ℝ)..t, Real.smoothTransition (s - 4);
  let ramp := fun (e : Bool) (p : P) =>
    @ite ℝ (p ∈ R e) (Classical.propDecidable _) (cut (time p)) 0;
  let w := fun p : P => ((φ p)⁻¹ * (φ p)⁻¹) *
    Real.exp (-2 * (S.delta false * ramp false p + S.delta true * ramp true p));
  good w ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B) ∧
  (∀ e, ∀ p ∈ R e, height p.val ∈ Set.Icc (2 : ℝ) 3 → α w p = 1) ∧
  (∀ p, 0 < w p) ∧
  (∀ p, time p ≤ 4 → α w p = 1 ∧ «ω» w p = 0) ∧
  (∀ p, (∀ e, p ∉ R e) → α w p = 1 ∧ «ω» w p = 0) ∧
  (∀ e, ∀ p ∈ R e,
    α w p = Real.exp (-2 * S.delta e * cut (time p)) ∧
    (5 ≤ time p → w p = Real.exp (2 * S.delta e * (5 - cut 5))) ∧
    ∀ i, |dt p i| ≤ 1 ∧
      «ω» w p i = -2 * S.delta e * w p * Real.smoothTransition (time p - 4) * dt p i) ∧
  ∃ (lower : X →L[ℝ] H) (Dp Dm : H →L[ℝ] Lp GradF 2 μ),
    (∀ x : X, (lower x).val = scalarJetRestrict μ (show 1 ≤ 2 by decide) x.val) ∧
    DenseRange lower ∧ reads Dp Dm ∧
    (∀ (x : X) (h : H), inner ℝ (zeroY (L x)) (h.val.ofLp 0) = inner ℝ (Dp (lower x)) (Dm h)) ∧
    ∀ (h : H), (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) →
    ∀ z : H,
      Integrable (fun p => w p * inner ℝ (Dm z p) (Dm h p)) μ ∧
      Integrable (fun p => inner ℝ (drop w z p) (Dm h p)) μ ∧
      (∫ p, inner ℝ (w p • Dm z p + drop w z p) (Dm h p) ∂μ) = 0
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ L hL
  intro M H Core₁ jet₁ GradF grad reads good α «ω» drop
  intro endMap height domain R time dt cut ramp w
  obtain ⟨lower,Dp,Dm,hLower,hd,hr,hg,hTest⟩ :=
    OriginalReciprocalScalarEquationHasItsActualMultiplierTest.the_same_conjugate_green_gradients_test_the_actual_full_axis_reciprocal_multiplier
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  obtain ⟨region,readTime,p₀,hregions,hDisj,hopen,hread,htEq,hTimeM,hreadEnd,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  have hRegions : region = R := funext hregions
  rw [hRegions] at hDisj hopen hread
  obtain ⟨hdc,hc',hcZero,hcFar⟩ := actualRamp
  have hc : ContDiff ℝ ∞ cut := hdc
  have hRamp (e : Bool) := actualAmbientRamp G e cut hc hcZero
  choose F hF hSupp hFR htime using hRamp
  have hval (e : Bool) (p : P) (hp : p ∈ R e) :
      F e p.val = cut (time p) := by
    obtain ⟨z,_,he⟩ := hp
    change F e p.val = cut (actualCompletedHeight disk p.val)
    rw [← he,hFR,actualCompletedHeight_openEnd]
  have hreadF (e : Bool) (p : P) : F e p.val = ramp e p := by
    by_cases hp : p ∈ R e
    · rw [show ramp e p = cut (time p) from if_pos hp]
      exact hval e p hp
    · rw [show ramp e p = 0 from if_neg hp]
      exact image_eq_zero_of_notMem_tsupport (fun h => hp (hSupp e h))
  have hSm (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ramp e) := by
    rw [← show (fun p : P => F e p.val) = ramp e from funext (hreadF e)]
    exact (hF e).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hw : good w := by
    constructor
    · have hi := hφ.inv₀ hNe
      have hs : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun p => -2 * (S.delta false * ramp false p + S.delta true * ramp true p)) :=
        contMDiff_const.mul ((contMDiff_const.mul (hSm false)).add (contMDiff_const.mul (hSm true)))
      exact (hi.mul hi).mul (Real.contDiff_exp.contMDiff.comp hs)
    intro s C U
    let π₀ := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨f,hf,hfr,hfd,hfp,_,he⟩ := hReg.2.2.2 s
    have hcover (e : Bool) : ContDiffOn ℝ ∞ (F e ∘ π₀) U := by
      let O := U ∩ π₀ ⁻¹' (endMap e '' domain)
      let t := actualCompletedHeight disk ∘ π₀
      have hU : IsOpen U := C.uniformizing_open
      have hπ : ContinuousOn π₀ U :=
        C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hx => hx)
      have hO : IsOpen O := (he e).1
      have ht : ContDiffOn ℝ ∞ t O := (he e).2.1
      apply profile_smoothOn_cover hU hπ hO ht hc
      · intro x hx
        obtain ⟨z,_,hz⟩ := hx.2
        change F e (π₀ x) = cut (actualCompletedHeight disk (π₀ x))
        rw [← hz,hFR,actualCompletedHeight_openEnd]
      · exact fun _ hx hx' => ⟨hx,hSupp e hx'⟩
    have hi : ContDiffOn ℝ ∞ (fun x => (f x)⁻¹) U :=
      hf.inv (fun z hz => (hfp z hz).ne')
    let arg := fun z => -2 * (S.delta false * F false (π₀ z) + S.delta true * F true (π₀ z))
    have ha : ContDiffOn ℝ ∞ arg U :=
      contDiffOn_const.mul ((contDiffOn_const.mul (hcover false)).add (contDiffOn_const.mul (hcover true)))
    refine ⟨fun z => ((f z)⁻¹ * (f z)⁻¹) * Real.exp (arg z),
      (hi.mul hi).mul ha.exp,?_,?_⟩
    · intro z
      let p := ASDAdjoint.coverPoint ν C.chart z
      have hrp : f z.val = φ p := hfr z
      change ((f z.val)⁻¹ * (f z.val)⁻¹) *
        Real.exp (-2 * (S.delta false * F false p.val + S.delta true * F true p.val)) = w p
      rw [hrp,hreadF,hreadF] <;> rfl
    · intro j z hz
      have hπ : π₀ (ASDAdjoint.deckCoordinates ν j z) = π₀ z := C.deck_base j z hz
      dsimp only [arg]
      rw [hfd j z hz,hπ]
  have hwpos (p : P) : 0 < w p :=
    mul_pos (mul_pos (inv_pos.mpr (hPos p)) (inv_pos.mpr (hPos p))) (Real.exp_pos _)
  have hα (p : P) : α w p =
      Real.exp (-2 * (S.delta false * ramp false p + S.delta true * ramp true p)) := by
    dsimp only [α,w]
    rw [← mul_assoc, show (φ p * φ p) * ((φ p)⁻¹ * (φ p)⁻¹) = 1 by field_simp [hNe p],one_mul]
  have hαEnd (e : Bool) (p : P) (hp : p ∈ R e) :
      α w p = Real.exp (-2 * S.delta e * cut (time p)) := by
    rw [hα]
    cases e
    · have hn : p ∉ R true := Set.disjoint_left.mp hDisj hp
      simp only [ramp,if_pos hp,if_neg hn,mul_zero,add_zero,mul_assoc]
    · have hn : p ∉ R false := Set.disjoint_left.mp hDisj.symm hp
      simp only [ramp,if_pos hp,if_neg hn,mul_zero,zero_add,mul_assoc]
  have hEnd : ∀ e, ∀ p ∈ R e,
      α w p = Real.exp (-2 * S.delta e * cut (time p)) ∧
      (5 ≤ time p → w p = Real.exp (2 * S.delta e * (5 - cut 5))) ∧
      ∀ i, |dt p i| ≤ 1 ∧
        «ω» w p i = -2 * S.delta e * w p * Real.smoothTransition (time p - 4) * dt p i := by
    intro e p hp
    have hpoint := hαEnd e p hp
    have ht : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) time p :=
      ((htime e p.val hp).comp p (contMDiff_subtype_val (I := 𝓡 4)
        (U := G.complementOpen)).contMDiffAt).mdifferentiableAt (by simp)
    refine ⟨hpoint,?_,?_⟩
    · intro h5
      have htφ : φ p = Real.exp (-S.delta e * time p) := by
        obtain ⟨z,hz,htz,hqz⟩ := (hread e p).mp hp
        have hval' := hW.1.2.2.2 e z htz hz
        rw [if_pos trivial] at hval'
        have htz' : time p = z.2.val := by
          rw [← hqz]
          exact (htEq e _).symm.trans (hreadEnd e z hz htz)
        rw [htz',← hqz]
        exact hval'
      have hmul : (φ p * φ p) * w p = _ := hpoint
      apply mul_left_cancel₀ (mul_ne_zero (hNe p) (hNe p))
      rw [hmul,htφ,← Real.exp_add,← Real.exp_add]
      have htail : cut (time p) = cut 5 + (time p - 5) := hcFar (time p) h5
      rw [htail]
      congr 1 <;> ring
    · intro i
      constructor
      · obtain ⟨z,hz,htz,rfl⟩ := (hread e p).mp hp
        exact actualEndUnitTime G ν S.metricData hS.metric e z htz hz ht i
      · let c := -2 * S.delta e
        let η := fun t : ℝ => Real.exp (c * cut t)
        have hcut : HasDerivAt cut (Real.smoothTransition (time p - 4)) (time p) := hc' _
        have hη : HasDerivAt η
            (η (time p) * (c * Real.smoothTransition (time p - 4))) (time p) :=
          (hcut.const_mul c).exp
        have he : α w =ᶠ[𝓝 p] η ∘ time := by
          have hnear : ∀ᶠ q in 𝓝 p, q ∈ R e := (hopen e).mem_nhds hp
          exact hnear.mono (hαEnd e)
        have hder := actualRealDerivative time (α w) p η _ ht hη he (metricFrame g p i)
        have hval' : η (time p) = (φ p * φ p) * w p := hpoint.symm
        change ((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) (α w) p (metricFrame g p i) =
          c * w p * Real.smoothTransition (time p - 4) * mvfderiv (𝓡 4) time p (metricFrame g p i)
        rw [hder,hval']
        field_simp [hNe p] <;> ring
  have hOff (p : P) (hp : ∀ e, p ∉ R e) : α w p = 1 ∧ «ω» w p = 0 := by
    have hNear (e : Bool) : ramp e =ᶠ[𝓝 p] (0 : P → ℝ) := by
      apply notMem_tsupport_iff_eventuallyEq.mp
      have hs : tsupport (ramp e) ⊆ R e := by
        rw [← show (fun q : P => F e q.val) = ramp e from funext (hreadF e)]
        exact fun _ hq => hSupp e (tsupport_comp_subset_preimage
          (f := (Subtype.val : P → M)) (F e) continuous_subtype_val hq)
      exact fun h => hp e (hs h)
    have hconst : α w =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hNear false,hNear true] with q h₁ h₂
      rw [hα,show ramp false q = 0 from h₁,show ramp true q = 0 from h₂]
      simp
    refine ⟨hconst.self_of_nhds,?_⟩
    funext i
    dsimp only [«ω»]
    rw [scalar_germ_mvfderiv p hconst,mvfderiv_const]
    simp
  have hEarly (p : P) (hp : time p ≤ 4) : α w p = 1 ∧ «ω» w p = 0 := by
    by_cases hh : ∃ e, p ∈ R e
    · obtain ⟨e,he⟩ := hh
      obtain ⟨h₁,_,h₂⟩ := hEnd e p he
      constructor
      · rw [h₁,show cut (time p) = 0 from hcZero _ hp,mul_zero,Real.exp_zero]
      · funext i
        rw [(h₂ i).2,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp),mul_zero,zero_mul] <;> rfl
    · exact hOff p (not_exists.mp hh)
  obtain ⟨B₀,hB₀,hBody⟩ := actualBodyBound S hS.metric.1 w hw.1.continuous
    (fun s => by
      obtain ⟨f,hf,hfr,_⟩ := hw.2 s
      exact ⟨f,hf.continuousOn,hfr⟩)
  let tail := fun e : Bool => Real.exp (2 * S.delta e * (5 - cut 5))
  let B := max B₀ (max (tail false) (tail true))
  have hB : 0 ≤ B := hB₀.trans (le_max_left _ _)
  have hBw (p : P) : ‖w p‖ ≤ B := by
    by_cases hp : p.val ∈ originalCompletionCompactBody disk 5
    · exact (hBody p hp).trans (le_max_left _ _)
    · obtain ⟨e,z,htz,he⟩ :=
        original_completion_outside_compact_body_on_original_open_end G 5 (by norm_num) p hp
      have hpe : p ∈ R e := ⟨z,lt_trans (by norm_num : (1 : ℝ) < 5) htz,he⟩
      have ht : time p = z.2.val := by
        change actualCompletedHeight disk p.val = _
        rw [← he,actualCompletedHeight_openEnd]
      have h5 : 5 ≤ time p := ht.symm ▸ htz.le
      rw [Real.norm_of_nonneg (hwpos p).le,(hEnd e p hpe).2.1 h5]
      apply le_trans _ (le_max_right _ _)
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
  let D := max |-2 * S.delta false| |-2 * S.delta true|
  have hD : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  have hwB : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖w p‖ ≤ C ∧ ‖«ω» w p‖ ≤ C := by
    refine ⟨max B (D*B),hB.trans (le_max_left _ _),?_⟩
    intro p
    refine ⟨(hBw p).trans (le_max_left _ _),?_⟩
    apply le_trans _ (le_max_right _ _)
    by_cases hh : ∃ e, p ∈ R e
    · obtain ⟨e,he⟩ := hh
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hD hB)).mpr ?_
      intro i
      obtain ⟨hi,hei⟩ := (hEnd e p he).2.2 i
      have hδ : |-2 * S.delta e| ≤ D := by
        cases e
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hs : |Real.smoothTransition (time p - 4)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hwp : |w p| ≤ B := by simpa only [Real.norm_eq_abs] using hBw p
      rw [hei,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
      calc
        _ ≤ |-2 * S.delta e| * |w p| * |Real.smoothTransition (time p - 4)| * 1 :=
          mul_le_mul_of_nonneg_left hi (by positivity)
        _ ≤ D * B * 1 * 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hδ hwp (abs_nonneg _) hD)
            hs (abs_nonneg _) (mul_nonneg hD hB)) zero_le_one
        _ = D * B := by ring
    · rw [(hOff p (not_exists.mp hh)).2,norm_zero]
      exact mul_nonneg hD hB
  have hBand : ∀ e, ∀ p ∈ R e, height p.val ∈ Set.Icc (2 : ℝ) 3 → α w p = 1 :=
    fun _ p _ hp => (hEarly p (hp.2.trans (by norm_num : (3 : ℝ) ≤ 4))).1
  refine ⟨hw,hwB,hBand,hwpos,hEarly,hOff,hEnd,lower,Dp,Dm,hLower,hd,hr,hg,?_⟩
  exact fun h hWeak z => hTest h hWeak w hw hwB z

end KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
