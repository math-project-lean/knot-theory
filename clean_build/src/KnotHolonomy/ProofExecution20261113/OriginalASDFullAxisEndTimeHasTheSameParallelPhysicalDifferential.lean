import KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryMetricHasTheSameSmoothModelChartGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
import KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1211:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6772286d28d6_B1211_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev V3 := Model 3
private abbrev Boundary (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

private theorem spatial_inclusion_invertible (K : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement K → UnitS3) p).IsInvertible := by
  classical
  let U := KnotHolonomy.Family.KnotComplement.complementOpen K
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hIncSm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q := hIncSm.mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    rw [dite_eq_left y.property]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : V3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩

private theorem boundary_chart_roundtrip {K : Representative} {e : Bool}
    (a b : Boundary K e) (h : b ∈ (extChartAt (𝓡 3) a).source) (v : TangentSpace (𝓡 3) b) :
    let c := extChartAt (𝓡 3) a;
    (show V3 from mfderiv 𝓘(ℝ,V3) (𝓡 3) c.symm (c b)
      (mfderiv (𝓡 3) 𝓘(ℝ,V3) c b v)) = (show V3 from v) := by
  intro c
  have hD := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) h
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hD
  exact congrArg (fun L => L v) hD

private theorem cast_is_same_vector {M : Type u} [TopologicalSpace M] [ChartedSpace V4 M]
    {x y : M} (h : x = y) (v : TangentSpace (𝓡 4) x) :
    (show V4 from Eq.mp (congrArg (fun q : M => TangentSpace (𝓡 4) q) h) v) =
      (show V4 from v) := by
  subst y
  rfl

run_cmd recordBoundary "ACTUAL_BOUNDARY_AND_DEPENDENT_TANGENT_INVERSE"

set_option linter.style.haveILetI false in
private theorem actual_product_at_cover {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) {ν : ℕ} (D : ASDGeometry.MetricData G)
    (hProd : ASDGeometry.ProductEndNormalForm G ν D) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C) (e : Bool)
    (b : Boundary K e) (t : Completion.PositiveTime) (ht : 1 < t.val) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let p := (b.val,t);
    let em := ASDGeometry.openEndMap (d := disk) e;
    let inc : Boundary K e → UnitS3 := Subtype.val;
    let F := ASDGeometry.uniformizingMap G ν C;
    em p = F z.val →
    ∀ (u v : V4) (uS vS : TangentSpace (𝓡 3) b) (ut vt : ℝ),
      let du : TangentSpace Completion.ambientEndModel p := (mfderiv (𝓡 3) (𝓡 3) inc b uS,ut);
      let dv : TangentSpace Completion.ambientEndModel p := (mfderiv (𝓡 3) (𝓡 3) inc b vS,vt);
      (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em p du) =
        (show V4 from ASDGeometry.uniformizingDerivative G ν C z.val u) →
      (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em p dv) =
        (show V4 from ASDGeometry.uniformizingDerivative G ν C z.val v) →
      D.metric.tensor (ASDAdjoint.coverPoint ν C z) (ASDAdjoint.coverTangent ν C z u)
          (ASDAdjoint.coverTangent ν C z v) =
        KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
          (ASDGeometry.endKnot (K := K) e) (ν : ℝ) b uS vS + ut * vt := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p em inc F hEq u v uS vS ut vt du dv hdu hdv
  have hp : em p ∉ range (Completion.surfaceMap disk) := hEq.symm ▸ z.property.2
  let q := ASDGeometry.endPoint G e p hp
  let q' := ASDAdjoint.coverPoint ν C z
  have hq : q = q' := Subtype.ext hEq
  have hb : ASDGeometry.endBoundaryPoint G e p hp = b := Subtype.ext rfl
  have hSpatial (w : TangentSpace (𝓡 3) b) (r : ℝ) :
      (show V3 from ASDGeometry.endSpatialVector G e p hp
        (mfderiv (𝓡 3) (𝓡 3) inc b w,r)) = (show V3 from w) := by
    change (mfderiv (𝓡 3) (𝓡 3) inc (ASDGeometry.endBoundaryPoint G e p hp)).inverse
      (mfderiv (𝓡 3) (𝓡 3) inc b w) = w
    rw [hb]
    obtain ⟨i,hi⟩ := spatial_inclusion_invertible (ASDGeometry.endKnot (K := K) e) b
    change i.toContinuousLinearMap = mfderiv (𝓡 3) (𝓡 3) inc b at hi
    rw [← hi, ContinuousLinearMap.inverse_equiv]
    exact i.symm_apply_apply w
  have hDirection (w : V4) (a : TangentSpace Completion.ambientEndModel p)
      (ha : (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em p a) =
        (show V4 from ASDGeometry.uniformizingDerivative G ν C z.val w)) :
      (show V4 from ASDGeometry.endVector G e p hp a) = (show V4 from ASDAdjoint.coverTangent ν C z w) := by
    let w' : V4 := ASDGeometry.uniformizingDerivative G ν C z.val w
    calc
      _ = (show V4 from ASDGeometry.inclusionDerivativeInverse G q w') :=
        congrArg (fun x : V4 => (show V4 from ASDGeometry.inclusionDerivativeInverse G q x)) ha
      _ = _ := congrArg (fun y : ASDGeometry.Complement G =>
        (show V4 from ASDGeometry.inclusionDerivativeInverse G y w')) hq
  have h := hProd e p ht hp du dv
  have hU := hDirection u du hdu
  have hV := hDirection v dv hdv
  have hDu : (show V3 from ASDGeometry.endSpatialVector G e p hp du) = uS := hSpatial uS ut
  have hDv : (show V3 from ASDGeometry.endSpatialVector G e p hp dv) = vS := hSpatial vS vt
  have hL : D.metric.tensor q (ASDGeometry.endVector G e p hp du)
      (ASDGeometry.endVector G e p hp dv) =
      D.metric.tensor q' (ASDAdjoint.coverTangent ν C z u) (ASDAdjoint.coverTangent ν C z v) := by
    calc
      _ = D.metric.tensor q (ASDAdjoint.coverTangent ν C z u) (ASDAdjoint.coverTangent ν C z v) :=
        congrArg₂ (fun (a b : V4) => D.metric.tensor q a b) hU hV
      _ = _ := congrArg (fun p : ASDGeometry.Complement G => D.metric.tensor p
        (ASDAdjoint.coverTangent ν C z u) (ASDAdjoint.coverTangent ν C z v)) hq
  rw [← hL, h]
  change ut * vt + KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
    (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (ASDGeometry.endBoundaryPoint G e p hp)
    (ASDGeometry.endSpatialVector G e p hp du) (ASDGeometry.endSpatialVector G e p hp dv) = _
  have hA : KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (ASDGeometry.endBoundaryPoint G e p hp)
      (ASDGeometry.endSpatialVector G e p hp du) (ASDGeometry.endSpatialVector G e p hp dv) =
      KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) e) (ν : ℝ) b uS vS := by
    calc
      _ = KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
          (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (ASDGeometry.endBoundaryPoint G e p hp) uS vS :=
        congrArg₂ (fun (a b : V3) => KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
          (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (ASDGeometry.endBoundaryPoint G e p hp) a b) hDu hDv
      _ = _ := congrArg (fun y : Boundary K e =>
        KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
          (ASDGeometry.endKnot (K := K) e) (ν : ℝ) y uS vS) hb
  rw [hA, add_comm]

run_cmd recordBoundary "ACTUAL_PRODUCT_END_METRIC_ON_THE_SAME_COVER_TANGENTS"

private theorem gradient_bound_near
    (gc : SmoothMetric (n := 4) V4) (O AX : Set V4) (hO : IsOpen O) (f : V4 → ℝ)
    (hSq : ∀ x ∈ O \ AX, ∀ v : V4, (fderiv ℝ f x v)^2 ≤ originalCoverMetricLinear gc x v v) :
    ∀ a ∈ O, ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), Metric.ball a r ⊆ O ∧
      ∀ x ∈ Metric.ball a r \ AX, ‖fderiv ℝ f x‖ ≤ C := by
  intro a ha
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hO a ha
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hsmall : Metric.closedBall a r' ⊆ Metric.ball a r := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt (half_lt_self hr)
  obtain ⟨C,hC,hMetric⟩ := original_cover_metric_coordinates_bounded_on_compact gc
    (Metric.closedBall a r') (isCompact_closedBall a r')
  have hSub : Metric.ball a r' ⊆ O := Metric.ball_subset_closedBall.trans (hsmall.trans hBall)
  refine ⟨r',hr',C,hC.le,hSub,?_⟩
  intro x hx
  apply (fderiv ℝ f x).opNorm_le_bound hC.le
  intro v
  have hi := (hSq x ⟨hSub hx.1,hx.2⟩ v).trans (hMetric x (Metric.ball_subset_closedBall hx.1) v)
  have ht : (fderiv ℝ f x v)^2 ≤ (C * ‖v‖)^2 := by simpa only [mul_pow] using hi
  calc
    ‖fderiv ℝ f x v‖ = Real.sqrt ((fderiv ℝ f x v)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((C * ‖v‖)^2) := Real.sqrt_le_sqrt ht
    _ = _ := Real.sqrt_sq (mul_nonneg hC.le (norm_nonneg v))

private theorem extend_metric_bound (gc : SmoothMetric (n := 4) V4) (O A : Set V4)
    (hO : IsOpen O) (hA : A ⊆ O) (hd : O ⊆ closure A)
    (f : V4 → ℝ) (hf : ContDiffOn ℝ ∞ f O)
    (h : ∀ x ∈ A, ∀ v : V4, (fderiv ℝ f x v)^2 ≤ originalCoverMetricLinear gc x v v) :
    ∀ x ∈ O, ∀ v : V4, (fderiv ℝ f x v)^2 ≤ originalCoverMetricLinear gc x v v := by
  intro x hx v
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  have hv : ContDiffOn ℝ ∞ (fun _ : V4 => v) O := contDiffOn_const
  have hD : ContinuousOn (fun y => (fderiv ℝ f y v)^2) O :=
    ((hfd.clm_apply hv).pow 2).continuousOn
  have hM : Continuous fun y => originalCoverMetricLinear gc y v v :=
    (original_cover_metric_pairing_smooth gc v v).continuous
  have hNe : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd hx)
  have hMem : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto (hb := hNe) (((hD x hx).mono hA).tendsto)
    (hM.continuousAt.continuousWithinAt.tendsto)
    (hMem.mono fun y hy => h y hy v)

run_cmd recordBoundary "LOCAL_OPERATOR_NORM_AND_DENSE_PHYSICAL_BOUND"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (e : Bool),
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let em := ASDGeometry.openEndMap (d := disk) e;
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
    let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
    ∃ gc : SmoothMetric (n := 4) V,
      let g := S.metricData.metric;
      let m := fun (x u v : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
        m z.val u v = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      (∀ k : ℤ, MapsTo (ASDAdjoint.deckCoordinates ν k) O O ∧
        Set.EqOn (time ∘ ASDAdjoint.deckCoordinates ν k) time O) ∧
      ∀ x ∈ O, ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v) ∧
        (fderiv ℝ time x v)^2 ≤ m x v v := by
  classical
  intro K disk ν omega S G P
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
  intro hS s e C V U F em O time
  obtain ⟨_,gc,_,hg,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let AX : Set V := {x | ASDGeometry.normalProjection x = 0}
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hEm : Topology.IsOpenEmbedding em := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hTail : IsOpen {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val} :=
    isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hO : IsOpen O := hF.isOpen_inter_preimage hU (hEm.isOpenMap _ hTail)
  have hT : ContinuousOn time O := by
    have hc := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_continuous disk
    exact hc.comp_continuousOn (hF.mono inter_subset_left)
  have hDeck (k : ℤ) : MapsTo (ASDAdjoint.deckCoordinates ν k) O O ∧
      Set.EqOn (time ∘ ASDAdjoint.deckCoordinates ν k) time O := by
    refine ⟨?_,?_⟩
    · intro x hx
      refine ⟨C.deck_source k x hx.1,?_⟩
      change F (ASDAdjoint.deckCoordinates ν k x) ∈ em '' _
      have hEq : F (ASDAdjoint.deckCoordinates ν k x) = F x := C.deck_base k x hx.1
      rw [hEq]
      exact hx.2
    · intro x hx
      exact congrArg (KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk)
        (C.deck_base k x hx.1)
  have hΩ (x : V) (hx : x ∈ O \ AX) : x ∈ Ω :=
    (Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) x).mpr ⟨hx.1.1,hx.2⟩
  have hOΩ : Ω ∩ O = O \ AX := by
    ext x
    constructor
    · rintro ⟨hx,hxO⟩
      exact ⟨hxO,((Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) x).mp hx).2⟩
    · intro hx
      exact ⟨hΩ x hx,hx.1⟩
  run_tac liftM (recordBoundary "SAME_GC_OUTWARD_TIME_OPEN_END_AND_DECK_VALUES")
  have hOff (x : V) (hx : x ∈ O \ AX) :
      ContDiffAt ℝ ∞ time x ∧
      ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v) ∧
        (fderiv ℝ time x v)^2 ≤ originalCoverMetricLinear gc x v v := by
    obtain ⟨p₀,hpTime,hpEq⟩ := hx.1.2
    have hpEq' : em p₀ = F x := hpEq
    have hpOff : em p₀ ∉ range (Completion.surfaceMap disk) := hpEq'.symm ▸ (hΩ x hx).2
    let p : Boundary K e × Completion.PositiveTime :=
      (ASDGeometry.endBoundaryPoint G e p₀ hpOff,p₀.2)
    obtain ⟨N,b,t,a,hN,hxN,hNΩ,_,_,hVals,hb,hSplit,hBij,hRead⟩ :=
      OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates.same_actual_off_axis_end_uses_the_literal_boundary_chart_and_outward_time
        S s e x (hΩ x hx) p hpTime hpEq'.symm
    let c := extChartAt (𝓡 3) a
    let split : V → V3 × ℝ := fun y => (c (b y),(t y).val)
    let ep : V → UnitS3 × Completion.PositiveTime := fun y => ((b y).val,t y)
    let inc : Boundary K e → UnitS3 := Subtype.val
    have hbSource (y : V) (hy : y ∈ N) : b y ∈ c.source := (hVals y hy).2.2.1
    have hcAt (y : V) (hy : y ∈ N) : ContMDiffAt (𝓡 3) 𝓘(ℝ,V3) ∞ c (b y) := by
      apply contMDiffAt_extChartAt'
      simpa only [c, extChartAt_source] using hbSource y hy
    have hSpace : ContinuousOn (fun y => c (b y)) N := fun y hy =>
      (((hcAt y hy).comp y ((hb y hy).contMDiffAt (hN.mem_nhds hy))).continuousAt).continuousWithinAt
    have hν : (0 : ℝ) < ν := by exact_mod_cast hS.metric.1
    obtain ⟨W,ga,hW,hxW,_,hGa⟩ :=
      OriginalASDBoundaryMetricHasTheSameSmoothModelChartGerm.the_literal_boundary_cone_metric_has_its_same_smooth_spatial_model_germ
        (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν a (c (b x)) (c.map_source (hbSource x hxN))
    let N' := N ∩ (fun y => c (b y)) ⁻¹' W
    have hN' : IsOpen N' := hSpace.isOpen_inter_preimage hN hW
    have hxN' : x ∈ N' := ⟨hxN,hxW⟩
    have hPullMetric (y : V) (hy : y ∈ N') (u v : V) :
        originalCoverMetricLinear gc y u v =
          ga.tensor (split y).1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (split y).1).symm (fderiv ℝ split y u).1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (split y).1).symm (fderiv ℝ split y v).1) +
          (fderiv ℝ split y u).2 * (fderiv ℝ split y v).2 := by
      let q : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hNΩ hy.1⟩
      let sb (w : V) : TangentSpace (𝓡 3) (b y) :=
        mfderiv 𝓘(ℝ,V) (𝓡 3) b y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
      let st (w : V) : ℝ := fderiv ℝ time y w
      let native (w : V) : TangentSpace Completion.ambientEndModel (ep y) :=
        (mfderiv (𝓡 3) (𝓡 3) inc (b y) (sb w),st w)
      have hDu (w : V) :
          (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em (ep y) (native w)) =
            (show V4 from ASDGeometry.uniformizingDerivative G ν C.chart y w) := by
        obtain ⟨hEq,hd⟩ := (hRead y hy.1 w).2.2
        exact (cast_is_same_vector hEq _).symm.trans hd
      have hProduct := actual_product_at_cover G S.metricData hS.metric.2.2 C.chart q e
        (b y) (t y) (hVals y hy.1).1 (hVals y hy.1).2.1 u v (sb u) (sb v) (st u) (st v) (hDu u) (hDu v)
      have hBack (w : V) :
          (show V3 from mfderiv 𝓘(ℝ,V3) (𝓡 3) c.symm (c (b y))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b y))).symm (fderiv ℝ split y w).1)) =
            (show V3 from sb w) := by
        rw [(hRead y hy.1 w).1, ContinuousLinearEquiv.symm_apply_apply]
        exact boundary_chart_roundtrip a (b y) (hbSource y hy.1) (sb w)
      have hGa' := hGa (c (b y)) hy.2 (fderiv ℝ split y u).1 (fderiv ℝ split y v).1
      change ga.tensor (c (b y)) _ _ =
          KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner (ASDGeometry.endKnot (K := K) e)
            (ν : ℝ) (c.symm (c (b y))) _ _ at hGa'
      have hBase : c.symm (c (b y)) = b y := c.left_inv (hbSource y hy.1)
      have hBackBoth := congrArg₂ (fun (u' v' : V3) =>
        KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner (ASDGeometry.endKnot (K := K) e)
          (ν : ℝ) (c.symm (c (b y))) u' v') (hBack u) (hBack v)
      have hAngle : ga.tensor (c (b y))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b y))).symm (fderiv ℝ split y u).1)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b y))).symm (fderiv ℝ split y v).1) =
          KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner (ASDGeometry.endKnot (K := K) e)
            (ν : ℝ) (b y) (sb u) (sb v) :=
        hGa'.trans (hBackBoth.trans (congrArg (fun z : Boundary K e =>
          KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner (ASDGeometry.endKnot (K := K) e)
            (ν : ℝ) z (sb u) (sb v)) hBase))
      calc
        _ = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart q)
            (ASDAdjoint.coverTangent ν C.chart q u) (ASDAdjoint.coverTangent ν C.chart q v) := hg q u v
        _ = _ := by
          change _ = ga.tensor (c (b y)) _ _ + (fderiv ℝ split y u).2 * (fderiv ℝ split y v).2
          rw [hAngle, (hRead y hy.1 u).2.1, (hRead y hy.1 v).2.1]
          exact hProduct
    obtain ⟨hSm,hH,hSq⟩ :=
      OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover.same_actual_product_end_time_has_zero_covariant_hessian_in_its_same_cover_metric
        gc ga N' split hN' (hSplit.mono inter_subset_left) (fun y hy => hBij y hy.1) hPullMetric
    have hNear : time =ᶠ[𝓝 x] (fun y => (split y).2) := by
      filter_upwards [hN'.mem_nhds hxN'] with y hy using (hVals y hy.1).2.2.2
    have h1 := hNear.fderiv_eq (𝕜 := ℝ)
    have h2 := (hNear.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    refine ⟨((hSm x hxN').contDiffAt (hN'.mem_nhds hxN')).congr_of_eventuallyEq hNear, ?_⟩
    intro u v
    rw [h2,h1]
    exact ⟨hH x hxN' u v, hSq x hxN' v⟩
  run_tac liftM (recordBoundary "OFF_AXIS_PRODUCT_HESSIAN_WITH_ORIGINAL_METRIC_PROVED")
  have hOffSm : ContDiffOn ℝ ∞ time (O \ AX) := fun x hx => (hOff x hx).1.contDiffWithinAt
  have hSqOff (x : V) (hx : x ∈ O \ AX) (v : V) :
      (fderiv ℝ time x v)^2 ≤ originalCoverMetricLinear gc x v v := (hOff x hx).2 0 v |>.2
  obtain ⟨hSm,hH⟩ :=
    OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis.same_scalar_with_the_actual_parallel_first_jet_extends_smoothly_across_the_deleted_axis
      O hO (originalCoverChristoffelLinear gc) time
        (original_cover_christoffel_linear_smooth gc).contDiffOn hT hOffSm
        (gradient_bound_near gc O AX hO time hSqOff) (fun x hx u v => (hOff x hx).2 u v |>.1)
  have hDense : O ⊆ closure (O \ AX) := by
    intro x hx
    rw [← hOΩ]
    exact hO.closure_inter
      ⟨KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actual_full_source_subset_closure_off_axis
        ν C.chart hx.1,hx⟩
  have hSq := extend_metric_bound gc O (O \ AX) hO sdiff_subset hDense time hSm hSqOff
  refine ⟨gc,?_⟩
  intro g m
  exact ⟨hg,hO,hSm,hDeck,fun x hx u v => ⟨hH x hx u v,hSq x hx v⟩⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
