import KnotHolonomy.ProofExecution20261113.OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullCoverHasItsActualReciprocalWeightCoefficients

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Family.KnotTubeMap
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1296:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7e9071545232_B1296_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk),
  let G := S.completion;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
  let height := actualCompletedHeight disk ∘ F;
  let sp := fun x : V => (WithLp.toLp 2 (fun i : Fin 3 => x.ofLp i.succ) : W);
  ∃ gc : SmoothMetric (n := 4) V,
    let m := fun (x a b : V) => gc.tensor x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm a)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm b);
    (∀ (z : Z) (v w : V), m z.val v w =
      S.metricData.metric.tensor (pc z)
        (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) ∧
    ∀ (side : Bool),
      let Kb := ASDGeometry.endKnot (K := K) side;
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
      let em := ASDGeometry.openEndMap (d := disk) side;
      ∀ (base : B) (c : Circle) (R : ℝ),
        R ≤ KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius Kb →
        let Ω := tubeArclengthSpatialRegion Kb c R ∩
          {y : W | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
        let p := fun y : W => regularCoveredParam Kb ν base ((tubeArclengthSpatialChart Kb c).symm y);
        ∀ (x : V) (y : W) (t : Completion.PositiveTime),
          x ∈ Z → y ∈ Ω → 1 < t.val → F x = em ((p y).val,t) →
          ∃ (e : OpenPartialHomeomorph V V) (τ : V → Completion.PositiveTime),
            x ∈ e.source ∧ e.source ⊆ Z ∧ sp (e x) = y ∧ τ x = t ∧
            ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
            (∀ z ∈ e.source,
              sp (e z) ∈ Ω ∧ 1 < (τ z).val ∧ (e z).ofLp 0 = (τ z).val ∧
              height z = (τ z).val ∧ F z = em ((p (sp (e z))).val,τ z)) ∧
            ∀ z ∈ e.source, ∀ v w : V,
              m z v w = inner ℝ (fderiv ℝ (fun q : V => e q) z v)
                (fderiv ℝ (fun q : V => e q) z w)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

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


private def spatialPart : V4 →L[ℝ] V3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 => PiLp.proj 2 (fun _ : Fin 4 => ℝ) i.succ)

private theorem inner_split_time_first (v w : V4) :
    inner ℝ v w = inner ℝ (spatialPart v) (spatialPart w) + v.ofLp 0 * w.ofLp 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    Fin.sum_univ_succ]
  change w.ofLp 0 * v.ofLp 0 + (w.ofLp 1 * v.ofLp 1 +
    (w.ofLp 2 * v.ofLp 2 + (w.ofLp 3 * v.ofLp 3 + 0))) =
    w.ofLp 1 * v.ofLp 1 + (w.ofLp 2 * v.ofLp 2 + (w.ofLp 3 * v.ofLp 3 + 0)) +
      v.ofLp 0 * w.ofLp 0
  ring

private theorem boundary_derivative_of_spatial_branch {K : Representative}
    {f : V4 → V3} {L : V4 →L[ℝ] V3} {x : V4} (hF : HasFDerivAt f L x)
    (p : V3 → KnotHolonomy.Family.KnotComplement.Complement K)
    (b : V4 → KnotHolonomy.Family.KnotComplement.Complement K)
    (hP : MDifferentiableAt 𝓘(ℝ,V3) (𝓡 3) p (f x))
    (hGerm : p ∘ f =ᶠ[𝓝 x] b) (v : V4) :
    (show V3 from mfderiv 𝓘(ℝ,V4) (𝓡 3) b x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) =
      (show V3 from mfderiv 𝓘(ℝ,V3) (𝓡 3) p (f x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (L v))) := by
  have hM : HasMFDerivAt 𝓘(ℝ,V4) 𝓘(ℝ,V3) f x L := hF.hasMFDerivAt
  have hNative := hGerm.mfderiv_eq (I := 𝓘(ℝ,V4)) (I' := (𝓡 3))
  rw [mfderiv_comp x hP hM.mdifferentiableAt, hM.mfderiv] at hNative
  exact (congrArg (fun A => A ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) hNative).symm

run_cmd recordBoundary "TRUE_TIME_FIRST_INNER_AND_SPATIAL_GERM_DERIVATIVE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_real_time_first_arclength_branch_pulls_back_the_same_full_cover_metric : literalOriginalJudgment.{u} := by
  intro K disk ν omega S hGeom s G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C V W Z U F pc height sp
  obtain ⟨_, gc, _, hMetric, _⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  refine ⟨gc, ?_⟩
  intro m
  refine ⟨hMetric, ?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_COVER_TENSOR_METRIC")
  intro side Kb B em base c R hR Ω p x y t hx hy ht hPoint
  have hν : ν ≠ 0 := Nat.ne_of_gt hGeom.metric.1
  obtain ⟨O,b,τ,a,hO,hxO,hOZ,hbx,hτx,hRead,hb,_,_,hD,hTransition⟩ :=
    OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition.the_same_off_axis_end_chart_has_a_smooth_time_first_inverse
      S s side x hx (p y,t) ht hPoint
  let old := extChartAt (𝓡 3) a
  have hBasePoint : b x = p y := hbx
  have hyOld : p y ∈ old.source := by
    rw [← hBasePoint]
    exact (hRead x hxO).2.2.1
  obtain ⟨σ,hyσ,hσy,_,hTarget,hσ,hσinv,_,hInverse⟩ :=
    (OriginalASDArclengthEndCoverHasItsActualLocalInverse.the_actual_punctured_arclength_cover_has_the_local_inverse_in_each_original_chart
      Kb ν hν base c R hR).2 y hy a hyOld
  have hxσ : old (b x) ∈ σ.source := by
    rw [hbx]
    exact hyσ
  obtain ⟨e,hxe,heO,heσ,he,heInv,heRead,heD⟩ := hTransition σ hσ hσinv hxσ
  have hPosition (z : V) (hz : z ∈ e.source) : sp (e z) = σ (old (b z)) := by
    apply PiLp.ext
    intro i
    exact (heRead z hz).2 i
  have hAtX : sp (e x) = y := by
    rw [hPosition x hxe, hbx]
    exact hσy
  have hArclength (z : V) (hz : z ∈ e.source) : sp (e z) ∈ Ω :=
    (hPosition z hz).symm ▸ hTarget (σ.map_source (heσ z hz))
  have hBoundary (z : V) (hz : z ∈ e.source) : p (sp (e z)) = b z := by
    calc
      _ = p (σ (old (b z))) := congrArg p (hPosition z hz)
      _ = old.symm (old (b z)) := hInverse _ (heσ z hz)
      _ = _ := old.left_inv (hRead z (heO hz)).2.2.1
  have hValues (z : V) (hz : z ∈ e.source) :
      sp (e z) ∈ Ω ∧ 1 < (τ z).val ∧ (e z).ofLp 0 = (τ z).val ∧
        height z = (τ z).val ∧ F z = em ((p (sp (e z))).val,τ z) := by
    have hr := hRead z (heO hz)
    refine ⟨hArclength z hz,hr.1,(heRead z hz).1,hr.2.2.2,?_⟩
    rw [hBoundary z hz]
    exact hr.2.1.symm
  refine ⟨e,τ,hxe,(fun _ hz => hOZ (heO hz)),hAtX,hτx,he,heInv,hValues,?_⟩
  run_tac liftM (recordBoundary "SAME_B1285_TIME_BRANCH_AND_B1289_ARCLENGTH_INVERSE")
  obtain ⟨hΩ,hP,hArclengthMetric⟩ :=
    OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric.the_actual_arclength_cover_pulls_back_the_patched_end_metric_to_the_euclidean_metric
      Kb ν hν base c R hR
  intro z hz v w
  let q : Z := ⟨z,hOZ (heO hz)⟩
  let sb (r : V) := mfderiv 𝓘(ℝ,V) (𝓡 3) b z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm r)
  let st (r : V) := fderiv ℝ height z r
  let ep := ((b z).val,τ z)
  let inc : B → UnitS3 := Subtype.val
  let native (r : V) : TangentSpace Completion.ambientEndModel ep :=
    (mfderiv (𝓡 3) (𝓡 3) inc (b z) (sb r),st r)
  have hNative (r : V) :
      (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em ep (native r)) =
        (show V4 from ASDGeometry.uniformizingDerivative G ν C.chart z r) := by
    obtain ⟨hp,hd⟩ := (hD z (heO hz) r).2.2
    exact (cast_is_same_vector hp _).symm.trans hd
  have hEnd := actual_product_at_cover G S.metricData hGeom.metric.2.2 C.chart q side
    (b z) (τ z) (hRead z (heO hz)).1 (hRead z (heO hz)).2.1
    v w (sb v) (sb w) (st v) (st w) (hNative v) (hNative w)
  let D := fderiv ℝ (fun r : V => e r) z
  let l := fun r : V => sp (e r)
  let y₀ := l z
  have heAt : HasFDerivAt (fun r : V => e r) D z :=
    ((he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt l (spatialPart.comp D) z :=
    spatialPart.hasFDerivAt.comp z heAt
  have hy₀ : y₀ ∈ Ω := hArclength z hz
  have hpAt : MDifferentiableAt 𝓘(ℝ,W) (𝓡 3) p y₀ :=
    (hP.contMDiffAt (hΩ.mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hGerm : p ∘ l =ᶠ[𝓝 z] b := by
    filter_upwards [e.open_source.mem_nhds hz] with r hr
    exact hBoundary r hr
  let dp (r : W) := mfderiv 𝓘(ℝ,W) (𝓡 3) p y₀
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm r)
  have hSb (r : V) : (show V3 from sb r) = (show V3 from dp (spatialPart (D r))) :=
    boundary_derivative_of_spatial_branch hL p b hpAt hGerm r
  have hSpace :
      patchedConeInner Kb (ν : ℝ) (b z) (sb v) (sb w) =
        inner ℝ (spatialPart (D v)) (spatialPart (D w)) := by
    calc
      _ = patchedConeInner Kb (ν : ℝ) (b z) (dp (spatialPart (D v))) (dp (spatialPart (D w))) :=
        congrArg₂ (fun (u v : V3) => patchedConeInner Kb (ν : ℝ) (b z) u v) (hSb v) (hSb w)
      _ = patchedConeInner Kb (ν : ℝ) (p y₀) (dp (spatialPart (D v))) (dp (spatialPart (D w))) :=
        congrArg (fun y : B =>
          patchedConeInner Kb (ν : ℝ) y (dp (spatialPart (D v))) (dp (spatialPart (D w))))
          (hBoundary z hz).symm
      _ = _ := hArclengthMetric y₀ hy₀ (spatialPart (D v)) (spatialPart (D w))
  have hTime (r : V) : (D r).ofLp 0 = st r := (heD z hz r).1
  calc
    m z v w = S.metricData.metric.tensor (pc q)
        (ASDAdjoint.coverTangent ν C.chart q v) (ASDAdjoint.coverTangent ν C.chart q w) :=
      hMetric q v w
    _ = patchedConeInner Kb (ν : ℝ) (b z) (sb v) (sb w) + st v * st w := hEnd
    _ = inner ℝ (spatialPart (D v)) (spatialPart (D w)) + (D v).ofLp 0 * (D w).ofLp 0 :=
      congrArg₂ (· + ·) hSpace (congrArg₂ (· * ·) (hTime v).symm (hTime w).symm)
    _ = _ := (inner_split_time_first (D v) (D w)).symm

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_real_time_first_arclength_branch_pulls_back_the_same_full_cover_metric

end KnotHolonomy.ProofExecution20261113.OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry
