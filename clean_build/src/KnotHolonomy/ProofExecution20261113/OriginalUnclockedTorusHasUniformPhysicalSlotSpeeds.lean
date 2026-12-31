import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

noncomputable section
open Set Filter Function Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open PhysicalTangentMetric
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 19000000
set_option maxRecDepth 14000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnclockedTorusHasUniformPhysicalSlotSpeeds

universe u

private abbrev X := ℝ × (ℝ × ℂ)
private abbrev Y := ℝ × ℂ
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

private def timeLift (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t,ht⟩ else ⟨2,by change (0 : ℝ) < 2; norm_num⟩

private theorem timeLift_hasMFDerivAt {t : ℝ} (ht : 0 < t) :
    HasMFDerivAt IR IR timeLift t (ContinuousLinearMap.id ℝ ℝ) := by
  have he : ((Subtype.val : Completion.PositiveTime → ℝ) ∘ timeLift) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact congrArg Subtype.val (dite_eq_left hr)
  have hs : ContMDiffAt IR IR ∞ timeLift t :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen _ _).mp
      (contMDiffAt_id.congr_of_eventuallyEq he)
  refine ⟨hs.continuousAt, ?_⟩
  have hcharts : writtenInExtChartAt IR IR t timeLift =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hr' : (timeLift r).val = r := congrArg Subtype.val (dite_eq_left hr)
    simpa [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.extend] using hr'
  exact ((hasFDerivAt_id (𝕜 := ℝ) t).congr_of_eventuallyEq hcharts).hasFDerivWithinAt

private def spaceProjection : X →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))

private def timeProjection : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))

private abbrev cylinderParameter {K : Representative} {e : Bool}
    (q : Y → EndBase K e) (x : X) : EndBase K e × Completion.PositiveTime :=
  (q (spaceProjection x),timeLift (timeProjection x))

private theorem cylinderParameter_differential {K : Representative} {e : Bool}
    (q : Y → EndBase K e) (x v : X)
    (hq : MDifferentiableAt IY (𝓡 3) q (spaceProjection x)) (ht : 0 < x.2.1) :
    MDifferentiableAt IX Completion.ambientEndModel (cylinderParameter q) x ∧
    mfderiv IX Completion.ambientEndModel (cylinderParameter q) x v =
      (mfderiv IY (𝓡 3) q (spaceProjection x) (spaceProjection v),timeProjection v) := by
  have hP : MDifferentiableAt IX IY spaceProjection x :=
    spaceProjection.differentiable.differentiableAt.mdifferentiableAt
  have hT : MDifferentiableAt IX IR timeProjection x :=
    timeProjection.differentiable.differentiableAt.mdifferentiableAt
  have hLift := timeLift_hasMFDerivAt (t := timeProjection x) ht
  have hFirst := hq.comp x hP
  have hSecond := hLift.mdifferentiableAt.comp x hT
  refine ⟨hFirst.prodMk hSecond, ?_⟩
  have hProd := DFunLike.congr_fun (mfderiv_prodMk hFirst hSecond) v
  change mfderiv IX Completion.ambientEndModel (cylinderParameter q) x v =
    (mfderiv IX (𝓡 3) (q ∘ spaceProjection) x v,
      mfderiv IX IR (timeLift ∘ timeProjection) x v) at hProd
  have hDP : mfderiv IX IY spaceProjection x = spaceProjection := by
    rw [mfderiv_eq_fderiv]
    exact spaceProjection.fderiv
  have hDT : mfderiv IX IR timeProjection x = timeProjection := by
    rw [mfderiv_eq_fderiv]
    exact timeProjection.fderiv
  refine hProd.trans (Prod.ext ?_ ?_)
  · change mfderiv IX (𝓡 3) (q ∘ spaceProjection) x v =
      mfderiv IY (𝓡 3) q (spaceProjection x) (spaceProjection v)
    rw [mfderiv_comp_apply x hq hP, hDP]
    rfl
  · change mfderiv IX IR (timeLift ∘ timeProjection) x v = timeProjection v
    have hDL : mfderiv IR IR timeLift (timeProjection x) = ContinuousLinearMap.id ℝ ℝ :=
      hLift.mfderiv
    rw [mfderiv_comp_apply x hLift.mdifferentiableAt hT, hDT, hDL]
    rfl

private theorem nativeSpeed_square_at_time_two
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions) (hν : (ν : ℝ) ≠ 0)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let E := fun x : X => fun v : X => S.metricData.metric.tensor (Q x)
      (mfderiv IX (𝓡 4) Q x v) (mfderiv IX (𝓡 4) Q x v)
    ∀ x : X, 1 < x.2.1 → ‖x.2.2‖ ≤ 1 → ∀ v : X, E x v = E (x.1,2,x.2.2) v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro Q E
  obtain ⟨off,hBoundary,hF,hDF,_⟩ :=
    the_original_end_self_dual_field_has_its_actual_smooth_cylinder_profile S hS hν e
  let Z := EndBase K e
  let F : Z × Completion.PositiveTime → NativeP S := fun p =>
    ASDGeometry.endPoint S.completion e (p.1.val,p.2) (off p)
  let q : Y → Z := G.tori.q i
  let L : X → Z × Completion.PositiveTime := cylinderParameter q
  let inc : Z → UnitS3 := Subtype.val
  let U (b w : Y) : Model 3 :=
    mfderiv (𝓡 3) (𝓡 3) inc (q b) (mfderiv IY (𝓡 3) q b w)
  have hQF (x : X) (ht : 1 < x.2.1) : Q x = F (L x) := by
    apply Subtype.ext
    rw [show (Q x).val = canonicalEndPoint (disk := d) e
      (endTimeCylinder K e (x.2.1, G.tori.q i (x.1,x.2.2))) from hc.1 _]
    have hClock : timeLift (timeProjection x) = ⟨x.2.1,zero_lt_one.trans ht⟩ := by
      change timeLift x.2.1 = _
      exact dite_eq_left (zero_lt_one.trans ht)
    simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left ht, F, L, cylinderParameter,
      ASDGeometry.endPoint, hClock]
    rfl
  have hRead (x v : X) (ht : 1 < x.2.1) (hz : ‖x.2.2‖ ≤ 1) :
      E x v = v.2.1 * v.2.1 + KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (q (spaceProjection x))
        (U (spaceProjection x) (spaceProjection v)) (U (spaceProjection x) (spaceProjection v)) := by
    have hh : Q =ᶠ[𝓝 x] F ∘ L := by
      filter_upwards [timeProjection.continuous.continuousAt.eventually_mem (Ioi_mem_nhds ht)] with y hy
      exact hQF y hy
    have hq : MDifferentiableAt IY (𝓡 3) q (spaceProjection x) :=
      (G.tori.smooth_at i x.1 x.2.2 hz).mdifferentiableAt (by simp)
    obtain ⟨hL,hL'⟩ := cylinderParameter_differential q x v hq (zero_lt_one.trans ht)
    have hF' : MDifferentiableAt Completion.ambientEndModel (𝓡 4) F (L x) :=
      (hF (L x)).mdifferentiableAt (by simp)
    have hDA := hh.mfderiv_eq (I := IX) (I' := 𝓡 4)
    have hChain := (DFunLike.congr_fun hDA v).trans (mfderiv_comp_apply x hF' hL v)
    change mfderiv IX (𝓡 4) Q x v =
      mfderiv Completion.ambientEndModel (𝓡 4) F (L x)
        (mfderiv IX Completion.ambientEndModel L x v) at hChain
    let p : UnitS3 × Completion.PositiveTime := ((L x).1.val,(L x).2)
    let w : TangentSpace Completion.ambientEndModel p :=
      (U (spaceProjection x) (spaceProjection v), v.2.1)
    have hVector : mfderiv IX (𝓡 4) Q x v =
        ASDGeometry.endVector S.completion e p (off (L x)) w := by
      rw [hChain, hL']
      exact hDF (L x) _
    have hp : 1 < p.2.val := by
      change 1 < (timeLift x.2.1).val
      simpa only [timeLift, dite_eq_left (zero_lt_one.trans ht)] using ht
    have hb : ASDGeometry.endBoundaryPoint S.completion e p (off (L x)) =
        q (spaceProjection x) := hBoundary (L x)
    change S.metricData.metric.tensor (Q x)
      (mfderiv IX (𝓡 4) Q x v) (mfderiv IX (𝓡 4) Q x v) = _
    rw [hVector, hQF x ht]
    change S.metricData.metric.tensor (ASDGeometry.endPoint S.completion e p (off (L x)))
      (ASDGeometry.endVector S.completion e p (off (L x)) w)
      (ASDGeometry.endVector S.completion e p (off (L x)) w) = _
    rw [same_original_end_metric_is_the_actual_product_metric S hS e p hp (off (L x)) w w, hb]
  intro x hx hz v
  have hx₂ : 1 < ((x.1,2,x.2.2) : X).2.1 := by norm_num
  exact (hRead x v hx hz).trans (hRead (x.1,2,x.2.2) v hx₂ hz).symm

/-- The physical squared speed is unchanged by translating outward with the
spatial torus coordinates fixed. One reference section therefore controls
the actual native differential, in every tangent direction, on all far slabs. -/
theorem the_same_unclocked_end_torus_has_a_uniform_native_velocity_bound :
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
    ∃ B : ℝ, 1 ≤ B ∧
        ∀ x : ℝ × (ℝ × ℂ), x.1 ∈ Icc (-1 : ℝ) 1 → 2 ≤ x.2.1 →
          ‖x.2.2‖ ≤ 1 → ∀ v : ℝ × (ℝ × ℂ),
          ‖((PhysicalTangent.toNative S.metricData.metric (Q x)).symm
              (mfderiv 𝓘(ℝ,ℝ × (ℝ × ℂ)) (𝓡 4) Q x v))‖ ≤ B * ‖v‖ := by
  intro K d ν omega S hS hν
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i Q
  obtain ⟨hQ,hSlab⟩ := the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound
    S hS hν e c hc G i
  obtain ⟨B,hB,hVel⟩ := hSlab 2 2 (by norm_num)
  refine ⟨hQ,B,hB,?_⟩
  intro x ha ht hz v
  let x₂ : X := (x.1,2,x.2.2)
  have h2 : x₂.2.1 ∈ Icc (2 : ℝ) 2 := ⟨le_rfl,le_rfl⟩
  have h1 : 1 < x.2.1 := (by norm_num : (1 : ℝ) < 2).trans_le ht
  have hE := nativeSpeed_square_at_time_two S hS hν e c hc G i x h1 hz v
  let f (x : X) := ‖(PhysicalTangent.toNative S.metricData.metric (Q x)).symm
    (mfderiv IX (𝓡 4) Q x v)‖
  have hSq : f x ^ 2 = f x₂ ^ 2 := by
    dsimp only [f]
    rw [PhysicalTangent.norm_sq_eq_g, PhysicalTangent.norm_sq_eq_g]
    exact hE
  change f x ≤ B * ‖v‖
  exact (le_of_sq_le_sq hSq.le (norm_nonneg _)).trans (hVel x₂ ha h2 hz v)

end KnotHolonomy.ProofExecution20261113.OriginalUnclockedTorusHasUniformPhysicalSlotSpeeds
