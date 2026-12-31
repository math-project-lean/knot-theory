import Pro002Resume.OriginalEndProductChartPacket
import Pro002Resume.OriginalNativeIndexedParallelKoszul
import Pro002Resume.OriginalEndInverseVectorTransport

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndSmoothChartFields
open Pro002Resume.OriginalEndProductChartPacket
open Pro002Resume.OriginalNativeIndexedParallelKoszul
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private spatialChart coordinate_inverse_differentials
  pullback_constant_coordinates_commute metric_time_direction_derivative_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
open private same_spatial_end_metric end_vector_pair_with_time from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

namespace Pro002V004.OriginalEndGivenPacketTimeParallel
universe u

private theorem same_chart_pullback_is_its_actual_inverse_derivative
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (A : OpenPartialHomeomorph P EC)
    (hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ A A.source)
    (hInv : ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ A.symm A.target)
    (p : P) (hp : p ∈ A.source) (v : EC) :
    VectorField.mpullback (𝓡 4) 𝓘(ℝ,EC) A (fun _ => v) p =
      chartNativeField A v p := by
  have h := coordinate_inverse_differentials A hA hInv p hp
  rw [VectorField.mpullback_apply]
  exact congrArg (fun L : EC →L[ℝ] Model 4 => L v)
    (ContinuousLinearMap.inverse_eq h.1 h.2)

/-- A given original chart packet and the original product metric supply
parallel actual time in both orders, with its joint literal endVector germ.
The computation is separated from the Raw packet-existence theorem; it
uses no collar return, preferred frame, or source-domain premise. -/
theorem given_original_product_packet_has_its_actual_parallel_time
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hMetricData : ASDGeometry.MetricConditions G ν D)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime)
    (C : ActualProductChartPacket G side z₀ tm)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold G
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let q := actualEndSlice G side tm y
  ∃ (U : Set P) (Y : EC → CovariantSobolev.VectorField (n := 4) (M := P)),
    IsOpen U ∧ q ∈ U ∧
    (∀ v, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,Y v p⟩ : TangentBundle (𝓡 4) P)) U) ∧
    Surjective (fun v => Y v q) ∧
    (∀ᶠ w : B × ↥Completion.PositiveTime in 𝓝 (y,tm),
      Y (0,1) (actualEndMap G side w) =
        ASDGeometry.endVector G side (w.1.val,w.2)
          (actual_boundary_cylinder_is_off_surface G side w) (0,1)) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula D.metric
      (Y (0,1)) (Y v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula D.metric
      (Y v) (Y (0,1)) q = 0) ∧
    Y = (fun v => chartNativeField C.chart v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold G
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let q := actualEndSlice G side tm y
  let sp := spatialChart Kb z₀
  let pc := boundaryProductChart (K := K) side z₀ tm
  let tangent := fun (r v : EC) =>
    (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3) sp.symm r.1 v.1,v.2)
  let A := C.chart
  have hq := (C.slice y).1
  have hA := C.chart_smooth
  have hInv := C.inverse_smooth
  let hDom := C.domain
  have hRead := C.inverse_read
  have hSmooth := packet_native_fields_smooth G side z₀ tm C
  have hFields := packet_native_field_read G side z₀ tm C
  have hTime := packet_native_time_read G side z₀ tm C
  let Y := fun v : EC => chartNativeField A v
  let Z := fun v : EC => VectorField.mpullback (𝓡 4) 𝓘(ℝ,EC) A (fun _ => v)
  have hZY (v : EC) (p : P) (hp : p ∈ A.source) : Z v p = Y v p :=
    same_chart_pullback_is_its_actual_inverse_derivative A hA hInv p hp v
  have hYGerm (v : EC) : Y v =ᶠ[𝓝 q] Z v := by
    filter_upwards [A.open_source.mem_nhds hq] with p hp
    exact (hZY v p hp).symm
  have hZRead (r : EC) (hr : r ∈ A.target) (v : EC) :
      Z v (A.symm r) = ASDGeometry.endVector G side (pc.symm r)
        (hDom r hr).2 (tangent r v) :=
    (hZY v (A.symm r) (A.map_target hr)).trans (hFields r hr v)
  have hZTime (r : EC) (hr : r ∈ A.target) :
      Z (0,1) (A.symm r) = ASDGeometry.endVector G side (pc.symm r)
        (hDom r hr).2 (0,1) :=
    (hZY (0,1) (A.symm r) (A.map_target hr)).trans (hTime r hr)
  have hZSmooth (v : EC) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Z v p⟩ : TangentBundle (𝓡 4) P)) q := by
    have hYS := (hSmooth v q hq).contMDiffAt (A.open_source.mem_nhds hq)
    have he : (fun p => (⟨p,Z v p⟩ : TangentBundle (𝓡 4) P)) =ᶠ[𝓝 q]
        (fun p => (⟨p,Y v p⟩ : TangentBundle (𝓡 4) P)) := by
      filter_upwards [A.open_source.mem_nhds hq] with p hp
      exact congrArg (fun z : TangentSpace (𝓡 4) p =>
        (⟨p,z⟩ : TangentBundle (𝓡 4) P)) (hZY v p hp)
    exact (hYS.congr_of_eventuallyEq he).mdifferentiableAt (by simp)
  have hZSpan : Surjective (fun v => Z v q) := by
    intro w
    refine ⟨mfderiv (𝓡 4) 𝓘(ℝ,EC) A q w,?_⟩
    have h := (coordinate_inverse_differentials A hA hInv q hq).2
    have hYValue : Y (mfderiv (𝓡 4) 𝓘(ℝ,EC) A q w) q = w :=
      congrArg (fun L : Model 4 →L[ℝ] Model 4 => L w) h
    exact (hZY _ q hq).trans hYValue
  have hCommute (v w : EC) : VectorField.mlieBracket (𝓡 4) (Z v) (Z w) q = 0 :=
    pullback_constant_coordinates_commute A q
      ((hA q hq).contMDiffAt (A.open_source.mem_nhds hq)) v w
  have hPair (v : EC) :
      (fun p => D.metric.tensor p (Z v p) (Z (0,1) p)) =ᶠ[𝓝 q]
        (fun _ => v.2) := by
    filter_upwards [A.open_source.mem_nhds hq] with p hp
    let r := A p
    have hr : r ∈ A.target := A.map_source hp
    have hpr : A.symm r = p := A.left_inv hp
    rw [← hpr,hZRead r hr v,hZTime r hr,hRead r hr]
    exact end_vector_pair_with_time G D ν hMetricData side
      (pc.symm r) (hDom r hr).1 (hDom r hr).2 (tangent r v)
  have hMetric (v w : EC) :
      mvfderiv (𝓡 4) (fun p => D.metric.tensor p (Z v p) (Z w p))
        q (Z (0,1) q) = 0 := by
    let x : EC := A q
    have hx : x ∈ A.target := A.map_source hq
    let m : P → ℝ := fun p => D.metric.tensor p (Z v p) (Z w p)
    have hModel (r : EC) (hr : r ∈ A.target) :
        m (A.symm r) = D.metric.tensor
          (ASDGeometry.endPoint G side (pc.symm r) (hDom r hr).2)
          (ASDGeometry.endVector G side (pc.symm r) (hDom r hr).2 (tangent r v))
          (ASDGeometry.endVector G side (pc.symm r) (hDom r hr).2 (tangent r w)) := by
      dsimp only [m]
      rw [hZRead r hr v,hZRead r hr w,hRead r hr]
    have hPath : Tendsto (fun s : ℝ => (x.1,x.2+s)) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using
        ((continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)) :
          ContinuousAt (fun s : ℝ => (x.1,x.2+s)) 0).tendsto
    have hLine : (fun s : ℝ => m (A.symm (x.1,x.2+s))) =ᶠ[𝓝 0]
        (fun _ => m (A.symm x)) := by
      filter_upwards [hPath.eventually (A.open_target.mem_nhds hx)] with s hs
      rw [hModel (x.1,x.2+s) hs,hModel x hx]
      exact same_spatial_end_metric G D ν hMetricData side
        (pc.symm (x.1,x.2+s)) (pc.symm x) rfl
        (hDom (x.1,x.2+s) hs).1 (hDom x hx).1
        (hDom (x.1,x.2+s) hs).2 (hDom x hx).2 (tangent x v) (tangent x w)
    have hInvAt := ((hInv x hx).contMDiffAt
      (A.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    have hz := metric_time_direction_derivative_zero A.symm x m hInvAt hLine
    have hTimeq : Z (0,1) q = mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm x (0,1) :=
      hZY (0,1) q hq
    rw [hTimeq]
    have hPoint :
        mvfderiv (𝓡 4) m (A.symm x)
            (mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm x (0,1)) =
          mvfderiv (𝓡 4) m q
            (mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm x (0,1)) :=
      congrArg (fun p : P => mvfderiv (𝓡 4) m p
        (mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm x (0,1))) (A.left_inv hq)
    exact hPoint.symm.trans hz
  have hLC := same_native_connection_has_parallel_vector_from_indexed_metric_germs
    (0,1) (fun v : EC => v.2) D.metric q Z hZSmooth hZSpan hCommute hPair hMetric
  have hYSpan : Surjective (fun v => Y v q) := by
    intro w
    obtain ⟨v,hv⟩ := hZSpan w
    exact ⟨v,(hZY v q hq).symm.trans hv⟩
  obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates
    G side (y.val,tm)
  have hJointTime : ∀ᶠ w : B × ↥Completion.PositiveTime in 𝓝 (y,tm),
      Y (0,1) (actualEndMap G side w) =
        ASDGeometry.endVector G side (w.1.val,w.2)
          (actual_boundary_cylinder_is_off_surface G side w) (0,1) := by
    have hcMap : ContinuousAt (actualEndMap G side) (y,tm) :=
      (actualEndMap_smooth G side).continuous.continuousAt
    have hm : ∀ᶠ w : B × ↥Completion.PositiveTime in 𝓝 (y,tm),
        actualEndMap G side w ∈ A.source :=
      hcMap.tendsto.eventually (A.open_source.mem_nhds hq)
    filter_upwards [hm] with w hw
    let r := A (actualEndMap G side w)
    have hr : r ∈ A.target := A.map_source hw
    have hpr : A.symm r = actualEndMap G side w := A.left_inv hw
    have hPoints : pc.symm r = (w.1.val,w.2) := by
      have hp := (hRead r hr).symm.trans hpr
      exact (hτ (pc.symm r) (hDom r hr).2).1.symm.trans
        ((congrArg τ hp).trans
          (hτ (w.1.val,w.2) (actual_boundary_cylinder_is_off_surface G side w)).1)
    rw [← hpr]
    have h := hTime r hr
    have move_time_value
        (p p' : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (he : p = p')
        (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
          Set.range (Completion.surfaceMap disk))
        (hp' : ASDGeometry.openEndMap (K := K) (d := disk) side p' ∉
          Set.range (Completion.surfaceMap disk)) :
        ASDGeometry.endVector G side p hp (0,1) =
          ASDGeometry.endVector G side p' hp' (0,1) := by
      subst p'
      rfl
    exact h.trans (move_time_value _ _ hPoints (hDom r hr).2
      (actual_boundary_cylinder_is_off_surface G side w))
  refine ⟨A.source,Y,A.open_source,hq,hSmooth,hYSpan,hJointTime,?_,?_,rfl⟩
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs G D.metric q
      (Y v) (Z v) (Y (0,1)) (Z (0,1)) (hYGerm v) (hYGerm (0,1))).trans (hLC.1 v)
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs G D.metric q
      (Y (0,1)) (Z (0,1)) (Y v) (Z v) (hYGerm (0,1)) (hYGerm v)).trans (hLC.2 v)

end Pro002V004.OriginalEndGivenPacketTimeParallel
