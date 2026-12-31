import Pro002V004.OriginalEndPhysicalForward

/- V004 draft unit: OriginalEndFixedSpatialTimeGerms -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndSmoothChartFields
open Pro002Resume.OriginalEndProductChartPacket
open Pro002V004.OriginalEndGlobalProductGerms
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private spatialChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalEndFixedSpatialTimeGerms
universe u

/-- Along a fixed original boundary point, every coordinate vector of the
same product packet has a constant spatial and temporal input to endVector.
This is a germ on the actual positive-time line, with the actual end map.
It is the geometric ingredient needed before differentiating all four
native rank-one coefficients in time. -/
theorem given_original_product_packet_keeps_its_spatial_vectors_fixed_in_time
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (z₀ : Circle)
    (tm : ↥Completion.PositiveTime)
    (C : ActualProductChartPacket G side z₀ tm)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) (v : EC) :
    letI := G.ambientCharts
    let x := C.chart (actualEndSlice G side tm y)
    let w := (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3)
      (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).symm x.1 v.1,v.2)
    ∀ᶠ t : ↥Completion.PositiveTime in 𝓝 tm,
      chartNativeField C.chart v (actualEndSlice G side t y) =
        ASDGeometry.endVector G side (y.val,t)
          (actual_boundary_cylinder_is_off_surface G side (y,t)) w := by
  letI := G.ambientCharts
  intro x w
  let pc := boundaryProductChart (K := K) side z₀ tm
  have hq := (C.slice y).1
  have hx : x ∈ C.chart.target := C.chart.map_source hq
  have hxt : x.2 = tm.val := congrArg Prod.snd (C.slice y).2
  have hInv : C.chart.symm x = actualEndSlice G side tm y := C.chart.left_inv hq
  obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates
    G side (y.val,tm)
  have hP₀ : pc.symm x = (y.val,tm) := by
    have he := (C.inverse_read x hx).symm.trans hInv
    exact (hτ (pc.symm x) (C.domain x hx).2).1.symm.trans
      ((congrArg τ he).trans
        (hτ (y.val,tm) (actual_boundary_cylinder_is_off_surface G side (y,tm))).1)
  have hP (t : ↥Completion.PositiveTime) : pc.symm (x.1,t.val) = (y.val,t) := by
    apply Prod.ext
    · change (pc.symm x).1 = y.val
      exact congrArg Prod.fst hP₀
    · change (Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe
        ⟨tm⟩).symm t.val = t
      exact (Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe
        ⟨tm⟩).left_inv (Set.mem_univ t)
  have hPath : Tendsto (fun t : ↥Completion.PositiveTime => (x.1,t.val))
      (𝓝 tm) (𝓝 x) := by
    have h : Tendsto (fun t : ↥Completion.PositiveTime => (x.1,t.val))
        (𝓝 tm) (𝓝 (x.1,tm.val)) :=
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt).tendsto
    simpa only [← hxt,Prod.eta] using h
  have hMove
      (p p' : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
      (he : p = p')
      (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
        Set.range (Completion.surfaceMap disk))
      (hp' : ASDGeometry.openEndMap (K := K) (d := disk) side p' ∉
        Set.range (Completion.surfaceMap disk)) :
      ASDGeometry.endPoint G side p hp = ASDGeometry.endPoint G side p' hp' ∧
        ASDGeometry.endVector G side p hp w = ASDGeometry.endVector G side p' hp' w := by
    subst p'
    exact ⟨rfl,rfl⟩
  filter_upwards [hPath.eventually (C.chart.open_target.mem_nhds hx)] with t ht
  have hSame := hMove _ _ (hP t) (C.domain (x.1,t.val) ht).2
    (actual_boundary_cylinder_is_off_surface G side (y,t))
  have hPoint : C.chart.symm (x.1,t.val) = actualEndSlice G side t y :=
    (C.inverse_read (x.1,t.val) ht).trans hSame.1
  have hRead := packet_native_field_read G side z₀ tm C (x.1,t.val) ht v
  rw [hPoint] at hRead
  exact hRead.trans hSame.2

/-- Every one of the actual four end directions has a globally smooth
native germ that keeps the same vector along the actual time line. Its
covariant time derivative is zero by the unchanged product metric. -/
theorem original_actual_end_directions_have_global_time_parallel_germs
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) (i : Fin 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    let q := actualEndSlice S.completion side tm y
    ∃ X Y : CovariantSobolev.VectorField (n := 4) (M := P),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) P)) ∧
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) P)) ∧
      X q = ASDGeometry.endVector S.completion side (y.val,tm)
        (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1) ∧
      (∀ᶠ t : ↥Completion.PositiveTime in 𝓝 tm,
        Y (actualEndSlice S.completion side t y) =
          ASDGeometry.endVector S.completion side (y.val,t)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,t))
            (Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
              side (ν : ℝ) z₀ (y,t) i)) ∧
      CovariantSobolev.leviCivitaFormula S.metricData.metric Y X q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  let q := actualEndSlice S.completion side tm y
  intro _P _q
  obtain ⟨C⟩ := Pro002Resume.OriginalEndRawChartPacket.original_Raw_supplies_its_actual_product_chart_packet
    S hGeom side z₀ tm ht y
  obtain ⟨F,hSmooth,hGerm,hSpan,_hLC,hLC⟩ :=
    given_original_product_packet_has_global_native_coordinate_test_germs
      S.completion ν S.metricData hGeom.metric side z₀ tm C y
  let w := Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
    side (ν : ℝ) z₀ (y,tm) i
  obtain ⟨v,hv⟩ := hSpan (ASDGeometry.endVector S.completion side (y.val,tm)
    (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) w)
  have hCurve : Tendsto (fun t => actualEndSlice S.completion side t y) (𝓝 tm) (𝓝 q) :=
    ((actualEndMap_smooth S.completion side).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto
  have hFGerm (a : EC) :
      (fun t => F a (actualEndSlice S.completion side t y)) =ᶠ[𝓝 tm]
        (fun t => chartNativeField C.chart a (actualEndSlice S.completion side t y)) :=
    hCurve.eventually (hGerm a)
  have hFixed (a : EC) :=
    given_original_product_packet_keeps_its_spatial_vectors_fixed_in_time
      S.completion side z₀ tm C y a
  have hTime : F (0,1) q = ASDGeometry.endVector S.completion side (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1) := by
    have he := (hFGerm (0,1)).self_of_nhds.trans (hFixed (0,1)).self_of_nhds
    simpa only [Prod.fst,Prod.snd,map_zero] using he
  let cv := (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3)
    (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).symm
      (C.chart q).1 v.1,v.2)
  have hFv : F v q = ASDGeometry.endVector S.completion side (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) cv :=
    (hFGerm v).self_of_nhds.trans (hFixed v).self_of_nhds
  obtain ⟨E,hE⟩ := original_actual_endVector_is_continuous_linear_equivalence
    S.completion side (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
  have hSame : cv = w := E.injective
    ((hE cv).trans ((hFv.symm.trans hv).trans (hE w).symm))
  refine ⟨F (0,1),F v,hSmooth (0,1),hSmooth v,hTime,?_,hLC v⟩
  filter_upwards [hFGerm v,hFixed v] with t htF htFixed
  have he : F v (actualEndSlice S.completion side t y) =
      ASDGeometry.endVector S.completion side (y.val,t)
        (actual_boundary_cylinder_is_off_surface S.completion side (y,t)) cv :=
    htF.trans htFixed
  rw [hSame] at he
  exact he

end Pro002V004.OriginalEndFixedSpatialTimeGerms

end -- noncomputable section for OriginalEndFixedSpatialTimeGerms

