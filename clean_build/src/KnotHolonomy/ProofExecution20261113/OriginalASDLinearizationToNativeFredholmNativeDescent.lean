import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverApproximation

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/



section ActualNativeTensorReturn

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

def actualOriginalCoverNativeFrameEquiv
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (LinearEquiv.ofBijective
    (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actual_raw_cover_tangent_bijective S hGeom s z)).toContinuousLinearEquiv

def actualOriginalCoverTensorReturnAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContinuousMultilinearMap ℝ
      (fun _ : Fin p => TangentSpace (𝓡 4) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))
      (ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ((S.atlas.charts s).fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap (T.compContinuousLinearMap
      (fun _ : Fin p => (actualOriginalCoverNativeFrameEquiv S hGeom s z).symm.toContinuousLinearMap))

theorem actual_original_cover_tensor_return_read
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (v : Fin p → Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (S.atlas.charts s).fiberIsometry z
      (actualOriginalCoverTensorReturnAt S hGeom s z p T
        (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j))) = T v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  change (S.atlas.charts s).fiberIsometry z
    (((S.atlas.charts s).fiberIsometry z).symm
      (T (fun j => e.symm (e (v j))))) = T v
  simp only [e.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_TENSOR_POINTWISE_RETURN_READ_END"
#print axioms actual_original_cover_tensor_return_read



theorem actual_original_cover_tensor_return_original_lift
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    actualOriginalCoverTensorReturnAt S hGeom s z p
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val) =
    T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  apply ContinuousMultilinearMap.ext
  intro w
  let v := fun j : Fin p => e.symm (w j)
  have hw : (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)) = w := by
    funext j
    change e (e.symm (w j)) = w j
    exact e.apply_symm_apply (w j)
  have hl := original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p T hT z v
  change ((S.atlas.charts s).fiberIsometry z).symm
    (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val v) = _
  rw [hl,hw]
  exact ((S.atlas.charts s).fiberIsometry z).symm_apply_apply _

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_TENSOR_RETURN_IS_ORIGINAL_VALUE_END"
#print axioms actual_original_cover_tensor_return_original_lift



theorem actual_original_normal_uniformizing_deck_value
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G n C.chart) :
    ASDGeometry.normalUniformizingCoordinates n (ASDAdjoint.deckCoordinates n k z) =
      ASDGeometry.normalUniformizingCoordinates n z := by
  exact C.chart.chart.injOn (C.deck_source k z hz) hz (C.deck_base k z hz)

theorem actual_original_deck_normal_zero_iff
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDAdjoint.deckCoordinates n k z) = 0 ↔ ASDGeometry.normalProjection z = 0 := by
  let g : actualOriginalFiniteDeckGroup E C :=
    ⟨actualOriginalJointDeckAction E C (Multiplicative.ofAdd k),actual_original_integer_deck_in_finite_group E C k⟩
  have he := actual_original_finite_deck_normal_zero_iff E C g z
  change ASDGeometry.normalProjection (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) z) = 0 ↔ _ at he
  simpa only [actual_normal_deck_rotation_original] using he

theorem actual_original_normal_uniformizing_fderiv_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) (z : Model 4)
    (hzU : z ∈ ASDGeometry.uniformizingSource G n C.chart)
    (hzN : ASDGeometry.normalProjection z ≠ 0) (v : Model 4) :
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) (ASDAdjoint.deckCoordinates n k z)
      (fderiv ℝ (ASDAdjoint.deckCoordinates n k) z v) =
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v := by
  have hDN : ASDGeometry.normalProjection (ASDAdjoint.deckCoordinates n k z) ≠ 0 :=
    fun h => hzN ((actual_original_deck_normal_zero_iff E C k z).mp h)
  have hchain := ((ASDGeometry.normalUniformizingCoordinates_contDiffAt n hDN).differentiableAt (by simp)).hasFDerivAt.comp z
    (actual_original_deck_coordinates_hasFDerivAt n k z)
  have heq : ASDGeometry.normalUniformizingCoordinates n =ᶠ[𝓝 z]
      (ASDGeometry.normalUniformizingCoordinates n ∘ ASDAdjoint.deckCoordinates n k) := by
    filter_upwards [(ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds hzU] with y hy
    exact (actual_original_normal_uniformizing_deck_value E C k y hy).symm
  have hd := (hchain.congr_of_eventuallyEq heq).fderiv
  have hv := congrArg (fun L => L v) hd
  change fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v =
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) (ASDAdjoint.deckCoordinates n k z)
      (actualNormalDeckRotation (ASDAdjoint.deckCircle n k) v) at hv
  rw [(actual_original_deck_coordinates_hasFDerivAt n k z).fderiv]
  exact hv.symm

theorem actual_native_tangent_transport_value
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (q r : ASDGeometry.Complement G) (h : q = r) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q, (h ▸ v : TangentSpace (𝓡 4) r) = v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  cases h
  intro v
  rfl



theorem actual_normal_chart_vector_congr
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (x y : Model 4) (hx : x ∈ C.chart.source) (hy : y ∈ C.chart.source)
      (hxN : ¬ (x 2 = 0 ∧ x 3 = 0)) (hyN : ¬ (y 2 = 0 ∧ y 3 = 0))
      (_h : x = y) (v : Model 4),
      ASDGeometry.normalChartVector G C x hx hxN v = ASDGeometry.normalChartVector G C y hy hyN v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro x y hx hy hxN hyN h v
  cases h
  rfl

theorem actual_original_cover_tangent_deck_transport
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := G) n C.chart)
      (_hw : w.val = ASDAdjoint.deckCoordinates n k z.val)
      (hbase : ASDAdjoint.coverPoint n C.chart w = ASDAdjoint.coverPoint n C.chart z) (v : Model 4),
      ASDAdjoint.coverTangent n C.chart w (fderiv ℝ (ASDAdjoint.deckCoordinates n k) z.val v) =
        hbase.symm ▸ ASDAdjoint.coverTangent n C.chart z v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro k z w hw hbase v
  rw [actual_native_tangent_transport_value G _ _ hbase.symm]
  have hzN : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (actual_off_axis_source_eq n C.chart) z.val).mp z.property).2
  have hNz : ¬ (ASDGeometry.normalUniformizingCoordinates n z.val 2 = 0 ∧
      ASDGeometry.normalUniformizingCoordinates n z.val 3 = 0) :=
    fun h => z.property.2 ((C.chart.surface_iff _ z.property.1).mpr h)
  have hNw : ¬ (ASDGeometry.normalUniformizingCoordinates n w.val 2 = 0 ∧
      ASDGeometry.normalUniformizingCoordinates n w.val 3 = 0) :=
    fun h => w.property.2 ((C.chart.surface_iff _ w.property.1).mpr h)
  have hp : ASDGeometry.normalUniformizingCoordinates n w.val = ASDGeometry.normalUniformizingCoordinates n z.val := by
    rw [hw]
    exact actual_original_normal_uniformizing_deck_value E C k z.val z.property.1
  have hd : fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) w.val
      (fderiv ℝ (ASDAdjoint.deckCoordinates n k) z.val v) =
      fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z.val v := by
    rw [hw]
    exact actual_original_normal_uniformizing_fderiv_deck E C k z.val z.property.1 hzN v
  rw [actual_cover_tangent_eq_normal_chart n C.chart w hNw,
    actual_cover_tangent_eq_normal_chart n C.chart z hNz]
  rw [hd]
  exact actual_normal_chart_vector_congr G C.chart _ _ w.property.1 z.property.1 hNw hNz hp _

theorem actual_original_native_tensor_transport_apply
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ)
    (q r : ASDGeometry.Complement S.completion) (h : q = r) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q))
      (v : Fin p → TangentSpace (𝓡 4) r),
      (h ▸ T) v = (h ▸ (T v) : ASDAdjoint.Fiber S.bundle r) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  cases h
  intro T v
  rfl

run_cmd recordBoundary "ACTUAL_ORIGINAL_NORMAL_AND_NATIVE_TANGENT_DECK_TRANSPORT_END"
#print axioms actual_original_normal_uniformizing_fderiv_deck
#print axioms actual_original_cover_tangent_deck_transport
#print axioms actual_original_native_tensor_transport_apply



/-- Literal return values agree between the original deck-related sheets. -/
theorem actual_original_cover_tensor_return_deck
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (_hw : w.val = ASDAdjoint.deckCoordinates nu k z.val)
      (hbase : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
      actualOriginalCoverTensorReturnAt S hGeom s w p (theta w.val) =
        hbase.symm ▸ actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro k z w hw hbase
  let C := S.atlas.charts s
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  apply ContinuousMultilinearMap.ext
  intro v
  let u := fun j : Fin p => e.symm (v j)
  have hzu : (fun j => ASDAdjoint.coverTangent nu C.chart z (u j)) = v := by
    funext j
    change e (e.symm (v j)) = v j
    exact e.apply_symm_apply (v j)
  have hwu : (fun j => ASDAdjoint.coverTangent nu C.chart w
      (fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z.val (u j))) = v := by
    funext j
    have he := actual_original_cover_tangent_deck_transport S.bundle C k z w hw hbase (u j)
    rw [actual_native_tangent_transport_value S.completion _ _ hbase.symm] at he
    exact he.trans (congrFun hzu j)
  apply (C.fiberIsometry w).injective
  have hleft : C.fiberIsometry w (actualOriginalCoverTensorReturnAt S hGeom s w p (theta w.val) v) =
      theta w.val (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z.val (u j)) := by
    have he := actual_original_cover_tensor_return_read S hGeom s w p (theta w.val)
      (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z.val (u j))
    rw [hwu] at he
    exact he
  have hright : C.fiberIsometry w
      ((hbase.symm ▸ actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val)) v) =
      C.isotropy k (theta z.val u) := by
    rw [actual_original_native_tensor_transport_apply S p _ _ hbase.symm]
    rw [C.deck_fibers k z w hw hbase (actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) v)]
    have he := actual_original_cover_tensor_return_read S hGeom s z p (theta z.val) u
    rw [hzu] at he
    rw [he]
  have hcov := htheta k z.val u
  rw [← hw] at hcov
  exact hleft.trans (hcov.trans hright.symm)

/-- Independence from every actual physical sheet, using the proved original
cover-point fiber classification rather than a new descent hypothesis. -/
theorem actual_original_cover_tensor_return_same_point
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (z w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hbase : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
      actualOriginalCoverTensorReturnAt S hGeom s w p (theta w.val) =
        hbase.symm ▸ actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro z w hbase
  obtain ⟨k,hw⟩ := actual_original_cover_point_fibers_are_integer_deck S.bundle (S.atlas.charts s) z w hbase
  exact actual_original_cover_tensor_return_deck S hGeom s p theta htheta k z w hw hbase

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_TENSOR_RETURN_SHEET_INDEPENDENT_END"
#print axioms actual_original_cover_tensor_return_deck
#print axioms actual_original_cover_tensor_return_same_point



private theorem actual_original_dependent_transport_symm_cancel
    {X : Sort*} {P : X → Sort*} {x y : X} (h : x = y) (v : P y) :
    h ▸ (h.symm ▸ v) = v := by
  cases h
  rfl

/-- The actual native tensor field: use any actual covering preimage and
return through the original tangent/fiber maps, with zero off the image. -/
def actualOriginalCoverTensorDescend
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    ASDAdjoint.CovariantTensor S.bundle p := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro q
  exact if hq : ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z = q then
    (Classical.choose_spec hq) ▸ actualOriginalCoverTensorReturnAt S hGeom s (Classical.choose hq) p
      (theta (Classical.choose hq).val)
    else 0

theorem actual_original_cover_tensor_descend_at_cover
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      actualOriginalCoverTensorDescend S hGeom s p theta (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) =
      actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro z
  have hex : ∃ w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z := ⟨z,rfl⟩
  dsimp only [actualOriginalCoverTensorDescend]
  rw [dite_eq_left hex]
  let w := Classical.choose hex
  have hw : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z := Classical.choose_spec hex
  have he := actual_original_cover_tensor_return_same_point S hGeom s p theta htheta z w hw
  change hw ▸ actualOriginalCoverTensorReturnAt S hGeom s w p (theta w.val) =
    actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val)
  rw [he]
  exact actual_original_dependent_transport_symm_cancel
    (P := fun q : ASDGeometry.Complement S.completion =>
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q))
    hw (actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val))

theorem actual_original_descended_tensor_cover_read
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin p → Model 4),
      (S.atlas.charts s).fiberIsometry z
        (actualOriginalCoverTensorDescend S hGeom s p theta (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j))) = theta z.val v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro z v
  rw [actual_original_cover_tensor_descend_at_cover S hGeom s p theta htheta z]
  exact actual_original_cover_tensor_return_read S hGeom s z p (theta z.val) v

/-- This is the actual orbifold-extension predicate in the ORIGINAL chart;
native smoothness and the other charts are separate subsequent obligations. -/
theorem actual_original_descended_tensor_orbifold_smooth_in_own_chart
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (actualOriginalCoverTensorDescend S hGeom s p theta) := by
  refine ⟨theta,hsmooth,?_,?_⟩
  · intro z v
    exact (actual_original_descended_tensor_cover_read S hGeom s p theta htheta z v).symm
  · intro j z _ v
    exact htheta j z v

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_TENSOR_DESCENT_EXACT_READ_AND_OWN_CHART_END"
#print axioms actual_original_cover_tensor_descend_at_cover
#print axioms actual_original_descended_tensor_cover_read
#print axioms actual_original_descended_tensor_orbifold_smooth_in_own_chart



theorem actual_original_cover_tensor_descend_zero_off_image
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ q : ASDGeometry.Complement S.completion,
      (¬ ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z = q) →
      actualOriginalCoverTensorDescend S hGeom s p theta q = 0 := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro q hq
  dsimp only [actualOriginalCoverTensorDescend]
  rw [dite_eq_right hq]

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_TENSOR_DESCENT_LITERAL_ZERO_EXTENSION_END"
#print axioms actual_original_cover_tensor_descend_zero_off_image

end ActualNativeTensorReturn



section ActualNativeTensorSmoothDescent

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

/- Finite-dimensional operator families over the actual open covering
manifold are smooth once their actual vector evaluations are smooth. -/

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS GENERIC_OPERATOR_BEGIN"
  err.flush

theorem actual_open_cover_clm_contMDiffAt_of_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens (Model 4)) (f : U → E →L[ℝ] F) (x : U)
    (hf : ∀ v : E, ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,F) ∞ (fun z => f z v) x) :
    ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,E →L[ℝ] F) ∞ f x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e1 : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e2 := (e1.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f,← e2.symm_comp_self]
  exact e2.symm.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.mpr (fun i => hf _))

/- The original ambient smooth bundle pulled back along the actual open
complement inclusion, with the pre-existing dictionaries preserved. -/

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS GENERIC_OPERATOR_END_PULLBACK_BEGIN"
  err.flush

theorem actualOriginalFiberSmooth
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ ASDSectors.SU2Model E.Fiber (𝓡 4) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback ASDSectors.SU2Model E.AmbientFiber (𝓡 4) f


run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS PULLBACK_END_FRAME_DEFINITION_BEGIN"
  err.flush



def originalComplexContinuousLinearEquivReal
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (e : E ≃L[ℂ] F) : E ≃L[ℝ] F where
  toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

def actualOriginalCoverUnitaryInverseNativeFrame
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    U → ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  dsimp only
  intro z
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber a
  exact (e.continuousLinearMapAt ℝ (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).comp
    (originalComplexContinuousLinearEquivReal (((S.atlas.charts s).unitaryFrame z).symm.toContinuousLinearEquiv)).toContinuousLinearMap


run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS FRAME_DEFINITION_END_FRAME_SMOOTH_BEGIN"
  err.flush

theorem actual_original_cover_unitary_inverse_native_frame_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z0 : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDSectors.SU2Model S.bundle.Fiber a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞
        (actualOriginalCoverUnitaryInverseNativeFrame S s a) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := actualOriginalFiberSmooth S.bundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber a
  dsimp only
  intro z0 hq
  apply actual_open_cover_clm_contMDiffAt_of_apply U _ z0
  intro v
  have hpair : ContMDiffAt 𝓘(ℝ,Model 4)
      (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (z,v)) z0 := contMDiffAt_id.prodMk contMDiffAt_const
  have hframe : ContMDiffAt (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p : U × ASDSectors.SU2Model =>
        (⟨ASDAdjoint.coverPoint nu C.chart p.1,(C.unitaryFrame p.1).symm p.2⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) (z0,v) :=
    C.frame_inverse_smooth (z0,v)
  have hpsi : ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,(C.unitaryFrame z).symm v⟩ :
        TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) z0 :=
    hframe.comp z0 hpair
  have hsrc : (⟨ASDAdjoint.coverPoint nu C.chart z0,(C.unitaryFrame z0).symm v⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber) ∈ e.source := by
    exact e.mem_source.mpr hq
  have hcoord := ((e.contMDiffAt_iff (IB := 𝓡 4) (IM := 𝓘(ℝ,Model 4)) (n := ∞)
    (f := fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,(C.unitaryFrame z).symm v⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) (x₀ := z0) hsrc).mp hpsi).2
  apply hcoord.congr_of_eventuallyEq
  have hevent : ∀ᶠ z : U in 𝓝 z0, ASDAdjoint.coverPoint nu C.chart z ∈ e.baseSet :=
    (actual_original_cover_point_continuous S.completion nu C.chart).continuousAt.tendsto
      (e.open_baseSet.mem_nhds hq)
  filter_upwards [hevent] with z hz
  change e.continuousLinearMapAt ℝ (ASDAdjoint.coverPoint nu C.chart z) ((C.unitaryFrame z).symm v) =
    (e (⟨ASDAdjoint.coverPoint nu C.chart z,(C.unitaryFrame z).symm v⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber)).2
  exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz _


run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS FRAME_SMOOTH_END"
  err.flush

run_cmd recordBoundary "ACTUAL_ORIGINAL_UNITARY_INVERSE_NATIVE_FRAME_SMOOTH_END"
#print axioms actual_open_cover_clm_contMDiffAt_of_apply
#print axioms actualOriginalFiberSmooth
#print axioms actual_original_cover_unitary_inverse_native_frame_smooth




run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS FRAME_INVERTIBLE_BEGIN"
  err.flush

theorem actual_original_cover_unitary_inverse_native_frame_invertible
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈
        (trivializationAt ASDSectors.SU2Model S.bundle.Fiber a).baseSet →
      (actualOriginalCoverUnitaryInverseNativeFrame S s a z).IsInvertible := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  dsimp only
  intro z hz
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint nu C.chart z
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber a
  let f := (originalComplexContinuousLinearEquivReal ((C.unitaryFrame z).symm.toContinuousLinearEquiv)).trans
    (e.continuousLinearEquivAt ℝ q hz)
  refine ⟨f,?_⟩
  change (e.continuousLinearEquivAt ℝ q hz).toContinuousLinearMap.comp
      (originalComplexContinuousLinearEquivReal ((C.unitaryFrame z).symm.toContinuousLinearEquiv)).toContinuousLinearMap =
    (e.continuousLinearMapAt ℝ q).comp
      (originalComplexContinuousLinearEquivReal ((C.unitaryFrame z).symm.toContinuousLinearEquiv)).toContinuousLinearMap
  rw [e.coe_continuousLinearEquivAt_eq' hz]


run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS FRAME_INVERTIBLE_END_INVERSE_SMOOTH_BEGIN"
  err.flush

theorem actual_original_cover_unitary_native_frame_inverse_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z0 : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDSectors.SU2Model S.bundle.Fiber a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞
        (fun z => (actualOriginalCoverUnitaryInverseNativeFrame S s a z).inverse) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  dsimp only
  intro z0 hz0
  have hG := actual_original_cover_unitary_inverse_native_frame_smooth S s a z0 hz0
  have hInv := (actual_original_cover_unitary_inverse_native_frame_invertible S s a z0 hz0).contDiffAt_map_inverse (n := ∞)
  exact hInv.contMDiffAt.comp z0 hG


run_cmd do
  let err ← IO.getStderr
  err.putStrLn "AGY31_MUTABLE_PROGRESS INVERSE_SMOOTH_END"
  err.flush

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_FRAME_INVERSE_FAMILY_SMOOTH_END"
#print axioms actual_original_cover_unitary_inverse_native_frame_invertible
#print axioms actual_original_cover_unitary_native_frame_inverse_smooth


run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_0_BEGIN"


theorem actual_raw_native_adjoint_local_frame_section_smoothOn
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (a : ASDGeometry.Complement S.completion)
    (v : ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    actualRawAdjointSectionSmoothOn S (fun q => e.symmL ℝ q v) e.baseSet := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun q => (⟨q,e.symmL ℝ q v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) e.baseSet
  apply (e.contMDiffOn_section_baseSet_iff (IB := 𝓡 4)).mpr
  apply (contMDiffOn_const (c := v)).congr
  intro q hq
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq]
  exact e.continuousLinearMapAt_symmL hq v

theorem actual_original_cover_point_contMDiff
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ (fun z : U => ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := actualOriginalFiberSmooth S.bundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro z0
  have hpair : ContMDiffAt 𝓘(ℝ,Model 4)
      (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (z,(0 : ASDSectors.SU2Model))) z0 := contMDiffAt_id.prodMk contMDiffAt_const
  have hframe : ContMDiffAt (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p : U × ASDSectors.SU2Model =>
        (⟨ASDAdjoint.coverPoint nu C.chart p.1,(C.unitaryFrame p.1).symm p.2⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) (z0,(0 : ASDSectors.SU2Model)) :=
    C.frame_inverse_smooth (z0,0)
  have hpsi : ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,(C.unitaryFrame z).symm (0 : ASDSectors.SU2Model)⟩ :
        TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) z0 :=
    hframe.comp z0 hpair
  exact (Bundle.contMDiffAt_totalSpace.mp hpsi).1

run_cmd recordBoundary "ACTUAL_NATIVE_LOCAL_ADJOINT_FRAME_AND_COVER_BASE_SMOOTH_END"
#print axioms actual_raw_native_adjoint_local_frame_section_smoothOn
#print axioms actual_original_cover_point_contMDiff



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_1_BEGIN"


/-- Literal complex-basis entries of a REAL endomorphism on the original
rank-two model. On actual adjoint endomorphisms this is the existing read. -/
def originalRealEndMatrixReadLinear :
    (ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) →ₗ[ℝ] FullCoverMatrix where
  toFun L := WithLp.toLp 2 (fun ij => L (EuclideanSpace.basisFun (Fin 2) ℂ ij.2) ij.1)
  map_add' L M := by ext ij; rfl
  map_smul' r L := by ext ij; rfl

def originalRealEndMatrixRead :
    (ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) →L[ℝ] FullCoverMatrix :=
  originalRealEndMatrixReadLinear.toContinuousLinearMap

theorem original_real_end_matrix_read_adjoint (T : ASDAdjoint.AdjointModel) :
    originalRealEndMatrixRead (ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model T) =
      originalAdjointMatrixRead T := by
  ext ij
  rfl

theorem original_adjoint_value_from_real_end (T : ASDAdjoint.AdjointModel) :
    originalAdjointMatrixReturn
      (originalRealEndMatrixRead (ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model T)) = T := by
  rw [original_real_end_matrix_read_adjoint,original_adjoint_matrix_return_read]

theorem actual_open_cover_adjoint_contMDiffAt_of_real_end
    (U : TopologicalSpace.Opens (Model 4)) (f : U → ASDAdjoint.AdjointModel) (x : U)
    (hf : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model) ∞
      (fun z : U => ASDAdjoint.AdjointFiber.realEndInclusion ASDSectors.SU2Model (f z)) x) :
    ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ f x := by
  have he := (originalAdjointMatrixReturn.comp originalRealEndMatrixRead).contDiff.contMDiff.contMDiffAt.comp x hf
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,original_adjoint_value_from_real_end] using he

run_cmd recordBoundary "ACTUAL_ADJOINT_RECOVERY_FROM_SAME_REAL_END_COORDINATES_END"
#print axioms original_real_end_matrix_read_adjoint
#print axioms actual_open_cover_adjoint_contMDiffAt_of_real_end



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_2_BEGIN"


def actualOriginalCoverAdjointNativeFrame
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    U → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  dsimp only
  intro z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  exact ((S.atlas.charts s).fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (e.symmL ℝ (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))

theorem actual_original_cover_adjoint_native_frame_invertible
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet →
      (actualOriginalCoverAdjointNativeFrame S s a z).IsInvertible := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  dsimp only
  intro z hz
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint nu C.chart z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  let f := (e.continuousLinearEquivAt ℝ q hz).symm.trans (C.fiberIsometry z).toContinuousLinearEquiv
  refine ⟨f,?_⟩
  change ((C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (e.continuousLinearEquivAt ℝ q hz).symm.toContinuousLinearMap =
    ((C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap).comp (e.symmL ℝ q)
  rw [e.symm_continuousLinearEquivAt_eq' hz]

theorem actual_original_cover_adjoint_native_frame_read
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (z : U) (_hz : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet)
      (T : ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)),
      actualOriginalCoverAdjointNativeFrame S s a z
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt ℝ
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) T) = (S.atlas.charts s).fiberIsometry z T := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  dsimp only
  intro z hz T
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  change (S.atlas.charts s).fiberIsometry z
    (e.symmL ℝ _ (e.continuousLinearMapAt ℝ _ T)) = _
  rw [e.symmL_continuousLinearMapAt hz T]

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_ADJOINT_FRAME_ALGEBRA_END"
#print axioms actual_original_cover_adjoint_native_frame_invertible
#print axioms actual_original_cover_adjoint_native_frame_read



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_3_BEGIN"


/- A smooth section along the ORIGINAL cover is evaluated in its actual
unitary frame by the already constructed inverse native-coordinate operator. -/
theorem actual_original_cover_unitary_evaluation_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (eta : ∀ z : U, S.bundle.Fiber (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) (z0 : U),
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDSectors.SU2Model S.bundle.Fiber a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun z : U => (⟨ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z,eta z⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) z0 →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDSectors.SU2Model) ∞
        (fun z : U => (S.atlas.charts s).unitaryFrame z (eta z)) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := actualOriginalFiberSmooth S.bundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber a
  dsimp only
  intro eta z0 hq heta
  have hsrc : (⟨ASDAdjoint.coverPoint nu C.chart z0,eta z0⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber) ∈ e.source := by
    exact e.mem_source.mpr hq
  have hcoord := ((e.contMDiffAt_iff (IB := 𝓡 4) (IM := 𝓘(ℝ,Model 4)) (n := ∞)
    (f := fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,eta z⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) (x₀ := z0) hsrc).mp heta).2
  have hInv := actual_original_cover_unitary_native_frame_inverse_smooth S s a z0 hq
  apply (hInv.clm_apply hcoord).congr_of_eventuallyEq
  have hevent : ∀ᶠ z : U in 𝓝 z0, ASDAdjoint.coverPoint nu C.chart z ∈ e.baseSet :=
    (actual_original_cover_point_continuous S.completion nu C.chart).continuousAt.tendsto
      (e.open_baseSet.mem_nhds hq)
  filter_upwards [hevent] with z hz
  change C.unitaryFrame z (eta z) =
    (actualOriginalCoverUnitaryInverseNativeFrame S s a z).inverse
      ((e (⟨ASDAdjoint.coverPoint nu C.chart z,eta z⟩ :
        TotalSpace ASDSectors.SU2Model S.bundle.Fiber)).2)
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz]
  symm
  apply (actual_original_cover_unitary_inverse_native_frame_invertible S s a z hz).inverse_apply_eq.mpr
  change e.continuousLinearMapAt ℝ _ (eta z) =
    e.continuousLinearMapAt ℝ _ ((C.unitaryFrame z).symm (C.unitaryFrame z (eta z)))
  rw [(C.unitaryFrame z).symm_apply_apply]

run_cmd recordBoundary "ACTUAL_ORIGINAL_COVER_UNITARY_EVALUATION_SMOOTH_END"
#print axioms actual_original_cover_unitary_evaluation_contMDiffAt



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_4_BEGIN"


/- This uses only the original adjoint inclusion and the original chart's
frame_conjugation. No smooth inverse inclusion or new chart data is assumed. -/
theorem actual_original_cover_adjoint_reading_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (T : ∀ z : U, ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) (z0 : U),
      ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun z : U => (⟨ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z,T z⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) z0 →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z : U => (S.atlas.charts s).fiberIsometry z (T z)) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := actualOriginalFiberSmooth S.bundle
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro T z0 hT
  have hincl := S.adjoint.inclusion_smooth.contMDiffAt.comp z0 hT
  apply actual_open_cover_adjoint_contMDiffAt_of_real_end U _ z0
  apply actual_open_cover_clm_contMDiffAt_of_apply U _ z0
  intro v
  have hpair : ContMDiffAt 𝓘(ℝ,Model 4)
      (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (z,v)) z0 := contMDiffAt_id.prodMk contMDiffAt_const
  have hframe : ContMDiffAt (𝓘(ℝ,Model 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p : U × ASDSectors.SU2Model =>
        (⟨ASDAdjoint.coverPoint nu C.chart p.1,(C.unitaryFrame p.1).symm p.2⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) (z0,v) :=
    C.frame_inverse_smooth (z0,v)
  have hpsi : ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,(C.unitaryFrame z).symm v⟩ :
        TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) z0 :=
    hframe.comp z0 hpair
  have happ := hincl.clm_bundle_apply hpsi
  have heval := actual_original_cover_unitary_evaluation_contMDiffAt S s
    (ASDAdjoint.coverPoint nu C.chart z0)
    (fun z : U => (ASDAdjoint.AdjointFiber.toEnd _ (T z)).restrictScalars ℝ ((C.unitaryFrame z).symm v)) z0
    (FiberBundle.mem_baseSet_trivializationAt' (ASDAdjoint.coverPoint nu C.chart z0)) happ
  apply heval.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  change ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (T z)) v =
    C.unitaryFrame z (ASDAdjoint.AdjointFiber.toEnd _ (T z) ((C.unitaryFrame z).symm v))
  exact congrArg (fun L : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model => L v)
    (C.frame_conjugation z (T z))

theorem actual_original_cover_adjoint_native_frame_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z0 : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (actualOriginalCoverAdjointNativeFrame S s a) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  dsimp only
  intro z0 hq
  apply actual_open_cover_clm_contMDiffAt_of_apply U _ z0
  intro v
  apply actual_original_cover_adjoint_reading_contMDiffAt S s
    (fun z : U => e.symmL ℝ (ASDAdjoint.coverPoint nu C.chart z) v) z0
  have hsection := actual_raw_native_adjoint_local_frame_section_smoothOn S a v
  have hsectionAt := hsection.contMDiffAt (e.open_baseSet.mem_nhds hq)
  exact hsectionAt.comp z0 (actual_original_cover_point_contMDiff S s z0)

theorem actual_original_cover_adjoint_native_frame_inverse_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ z0 : U,
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (fun z : U => (actualOriginalCoverAdjointNativeFrame S s a z).inverse) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  dsimp only
  intro z0 hz0
  have hH := actual_original_cover_adjoint_native_frame_smooth S s a z0 hz0
  have hInv := (actual_original_cover_adjoint_native_frame_invertible S s a z0 hz0).contDiffAt_map_inverse (n := ∞)
  exact hInv.contMDiffAt.comp z0 hH

run_cmd recordBoundary "ACTUAL_ORIGINAL_COVER_ADJOINT_READING_AND_INVERSE_SMOOTH_END"
#print axioms actual_original_cover_adjoint_reading_contMDiffAt
#print axioms actual_original_cover_adjoint_native_frame_smooth
#print axioms actual_original_cover_adjoint_native_frame_inverse_smooth



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_5_BEGIN"


theorem actual_original_cover_adjoint_return_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (f : U → ASDAdjoint.AdjointModel) (z0 : U),
      ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z0 ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet →
      ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ f z0 →
      ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun z : U => (⟨ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z,
          ((S.atlas.charts s).fiberIsometry z).symm (f z)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  dsimp only
  intro f z0 hq hf
  have hsrc : (⟨ASDAdjoint.coverPoint nu C.chart z0,(C.fiberIsometry z0).symm (f z0)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)) ∈ e.source := by
    exact e.mem_source.mpr hq
  apply (e.contMDiffAt_iff (IB := 𝓡 4) (IM := 𝓘(ℝ,Model 4)) (n := ∞)
    (f := fun z : U => (⟨ASDAdjoint.coverPoint nu C.chart z,(C.fiberIsometry z).symm (f z)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) (x₀ := z0) hsrc).mpr
  refine ⟨actual_original_cover_point_contMDiff S s z0,?_⟩
  have hInv := actual_original_cover_adjoint_native_frame_inverse_smooth S s a z0 hq
  apply (hInv.clm_apply hf).congr_of_eventuallyEq
  have hevent : ∀ᶠ z : U in 𝓝 z0, ASDAdjoint.coverPoint nu C.chart z ∈ e.baseSet :=
    (actual_original_cover_point_continuous S.completion nu C.chart).continuousAt.tendsto
      (e.open_baseSet.mem_nhds hq)
  filter_upwards [hevent] with z hz
  change (e (⟨ASDAdjoint.coverPoint nu C.chart z,(C.fiberIsometry z).symm (f z)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 =
    (actualOriginalCoverAdjointNativeFrame S s a z).inverse (f z)
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz]
  symm
  apply (actual_original_cover_adjoint_native_frame_invertible S s a z hz).inverse_apply_eq.mpr
  have hread := actual_original_cover_adjoint_native_frame_read S s a z hz
    ((C.fiberIsometry z).symm (f z))
  simpa only [C,LinearIsometryEquiv.apply_symm_apply] using hread.symm

run_cmd recordBoundary "ACTUAL_ORIGINAL_COVER_ADJOINT_RETURN_SMOOTH_END"
#print axioms actual_original_cover_adjoint_return_contMDiffAt



run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_BATCH_6_BEGIN"


theorem actual_open_cover_tensor_evaluation_contMDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℕ) (U : TopologicalSpace.Opens (Model 4))
    (theta : U → ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F)
    (v : Fin p → U → E) (x : U)
    (htheta : ContMDiffAt 𝓘(ℝ,Model 4)
      𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) ∞ theta x)
    (hv : ∀ j, ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,E) ∞ (v j) x) :
    ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,F) ∞ (fun z : U => theta z (fun j => v j z)) x := by
  let L := ContinuousLinearMap.id ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F)
  have heval : ContDiffAt ℝ ∞
      (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F × (Fin p → E) => q.1 q.2)
      (theta x,fun j => v j x) := L.analyticAt_uncurry_of_multilinear.contDiffAt
  exact heval.contMDiffAt.comp x (htheta.prodMk_space (contMDiffAt_pi_space.mpr hv))

run_cmd recordBoundary "ACTUAL_OPEN_COVER_MOVING_MULTILINEAR_EVALUATION_SMOOTH_END"
#print axioms actual_open_cover_tensor_evaluation_contMDiffAt



/- Actual native values, along the ORIGINAL cover, of the descended tensor
on smoothly varying ORIGINAL covering tangent directions. This is a local
step toward SmoothTensor, not a substitute for its all-chart predicate. -/
theorem actual_original_descended_tensor_cover_evaluation_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (v : Fin p → U → Model 4) (z0 : U),
      ContMDiffAt 𝓘(ℝ,Model 4)
        𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
        (fun z : U => theta z.val) z0 →
      (∀ j, ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ (v j) z0) →
      ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun z : U => (⟨ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z,
          actualOriginalCoverTensorDescend S hGeom s p theta
            (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j z))⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) z0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro v z0 hsmooth hv
  have hf := actual_open_cover_tensor_evaluation_contMDiffAt p U
    (fun z : U => theta z.val) v z0 hsmooth hv
  have hreturn := actual_original_cover_adjoint_return_contMDiffAt S s
    (ASDAdjoint.coverPoint nu C.chart z0)
    (fun z : U => theta z.val (fun j => v j z)) z0
    (FiberBundle.mem_baseSet_trivializationAt' (ASDAdjoint.coverPoint nu C.chart z0)) hf
  apply hreturn.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  have hval : actualOriginalCoverTensorDescend S hGeom s p theta
      (ASDAdjoint.coverPoint nu C.chart z)
      (fun j => ASDAdjoint.coverTangent nu C.chart z (v j z)) =
      (C.fiberIsometry z).symm (theta z.val (fun j => v j z)) := by
    apply (C.fiberIsometry z).injective
    simpa only [C,LinearIsometryEquiv.apply_symm_apply] using
      actual_original_descended_tensor_cover_read S hGeom s p theta htheta z (fun j => v j z)
  exact congrArg (fun w => (⟨ASDAdjoint.coverPoint nu C.chart z,w⟩ :
    TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) hval

run_cmd recordBoundary "ACTUAL_DESCENDED_NATIVE_TENSOR_ON_COVER_SMOOTH_EVALUATIONS_END"
#print axioms actual_original_descended_tensor_cover_evaluation_contMDiffAt


section ActualNativeInverseChartTransition

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

theorem actual_chart_coordinate_field_native_inverse_chart
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (hq : (extChartAt (𝓡 4) a).symm z ∈ c.source) (v : Model 4) :
    actualChartCoordinateField c
      (fderiv ℝ (c ∘ (extChartAt (𝓡 4) a).symm) z v)
      ((extChartAt (𝓡 4) a).symm z) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
  have hInv : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm z :=
    ((contMDiffOn_extChartAt_symm a) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)
  have hcAt := (hc _ hq).contMDiffAt (c.open_source.mem_nhds hq)
  unfold actualChartCoordinateField
  rw [_root_.VectorField.mpullback_apply]
  apply (actual_chart_mfderiv_isInvertible c hc hi hq).inverse_apply_eq.mpr
  have he := mfderiv_comp_apply z (hcAt.mdifferentiableAt (by simp)) (hInv.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mfderiv_eq_fderiv] at he
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c ((extChartAt (𝓡 4) a).symm z))).symm
      (fderiv ℝ (c ∘ (extChartAt (𝓡 4) a).symm) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) = _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he

theorem actual_chart_coordinate_field_native_chartFrame
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (hq : (extChartAt (𝓡 4) a).symm z ∈ c.source) (j : Fin 4) :
    actualChartCoordinateField c
      (fderiv ℝ (c ∘ (extChartAt (𝓡 4) a).symm) z (EuclideanSpace.basisFun (Fin 4) ℝ j))
      ((extChartAt (𝓡 4) a).symm z) = chartFrame a z j :=
  actual_chart_coordinate_field_native_inverse_chart c hc hi a z hz hq _

theorem actual_native_chart_transition_direction_contDiffAt
    (c : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (hq : (extChartAt (𝓡 4) a).symm z ∈ c.source) (v : Model 4) :
    ContDiffAt ℝ ∞ (fun w => fderiv ℝ (c ∘ (extChartAt (𝓡 4) a).symm) w v) z := by
  have hInv : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm z :=
    ((contMDiffOn_extChartAt_symm a) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)
  have hcAt := (hc _ hq).contMDiffAt (c.open_source.mem_nhds hq)
  have htransition : ContDiffAt ℝ ∞ (c ∘ (extChartAt (𝓡 4) a).symm) z :=
    (hcAt.comp z hInv).contDiffAt
  exact (htransition.fderiv_right (by simp)).clm_apply contDiffAt_const

run_cmd recordBoundary "ACTUAL_NATIVE_INVERSE_CHART_TRANSITION_TANGENT_AND_SMOOTH_DIRECTIONS_END"
#print axioms actual_chart_coordinate_field_native_inverse_chart
#print axioms actual_chart_coordinate_field_native_chartFrame
#print axioms actual_native_chart_transition_direction_contDiffAt

end ActualNativeInverseChartTransition


/- Smoothness descends along this ORIGINAL cover because its original
uniformizing map has an actual smooth local physical right inverse. -/
theorem actual_original_cover_contMDiffAt_of_comp
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    {N EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
    (IN : ModelWithCorners ℝ EN HN) (f : ASDGeometry.Complement S.completion → N) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ w0 : U,
      ContMDiffAt 𝓘(ℝ,Model 4) IN ∞
        (fun w : U => f (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w)) w0 →
      ContMDiffAt (𝓡 4) IN ∞ f (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro w0 hf
  obtain ⟨c,h0,hsub,_,_,hc,_,hcover⟩ :=
    actual_original_cover_local_physical_chart S.completion nu (Nat.ne_of_gt C.positive_order)
      C.chart ⟨ASDAdjoint.coverPoint nu C.chart w0⟩ w0
  have hq : ASDAdjoint.coverPoint nu C.chart w0 ∈ c.source := by
    rw [← hcover w0 h0]
    exact c.map_target h0
  let V : TopologicalSpace.Opens (ASDGeometry.Complement S.completion) := ⟨c.source,c.open_source⟩
  let g : V → U := fun q => ⟨c q.val,hsub (c.map_source q.property)⟩
  have hgraw : ContMDiff (𝓡 4) 𝓘(ℝ,Model 4) ∞ (fun q : V => c q.val) := by
    intro q
    have hcat : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ c q.val :=
      (hc q.val q.property).contMDiffAt (c.open_source.mem_nhds q.property)
    exact hcat.comp q (contMDiff_subtype_val q)
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ,Model 4) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff U g).mp hgraw
  let q0 : V := ⟨ASDAdjoint.coverPoint nu C.chart w0,hq⟩
  have hgp : g q0 = w0 := by
    apply Subtype.ext
    change c (ASDAdjoint.coverPoint nu C.chart w0) = w0.val
    rw [← hcover w0 h0]
    exact c.right_inv h0
  have hcomp := hf.comp_of_eq (hg q0) hgp
  have heq : ((fun w : U => f (ASDAdjoint.coverPoint nu C.chart w)) ∘ g) =
      (fun q : V => f q.val) := by
    funext q
    apply congrArg f
    calc
      _ = c.symm (g q).val := (hcover (g q) (c.map_source q.property)).symm
      _ = q.val := c.left_inv q.property
  rw [heq] at hcomp
  exact (contMDiffAt_subtype_iff (I := 𝓡 4) (I' := IN) (f := f) (x := q0)).mp hcomp

run_cmd recordBoundary "ACTUAL_ORIGINAL_COVER_LOCAL_SMOOTH_DESCENT_END"
#print axioms actual_original_cover_contMDiffAt_of_comp


theorem actual_original_descended_tensor_chart_fields_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v))
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (c : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
      (_hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
      (_hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
      (_hci : (c.symm : Model 4 → ASDGeometry.Complement S.completion) =
        (actualNativeNormalCoordinates S.completion (S.atlas.charts s).chart hP).symm ∘
          ASDGeometry.normalUniformizingCoordinates nu)
      (w0 : U), w0.val ∈ c.target →
      ∀ (psi : Fin p → ASDGeometry.Complement S.completion → Model 4),
      ContMDiffAt 𝓘(ℝ,Model 4)
        𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
        (fun w : U => theta w.val) w0 →
      (∀ j, ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (psi j)
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w0)) →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,actualOriginalCoverTensorDescend S hGeom s p theta q
          (fun j => actualChartCoordinateField c (psi j q) q)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)))
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro c hc hi hci w0 h0 psi hthetaAt hpsi
  let sigma : ASDGeometry.Complement S.completion →
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := fun q =>
    ⟨q,actualOriginalCoverTensorDescend S hGeom s p theta q
      (fun j => actualChartCoordinateField c (psi j q) q)⟩
  apply actual_original_cover_contMDiffAt_of_comp S s
    ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) sigma w0
  have hv : ∀ j, ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞
      (fun w : U => psi j (ASDAdjoint.coverPoint nu C.chart w)) w0 := by
    intro j
    exact (hpsi j).comp w0 (actual_original_cover_point_contMDiff S s w0)
  have hcoverEvaluation := actual_original_descended_tensor_cover_evaluation_contMDiffAt
    S hGeom s p theta htheta
      (fun j (w : U) => psi j (ASDAdjoint.coverPoint nu C.chart w)) w0 hthetaAt hv
  apply hcoverEvaluation.congr_of_eventuallyEq
  have hevent : ∀ᶠ w : U in 𝓝 w0, w.val ∈ c.target :=
    continuous_subtype_val.continuousAt.tendsto (c.open_target.mem_nhds h0)
  filter_upwards [hevent] with w hw
  have hcover : c.symm w.val = ASDAdjoint.coverPoint nu C.chart w := by
    rw [hci]
    exact actual_original_uniformizing_physical_point_eq S.completion nu C.chart hP w
  have hfields :
      (fun j => actualChartCoordinateField c (psi j (ASDAdjoint.coverPoint nu C.chart w))
        (ASDAdjoint.coverPoint nu C.chart w)) =
      (fun j => ASDAdjoint.coverTangent nu C.chart w (psi j (ASDAdjoint.coverPoint nu C.chart w))) := by
    funext j
    have he := actual_physical_cover_coordinate_field S.completion nu C.chart hP
      c hc hi hci w hw (psi j (ASDAdjoint.coverPoint nu C.chart w))
    rw [hcover] at he
    exact he
  exact congrArg (fun V => (⟨ASDAdjoint.coverPoint nu C.chart w,
    actualOriginalCoverTensorDescend S hGeom s p theta (ASDAdjoint.coverPoint nu C.chart w) V⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) hfields

run_cmd recordBoundary "ACTUAL_DESCENDED_NATIVE_TENSOR_PHYSICAL_CHART_FIELDS_SMOOTH_END"
#print axioms actual_original_descended_tensor_chart_fields_contMDiffAt


/- The exact coordinate function occurring in the ORIGINAL SmoothTensor
predicate, at every native chart point lying in this original cover image. -/
theorem actual_original_descended_tensor_native_coordinate_contDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∀ (a : ASDGeometry.Complement S.completion) (z : Model 4) (index : Fin p → Fin 4),
      z ∈ (extChartAt (𝓡 4) a).target →
      (extChartAt (𝓡 4) a).symm z ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet →
      (∃ w0 : U, ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w0 = (extChartAt (𝓡 4) a).symm z) →
      ContDiffAt ℝ ∞ (fun x : Model 4 =>
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
          ⟨(extChartAt (𝓡 4) a).symm x,
            actualOriginalCoverTensorDescend S hGeom s p theta ((extChartAt (𝓡 4) a).symm x)
              (fun j => chartFrame a x (index j))⟩).2) z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  dsimp only
  intro a z index hz hJ hImage
  obtain ⟨w0,hw0⟩ := hImage
  let hP : Nonempty (ASDGeometry.Complement S.completion) := ⟨(extChartAt (𝓡 4) a).symm z⟩
  obtain ⟨c,h0,_,hci,hi,hc,_,hcover⟩ :=
    actual_original_cover_local_physical_chart S.completion nu (Nat.ne_of_gt C.positive_order)
      C.chart hP w0
  have hqC : (extChartAt (𝓡 4) a).symm z ∈ c.source := by
    rw [← hw0,← hcover w0 h0]
    exact c.map_target h0
  have hqNative : (extChartAt (𝓡 4) a).symm z ∈ (extChartAt (𝓡 4) a).source :=
    (extChartAt (𝓡 4) a).map_target hz
  have hForward : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) a)
      ((extChartAt (𝓡 4) a).symm z) := by
    apply contMDiffAt_extChartAt'
    simpa only [extChartAt_source] using hqNative
  let psi : Fin p → ASDGeometry.Complement S.completion → Model 4 := fun j q =>
    fderiv ℝ (c ∘ (extChartAt (𝓡 4) a).symm) ((extChartAt (𝓡 4) a) q)
      (EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  have hpsi : ∀ j, ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (psi j)
      (ASDAdjoint.coverPoint nu C.chart w0) := by
    intro j
    rw [hw0]
    have hd := actual_native_chart_transition_direction_contDiffAt c hc a z hz hqC
      (EuclideanSpace.basisFun (Fin 4) ℝ (index j))
    exact hd.contMDiffAt.comp_of_eq hForward ((extChartAt (𝓡 4) a).right_inv hz)
  have hthetaAt : ContMDiffAt 𝓘(ℝ,Model 4)
      𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
      (fun w : U => theta w.val) w0 := by
    have ht : ContDiffAt ℝ ∞ theta w0.val :=
      (hsmooth w0.val w0.property.1).contDiffAt (C.uniformizing_open.mem_nhds w0.property.1)
    exact ht.contMDiffAt.comp w0 (contMDiff_subtype_val w0)
  let sigma : ASDGeometry.Complement S.completion →
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := fun q =>
    ⟨q,actualOriginalCoverTensorDescend S hGeom s p theta q
      (fun j => actualChartCoordinateField c (psi j q) q)⟩
  have hsigma := actual_original_descended_tensor_chart_fields_contMDiffAt S hGeom s p theta htheta
    hP c hc hi hci w0 h0 psi hthetaAt hpsi
  change ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞ sigma
    (ASDAdjoint.coverPoint nu C.chart w0) at hsigma
  rw [hw0] at hsigma
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  have hsrc : sigma ((extChartAt (𝓡 4) a).symm z) ∈ e.source := e.mem_source.mpr hJ
  have hcoords := ((e.contMDiffAt_iff (IB := 𝓡 4) (IM := 𝓡 4) (n := ∞)
    (f := sigma) (x₀ := (extChartAt (𝓡 4) a).symm z) hsrc).mp hsigma).2
  have hInverse : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm z :=
    ((contMDiffOn_extChartAt_symm a) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)
  have hcomp := hcoords.comp z hInverse
  apply hcomp.contDiffAt.congr_of_eventuallyEq
  have hCevent : ∀ᶠ x : Model 4 in 𝓝 z, (extChartAt (𝓡 4) a).symm x ∈ c.source :=
    hInverse.continuousAt.tendsto (c.open_source.mem_nhds hqC)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz,hCevent] with x hx hxc
  have hfields (j : Fin p) :
      actualChartCoordinateField c (psi j ((extChartAt (𝓡 4) a).symm x))
        ((extChartAt (𝓡 4) a).symm x) = chartFrame a x (index j) := by
    dsimp only [psi]
    rw [(extChartAt (𝓡 4) a).right_inv hx]
    exact actual_chart_coordinate_field_native_chartFrame c hc hi a x hx hxc (index j)
  simp only [e,sigma,Function.comp_apply,hfields]

run_cmd recordBoundary "ACTUAL_DESCENDED_TENSOR_EXACT_NATIVE_SMOOTH_COORDINATES_IN_COVER_IMAGE_END"
#print axioms actual_original_descended_tensor_native_coordinate_contDiffAt


theorem actual_original_descended_tensor_compact_physical_zero_extension
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,(S.atlas.charts s).offAxis_open⟩
    ∃ L : Set (ASDGeometry.Complement S.completion),
      IsCompact L ∧
      L ⊆ Set.range (fun w : U => ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w) ∧
      ∀ q ∉ L, actualOriginalCoverTensorDescend S hGeom s p theta q = 0 := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  let phi : U → ASDGeometry.Complement S.completion := fun w : U => ASDAdjoint.coverPoint nu C.chart w
  have hphi : Continuous phi := actual_original_cover_point_continuous S.completion nu C.chart
  have hemb : Topology.IsEmbedding (Subtype.val : U → Model 4) := Topology.IsEmbedding.subtypeVal
  have hKr : tsupport theta ⊆ Set.range (Subtype.val : U → Model 4) := by
    intro x hx
    exact ⟨⟨x,hOff hx⟩,rfl⟩
  have hK : IsCompact ((Subtype.val : U → Model 4) ⁻¹' tsupport theta) :=
    (hemb.isInducing.isCompact_preimage_iff hKr).mpr hcompact
  let L : Set (ASDGeometry.Complement S.completion) :=
    phi '' ((Subtype.val : U → Model 4) ⁻¹' tsupport theta)
  refine ⟨L,hK.image hphi,?_,?_⟩
  · rintro q ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩
  · intro q hq
    by_cases hpre : ∃ w : U, phi w = q
    · obtain ⟨w,rfl⟩ := hpre
      have hw : w.val ∉ tsupport theta := by
        intro hx
        exact hq ⟨w,hx,rfl⟩
      have hz : theta w.val = 0 := image_eq_zero_of_notMem_tsupport hw
      rw [actual_original_cover_tensor_descend_at_cover S hGeom s p theta htheta w,hz]
      apply ContinuousMultilinearMap.ext
      intro v
      change (C.fiberIsometry w).symm (0 : ASDAdjoint.AdjointModel) = 0
      exact (C.fiberIsometry w).symm.map_zero
    · exact actual_original_cover_tensor_descend_zero_off_image S hGeom s p theta q hpre

run_cmd recordBoundary "ACTUAL_DESCENDED_TENSOR_COMPACT_PHYSICAL_SUPPORT_AND_LITERAL_ZERO_EXTENSION_END"
#print axioms actual_original_descended_tensor_compact_physical_zero_extension


theorem actual_original_descended_tensor_native_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (actualOriginalCoverTensorDescend S hGeom s p theta) := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  obtain ⟨L,hL,hLrange,hLzero⟩ :=
    actual_original_descended_tensor_compact_physical_zero_extension S hGeom s p theta hcompact hOff htheta
  dsimp only [CovariantSobolev.SmoothTensor]
  intro a index z hz
  by_cases hImage : ∃ w0 : U,
      ASDAdjoint.coverPoint nu C.chart w0 = (extChartAt (𝓡 4) a).symm z
  · exact (actual_original_descended_tensor_native_coordinate_contDiffAt S hGeom s p theta hsmooth htheta
      a z index hz.1 hz.2 hImage).contDiffWithinAt
  · have hqL : (extChartAt (𝓡 4) a).symm z ∉ L := fun hq => hImage (hLrange hq)
    let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    have hInverse : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm z :=
      ((contMDiffOn_extChartAt_symm a) z hz.1).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1)
    have hNoL : ∀ᶠ x : Model 4 in 𝓝 z, (extChartAt (𝓡 4) a).symm x ∉ L :=
      hInverse.continuousAt.tendsto (hL.isClosed.isOpen_compl.mem_nhds hqL)
    have hJevent : ∀ᶠ x : Model 4 in 𝓝 z, (extChartAt (𝓡 4) a).symm x ∈ e.baseSet :=
      hInverse.continuousAt.tendsto (e.open_baseSet.mem_nhds hz.2)
    have hzeroSmooth : ContDiffAt ℝ ∞ (fun x : Model 4 =>
        (e (⟨(extChartAt (𝓡 4) a).symm x,
          actualOriginalCoverTensorDescend S hGeom s p theta ((extChartAt (𝓡 4) a).symm x)
            (fun j => chartFrame a x (index j))⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2) z := by
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hNoL,hJevent] with x hxL hxJ
      have hzero := hLzero ((extChartAt (𝓡 4) a).symm x) hxL
      change (e (⟨(extChartAt (𝓡 4) a).symm x,
        actualOriginalCoverTensorDescend S hGeom s p theta ((extChartAt (𝓡 4) a).symm x)
          (fun j => chartFrame a x (index j))⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 = 0
      rw [hzero]
      change (e (⟨(extChartAt (𝓡 4) a).symm x,
        (0 : ASDAdjoint.Fiber S.bundle ((extChartAt (𝓡 4) a).symm x))⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 = 0
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hxJ]
      exact (e.continuousLinearMapAt ℝ _).map_zero
    exact hzeroSmooth.contDiffWithinAt

run_cmd recordBoundary "ACTUAL_ORIGINAL_DESCENDED_COMPACT_OFF_AXIS_TENSOR_NATIVE_SMOOTH_TENSOR_END"
#print axioms actual_original_descended_tensor_native_smooth


/- The SAME original-core H1 approximants are now actual native smooth
tensor fields after descent. Global orbifold-core/jet membership and native
graph convergence remain separate following obligations. -/
theorem actual_original_core_invariant_cutoff_has_native_smooth_equivariant_approximants
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hchideck : ∀ j : ℤ, ∀ z, chi (ASDAdjoint.deckCoordinates nu j z) = chi z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    let u := fun z => chi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z
    ∃ (L : Set (Model 4))
      (Theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      IsCompact L ∧ tsupport chi ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (Theta n) ∧ HasCompactSupport (Theta n) ∧
        tsupport (Theta n) ⊆ L ∧ tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (Theta n) 2 mu ∧
        (∀ i : Fin 4, MemLp (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
        (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
          Theta n (ASDAdjoint.deckCoordinates nu j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
          (S.atlas.charts s).isotropy j (Theta n z v)) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
          (actualOriginalCoverTensorDescend S hGeom s p (Theta n)) ∧
        ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
          (actualOriginalCoverTensorDescend S hGeom s p (Theta n))) ∧
      Tendsto (fun n => eLpNorm (fun x => Theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨L,Theta,hL,hchiL,hLU,haxis,hu,hdu,hTheta,hv,hd⟩ :=
    actual_original_core_invariant_cutoff_has_equivariant_axis_deleted_approximants
      S hGeom s p k a chi hchi hchic hchiU hchideck
  refine ⟨L,Theta,hL,hchiL,hLU,haxis,hu,hdu,?_,hv,hd⟩
  intro n
  obtain ⟨hsm,hcomp,hTL,hdel,hLp,hdLp,hdeck⟩ := hTheta n
  have hOff : tsupport (Theta n) ⊆
      ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    intro z hz
    rw [actual_off_axis_source_eq]
    exact hdel hz
  refine ⟨hsm,hcomp,hTL,hdel,hLp,hdLp,hdeck,?_,?_⟩
  · exact actual_original_descended_tensor_native_smooth S hGeom s p (Theta n)
      hsm.contDiffOn hcomp hOff hdeck
  · exact actual_original_descended_tensor_orbifold_smooth_in_own_chart S hGeom s p (Theta n)
      hsm.contDiffOn hdeck

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SAME_H1_APPROXIMANTS_HAVE_NATIVE_SMOOTH_DESCENTS_END"
#print axioms actual_original_core_invariant_cutoff_has_native_smooth_equivariant_approximants


section ActualTwoPhysicalChartTransition

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

theorem actual_two_chart_coordinate_fields_transition
    (c b : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm c.target)
    (hb : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ b.symm b.target)
    (q : M) (hqc : q ∈ c.source) (hqb : q ∈ b.source) (v : Model 4) :
    actualChartCoordinateField c (fderiv ℝ (c ∘ b.symm) (b q) v) q =
      actualChartCoordinateField b v q := by
  have hbt : b q ∈ b.target := b.map_source hqb
  have hBInv : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ b.symm (b q) :=
    (hbi _ hbt).contMDiffAt (b.open_target.mem_nhds hbt)
  have hcat : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ c (b.symm (b q)) := by
    rw [b.left_inv hqb]
    exact (hc q hqc).contMDiffAt (c.open_source.mem_nhds hqc)
  have hBField : actualChartCoordinateField b v q =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) b.symm (b q)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b q)).symm v) := by
    exact (congrArg (fun r : M => (actualChartCoordinateField b v r : Model 4))
      (b.left_inv hqb).symm).trans (actual_chart_coordinate_field_inverse b hb hbi v hbt)
  rw [hBField]
  unfold actualChartCoordinateField
  rw [_root_.VectorField.mpullback_apply]
  apply (actual_chart_mfderiv_isInvertible c hc hi hqc).inverse_apply_eq.mpr
  have he := mfderiv_comp_apply (b q) (hcat.mdifferentiableAt (by simp))
    (hBInv.mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b q)).symm v)
  rw [mfderiv_eq_fderiv] at he
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b.symm (b q)))).symm
      (fderiv ℝ (c ∘ b.symm) (b q)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b q))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b q)).symm v))) = _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply,b.left_inv hqb] at he
  exact he

omit [IsManifold (𝓡 4) ∞ M] in
theorem actual_two_chart_transition_direction_contMDiffAt
    (c b : OpenPartialHomeomorph M (Model 4))
    (hc : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ c c.source)
    (hb : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ b.symm b.target)
    (q : M) (hqc : q ∈ c.source) (hqb : q ∈ b.source) (v : Model 4) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (fun r => fderiv ℝ (c ∘ b.symm) (b r) v) q := by
  have hbt : b q ∈ b.target := b.map_source hqb
  have hBInv : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ b.symm (b q) :=
    (hbi _ hbt).contMDiffAt (b.open_target.mem_nhds hbt)
  have hcat : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ c (b.symm (b q)) := by
    rw [b.left_inv hqb]
    exact (hc q hqc).contMDiffAt (c.open_source.mem_nhds hqc)
  have hg : ContDiffAt ℝ ∞ (c ∘ b.symm) (b q) := (hcat.comp (b q) hBInv).contDiffAt
  have hdir : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (c ∘ b.symm) z v) (b q) :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact hdir.contMDiffAt.comp q ((hb q hqb).contMDiffAt (b.open_source.mem_nhds hqb))

run_cmd recordBoundary "ACTUAL_TWO_ORIGINAL_PHYSICAL_CHARTS_TANGENT_TRANSITION_END"
#print axioms actual_two_chart_coordinate_fields_transition
#print axioms actual_two_chart_transition_direction_contMDiffAt

end ActualTwoPhysicalChartTransition


section ActualRawNativeTensorCoverRead

def actualOriginalNativeTensorRawCoverRead
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro z
  exact if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart then
    let w : ASDAdjoint.OffAxisSource (G := G) n C.chart := ⟨z,hz⟩
    (C.fiberIsometry w).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((T (ASDAdjoint.coverPoint n C.chart w)).compContinuousLinearMap
        (fun _ => ASDAdjoint.coverTangent n C.chart w))
  else 0

theorem actual_original_native_tensor_raw_cover_read_apply
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) (v : Fin p → Model 4) :
    actualOriginalNativeTensorRawCoverRead E C p T z.val v =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint n C.chart z)
        (fun j => ASDAdjoint.coverTangent n C.chart z (v j))) := by
  classical
  dsimp only [actualOriginalNativeTensorRawCoverRead]
  rw [dite_eq_left z.property]
  rfl

theorem actual_original_native_tensor_raw_cover_read_zero_off_source
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (z : Model 4) (hz : z ∉ ASDAdjoint.OffAxisSource (G := G) n C.chart) :
    actualOriginalNativeTensorRawCoverRead E C p T z = 0 := by
  classical
  dsimp only [actualOriginalNativeTensorRawCoverRead]
  rw [dite_eq_right hz]

theorem actual_original_deck_preserves_off_axis_source
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (k : ℤ) (z : Model 4)
    (hz : z ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart) :
    ASDAdjoint.deckCoordinates n k z ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart := by
  refine ⟨C.deck_source k z hz.1,?_⟩
  rw [C.deck_base k z hz.1]
  exact hz.2

theorem actual_original_native_tensor_field_eval_transport
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q r : ASDGeometry.Complement G) (h : q = r) (v : Fin p → Model 4),
      T r v = (h ▸ T q v : ASDAdjoint.Fiber E r) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q r h v
  cases h
  rfl

theorem actual_original_native_tensor_raw_cover_read_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) :
    ∀ (k : ℤ) (z : Model 4) (v : Fin p → Model 4),
      actualOriginalNativeTensorRawCoverRead E C p T (ASDAdjoint.deckCoordinates n k z)
        (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates n k) z (v j)) =
      C.isotropy k (actualOriginalNativeTensorRawCoverRead E C p T z v) := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro k z v
  by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart
  · let Z : ASDAdjoint.OffAxisSource (G := G) n C.chart := ⟨z,hz⟩
    let W : ASDAdjoint.OffAxisSource (G := G) n C.chart :=
      ⟨ASDAdjoint.deckCoordinates n k z,actual_original_deck_preserves_off_axis_source E C k z hz⟩
    have hbase : ASDAdjoint.coverPoint n C.chart W = ASDAdjoint.coverPoint n C.chart Z := by
      apply Subtype.ext
      exact C.deck_base k z hz.1
    change actualOriginalNativeTensorRawCoverRead E C p T W.val
        (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates n k) Z.val (v j)) =
      C.isotropy k (actualOriginalNativeTensorRawCoverRead E C p T Z.val v)
    rw [actual_original_native_tensor_raw_cover_read_apply E C p T W,
      actual_original_native_tensor_raw_cover_read_apply E C p T Z]
    have hvec :
        (fun j => ASDAdjoint.coverTangent n C.chart W
          (fderiv ℝ (ASDAdjoint.deckCoordinates n k) Z.val (v j))) =
        (fun j => ASDAdjoint.coverTangent n C.chart Z (v j)) := by
      funext j
      have he := actual_original_cover_tangent_deck_transport E C k Z W rfl hbase (v j)
      rw [actual_native_tangent_transport_value G _ _ hbase.symm] at he
      exact he
    rw [hvec]
    rw [actual_original_native_tensor_field_eval_transport E p T _ _ hbase.symm]
    exact C.deck_fibers k Z W rfl hbase _
  · have hDz : ASDAdjoint.deckCoordinates n k z ∉ ASDAdjoint.OffAxisSource (G := G) n C.chart := by
      intro hD
      have he := actual_original_deck_preserves_off_axis_source E C (-k)
        (ASDAdjoint.deckCoordinates n k z) hD
      rw [actual_original_deck_coordinates_inverse] at he
      exact hz he
    rw [actual_original_native_tensor_raw_cover_read_zero_off_source E C p T _ hDz,
      actual_original_native_tensor_raw_cover_read_zero_off_source E C p T z hz]
    simp only [zero_apply,map_zero]

run_cmd recordBoundary "ACTUAL_NATIVE_TENSOR_RAW_ORIGINAL_COVER_READ_AND_ALL_INTEGER_DECK_LAW_END"
#print axioms actual_original_native_tensor_raw_cover_read_apply
#print axioms actual_original_native_tensor_raw_cover_read_zero_off_source
#print axioms actual_original_deck_preserves_off_axis_source
#print axioms actual_original_native_tensor_field_eval_transport
#print axioms actual_original_native_tensor_raw_cover_read_deck

end ActualRawNativeTensorCoverRead


theorem actual_original_descended_tensor_any_physical_chart_fields_contMDiffAt
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (b : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4))
      (_hb : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ b b.source)
      (_hbi : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ b.symm b.target)
      (q : ASDGeometry.Complement S.completion), q ∈ b.source →
      ∀ v : Fin p → Model 4,
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun r => (⟨r,actualOriginalCoverTensorDescend S hGeom s p theta r
          (fun j => actualChartCoordinateField b (v j) r)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) q := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  obtain ⟨L,hL,hLrange,hLzero⟩ :=
    actual_original_descended_tensor_compact_physical_zero_extension S hGeom s p theta hcompact hOff htheta
  intro b hb hbi q hqb v
  by_cases hImage : ∃ w0 : U, ASDAdjoint.coverPoint nu C.chart w0 = q
  · obtain ⟨w0,rfl⟩ := hImage
    let hP : Nonempty (ASDGeometry.Complement S.completion) := ⟨ASDAdjoint.coverPoint nu C.chart w0⟩
    obtain ⟨c,h0,_,hci,hi,hc,_,hcover⟩ :=
      actual_original_cover_local_physical_chart S.completion nu (Nat.ne_of_gt C.positive_order)
        C.chart hP w0
    have hqc : ASDAdjoint.coverPoint nu C.chart w0 ∈ c.source := by
      rw [← hcover w0 h0]
      exact c.map_target h0
    let psi : Fin p → ASDGeometry.Complement S.completion → Model 4 := fun j r =>
      fderiv ℝ (c ∘ b.symm) (b r) (v j)
    have hpsi : ∀ j, ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (psi j)
        (ASDAdjoint.coverPoint nu C.chart w0) := by
      intro j
      exact actual_two_chart_transition_direction_contMDiffAt c b hc hb hbi _ hqc hqb (v j)
    have hthetaAt : ContMDiffAt 𝓘(ℝ,Model 4)
        𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
        (fun w : U => theta w.val) w0 := by
      have ht : ContDiffAt ℝ ∞ theta w0.val :=
        (hsmooth w0.val w0.property.1).contDiffAt (C.uniformizing_open.mem_nhds w0.property.1)
      exact ht.contMDiffAt.comp w0 (contMDiff_subtype_val w0)
    have heval := actual_original_descended_tensor_chart_fields_contMDiffAt S hGeom s p theta htheta
      hP c hc hi hci w0 h0 psi hthetaAt hpsi
    apply heval.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hqc,b.open_source.mem_nhds hqb] with r hrc hrb
    have hfields (j : Fin p) : actualChartCoordinateField c (psi j r) r =
        actualChartCoordinateField b (v j) r :=
      actual_two_chart_coordinate_fields_transition c b hc hi hb hbi r hrc hrb (v j)
    simp only [hfields]
  · have hqL : q ∉ L := fun hq => hImage (hLrange hq)
    have hzero : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun r : ASDGeometry.Complement S.completion =>
          (⟨r,(0 : ASDAdjoint.Fiber S.bundle r)⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) q :=
      (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber S.bundle)) q
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hqL] with r hr
    rw [hLzero r hr]
    rfl

run_cmd recordBoundary "ACTUAL_DESCENDED_TENSOR_EVALUATION_IN_ANY_ORIGINAL_PHYSICAL_CHART_SMOOTH_END"
#print axioms actual_original_descended_tensor_any_physical_chart_fields_contMDiffAt


theorem actual_original_descended_tensor_other_raw_cover_read_smooth_off_axis
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s s2 : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    ContDiffOn ℝ ∞
      (actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s2) p
        (actualOriginalCoverTensorDescend S hGeom s p theta))
      (ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s2).chart) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let C2 := S.atlas.charts s2
  let U2 : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := S.completion) nu C2.chart,C2.offAxis_open⟩
  let T := actualOriginalCoverTensorDescend S hGeom s p theta
  intro z hz
  let w0 : U2 := ⟨z,hz⟩
  have hModelAt : ContMDiffAt 𝓘(ℝ,Model 4)
      𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
      (fun w : U2 => actualOriginalNativeTensorRawCoverRead S.bundle C2 p T w.val) w0 := by
    let hP : Nonempty (ASDGeometry.Complement S.completion) := ⟨ASDAdjoint.coverPoint nu C2.chart w0⟩
    obtain ⟨b,h0,_,hci,hbi,hb,_,hcover⟩ :=
      actual_original_cover_local_physical_chart S.completion nu (Nat.ne_of_gt C2.positive_order)
        C2.chart hP w0
    have hqb : ASDAdjoint.coverPoint nu C2.chart w0 ∈ b.source := by
      rw [← hcover w0 h0]
      exact b.map_target h0
    have hcomponents : ∀ alpha : Fin p → Fin 4,
        ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
          (fun w : U2 => actualOriginalNativeTensorRawCoverRead S.bundle C2 p T w.val
            (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j))) w0 := by
      intro alpha
      let v : Fin p → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j)
      have hsigma := actual_original_descended_tensor_any_physical_chart_fields_contMDiffAt
        S hGeom s p theta hsmooth hcompact hOff htheta b hb hbi _ hqb v
      let values : ∀ w : U2, ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint nu C2.chart w) :=
        fun w : U2 => T (ASDAdjoint.coverPoint nu C2.chart w)
          (fun j => actualChartCoordinateField b (v j) (ASDAdjoint.coverPoint nu C2.chart w))
      have hTotal : ContMDiffAt 𝓘(ℝ,Model 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun w : U2 => (⟨ASDAdjoint.coverPoint nu C2.chart w,values w⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) w0 :=
        hsigma.comp w0 (actual_original_cover_point_contMDiff S s2 w0)
      have hRead := actual_original_cover_adjoint_reading_contMDiffAt S s2 values w0 hTotal
      apply hRead.congr_of_eventuallyEq
      have hevent : ∀ᶠ w : U2 in 𝓝 w0, w.val ∈ b.target :=
        continuous_subtype_val.continuousAt.tendsto (b.open_target.mem_nhds h0)
      filter_upwards [hevent] with w hw
      change actualOriginalNativeTensorRawCoverRead S.bundle C2 p T w.val v =
        C2.fiberIsometry w (values w)
      rw [actual_original_native_tensor_raw_cover_read_apply S.bundle C2 p T w v]
      have hfields (j : Fin p) :
          actualChartCoordinateField b (v j) (ASDAdjoint.coverPoint nu C2.chart w) =
          ASDAdjoint.coverTangent nu C2.chart w (v j) := by
        have he := actual_physical_cover_coordinate_field S.completion nu C2.chart hP
          b hb hbi hci w hw (v j)
        rw [hcover w hw] at he
        exact he
      change C2.fiberIsometry w (T (ASDAdjoint.coverPoint nu C2.chart w)
          (fun j => ASDAdjoint.coverTangent nu C2.chart w (v j))) =
        C2.fiberIsometry w (T (ASDAdjoint.coverPoint nu C2.chart w)
          (fun j => actualChartCoordinateField b (v j) (ASDAdjoint.coverPoint nu C2.chart w)))
      exact congrArg (fun V => C2.fiberIsometry w (T (ASDAdjoint.coverPoint nu C2.chart w) V))
        (funext fun j => (hfields j).symm)
    have hReconstruct : ContMDiff
        𝓘(ℝ,(Fin p → Fin 4) → ASDAdjoint.AdjointModel)
        𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
        (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) p) :=
      (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) p).contDiff.contMDiff
    have hfull := hReconstruct.contMDiffAt.comp w0 (contMDiffAt_pi_space.mpr hcomponents)
    apply hfull.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro w
    exact (full_cover_tensor_reconstruct_exact p (actualOriginalNativeTensorRawCoverRead S.bundle C2 p T w.val)).symm
  have hs : ContMDiffAt 𝓘(ℝ,Model 4)
      𝓘(ℝ,ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ∞
      (actualOriginalNativeTensorRawCoverRead S.bundle C2 p T) z :=
    (contMDiffAt_subtype_iff (U := U2)
      (f := actualOriginalNativeTensorRawCoverRead S.bundle C2 p T) (x := w0)).mp hModelAt
  exact hs.contDiffAt.contDiffWithinAt

run_cmd recordBoundary "ACTUAL_DESCENDED_TENSOR_OTHER_ORIGINAL_COVER_RAW_READ_SMOOTH_OFF_AXIS_END"
#print axioms actual_original_descended_tensor_other_raw_cover_read_smooth_off_axis


theorem actual_original_uniformizing_map_continuousAt
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G n C) :
    ContinuousAt (ASDGeometry.uniformizingMap G n C) z := by
  have hc : ContinuousAt (C.chart : Model 4 → Completion.Ambient d)
      (ASDGeometry.normalUniformizingCoordinates n z) := C.chart.continuousAt hz
  exact hc.comp (ASDGeometry.normalUniformizingCoordinates_continuous n).continuousAt

theorem actual_original_native_tensor_raw_cover_read_zero_near_surface_point
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (L : Set (ASDGeometry.Complement G)) (hL : IsCompact L)
    (hzero : ∀ q ∉ L, T q = 0)
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G n C.chart)
    (hSurface : ASDGeometry.uniformizingMap G n C.chart z ∈ Set.range (Completion.surfaceMap d)) :
    actualOriginalNativeTensorRawCoverRead E C p T =ᶠ[𝓝 z] (fun _ => 0) := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let A : Set (Completion.Ambient d) := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) '' L
  have hA : IsCompact A := hL.image continuous_subtype_val
  have hzA : ASDGeometry.uniformizingMap G n C.chart z ∉ A := by
    rintro ⟨q,_,hq⟩
    apply q.property
    rw [hq]
    exact hSurface
  have hAvoid : ∀ᶠ x : Model 4 in 𝓝 z, ASDGeometry.uniformizingMap G n C.chart x ∉ A :=
    (actual_original_uniformizing_map_continuousAt G n C.chart z hz).tendsto
      (hA.isClosed.isOpen_compl.mem_nhds hzA)
  filter_upwards [hAvoid] with x hxA
  by_cases hx : x ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart
  · let w : ASDAdjoint.OffAxisSource (G := G) n C.chart := ⟨x,hx⟩
    have hqL : ASDAdjoint.coverPoint n C.chart w ∉ L := by
      intro hq
      exact hxA ⟨ASDAdjoint.coverPoint n C.chart w,hq,rfl⟩
    apply ContinuousMultilinearMap.ext
    intro v
    change actualOriginalNativeTensorRawCoverRead E C p T w.val v = 0
    rw [actual_original_native_tensor_raw_cover_read_apply E C p T w v,hzero _ hqL]
    change C.fiberIsometry w (0 : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint n C.chart w)) = 0
    exact (C.fiberIsometry w).map_zero
  · exact actual_original_native_tensor_raw_cover_read_zero_off_source E C p T x hx

theorem actual_original_native_tensor_raw_cover_read_smooth_full_source
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (L : Set (ASDGeometry.Complement G)) (hL : IsCompact L)
    (hzero : ∀ q ∉ L, T q = 0)
    (hoff : ContDiffOn ℝ ∞ (actualOriginalNativeTensorRawCoverRead E C p T)
      (ASDAdjoint.OffAxisSource (G := G) n C.chart)) :
    ContDiffOn ℝ ∞ (actualOriginalNativeTensorRawCoverRead E C p T)
      (ASDGeometry.uniformizingSource G n C.chart) := by
  classical
  intro z hz
  by_cases hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) n C.chart
  · exact ((hoff z hzOff).contDiffAt (C.offAxis_open.mem_nhds hzOff)).contDiffWithinAt
  · have hSurface : ASDGeometry.uniformizingMap G n C.chart z ∈ Set.range (Completion.surfaceMap d) := by
      by_contra hnot
      exact hzOff ⟨hz,hnot⟩
    have he := actual_original_native_tensor_raw_cover_read_zero_near_surface_point
      E C p T L hL hzero z hz hSurface
    exact ((contDiffAt_const (n := ∞)).congr_of_eventuallyEq he).contDiffWithinAt

theorem actual_original_native_tensor_orbifold_smooth_from_compact_raw_read
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (L : Set (ASDGeometry.Complement G)) (hL : IsCompact L)
    (hzero : ∀ q ∉ L, T q = 0)
    (hoff : ContDiffOn ℝ ∞ (actualOriginalNativeTensorRawCoverRead E C p T)
      (ASDAdjoint.OffAxisSource (G := G) n C.chart)) :
    ASDAdjoint.OrbifoldSmoothTensorInChart E C p T := by
  refine ⟨actualOriginalNativeTensorRawCoverRead E C p T,
    actual_original_native_tensor_raw_cover_read_smooth_full_source E C p T L hL hzero hoff,?_,?_⟩
  · intro z v
    exact actual_original_native_tensor_raw_cover_read_apply E C p T z v
  · intro k z _ v
    exact actual_original_native_tensor_raw_cover_read_deck E C p T k z v

run_cmd recordBoundary "ACTUAL_RAW_COVER_ZERO_NEAR_SURFACE_AND_FULL_ORIGINAL_CHART_EXTENSION_END"
#print axioms actual_original_uniformizing_map_continuousAt
#print axioms actual_original_native_tensor_raw_cover_read_zero_near_surface_point
#print axioms actual_original_native_tensor_raw_cover_read_smooth_full_source
#print axioms actual_original_native_tensor_orbifold_smooth_from_compact_raw_read


theorem actual_original_descended_tensor_all_original_orbifold_charts_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (htheta : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
      (actualOriginalCoverTensorDescend S hGeom s p theta) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨L,hL,_,hzero⟩ :=
    actual_original_descended_tensor_compact_physical_zero_extension S hGeom s p theta hcompact hOff htheta
  intro s2
  exact actual_original_native_tensor_orbifold_smooth_from_compact_raw_read S.bundle (S.atlas.charts s2) p
    (actualOriginalCoverTensorDescend S hGeom s p theta) L hL hzero
    (actual_original_descended_tensor_other_raw_cover_read_smooth_off_axis
      S hGeom s s2 p theta hsmooth hcompact hOff htheta)

run_cmd recordBoundary "ACTUAL_DESCENDED_TENSOR_SMOOTH_IN_ALL_ORIGINAL_ORBIFOLD_ATLAS_CHARTS_END"
#print axioms actual_original_descended_tensor_all_original_orbifold_charts_smooth


/- SAME actual original-core H1 sequence, now smooth in every native chart
and every ORIGINAL orbifold atlas chart. Finite native jets and native graph
convergence are subsequent obligations, not hypotheses or conclusions here. -/
theorem actual_original_core_invariant_cutoff_has_native_and_all_atlas_smooth_equivariant_approximants
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hchideck : ∀ j : ℤ, ∀ z, chi (ASDAdjoint.deckCoordinates nu j z) = chi z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    let mu := ((volume : Measure (Model 4)).withDensity fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)).restrict U
    let u := fun z => chi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z
    ∃ (L : Set (Model 4))
      (Theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      IsCompact L ∧ tsupport chi ⊆ L ∧ L ⊆ U ∧
      mu {z | ASDGeometry.normalProjection z = 0} = 0 ∧ MemLp u 2 mu ∧
      (∀ i : Fin 4, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
      (∀ n, ContDiff ℝ ∞ (Theta n) ∧ HasCompactSupport (Theta n) ∧
        tsupport (Theta n) ⊆ L ∧ tsupport (Theta n) ⊆ U \ {z | ASDGeometry.normalProjection z = 0} ∧
        MemLp (Theta n) 2 mu ∧
        (∀ i : Fin 4, MemLp (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) ∧
        (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
          Theta n (ASDAdjoint.deckCoordinates nu j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
          (S.atlas.charts s).isotropy j (Theta n z v)) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
          (actualOriginalCoverTensorDescend S hGeom s p (Theta n)) ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
          (actualOriginalCoverTensorDescend S hGeom s p (Theta n))) ∧
      Tendsto (fun n => eLpNorm (fun x => Theta n x - u x) 2 mu) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (Theta n) x (EuclideanSpace.basisFun (Fin 4) ℝ i) -
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 mu) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨L,Theta,hL,hchiL,hLU,haxis,hu,hdu,hTheta,hv,hd⟩ :=
    actual_original_core_invariant_cutoff_has_native_smooth_equivariant_approximants
      S hGeom s p k a chi hchi hchic hchiU hchideck
  refine ⟨L,Theta,hL,hchiL,hLU,haxis,hu,hdu,?_,hv,hd⟩
  intro n
  obtain ⟨hsm,hcomp,hTL,hdel,hLp,hdLp,hdeck,hnative,_⟩ := hTheta n
  have hOff : tsupport (Theta n) ⊆
      ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    intro z hz
    rw [actual_off_axis_source_eq]
    exact hdel hz
  exact ⟨hsm,hcomp,hTL,hdel,hLp,hdLp,hdeck,hnative,
    actual_original_descended_tensor_all_original_orbifold_charts_smooth S hGeom s p (Theta n)
      hsm.contDiffOn hcomp hOff hdeck⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SAME_H1_APPROXIMANTS_NATIVE_AND_ALL_ORIGINAL_ATLAS_SMOOTH_END"
#print axioms actual_original_core_invariant_cutoff_has_native_and_all_atlas_smooth_equivariant_approximants

end ActualNativeTensorSmoothDescent


end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
