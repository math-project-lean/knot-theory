import KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential

/-! A tensor continuous in genuine fixed original charts has a continuous
literal normal pullback off-axis. The proof uses the original normal
fiber map and actual covering derivative, with one fixed chart near each
point. It does not require smoothness of the tensor or a global selector. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantWeakSobolev
open NativeOrbifoldFiberChartContinuity NativeOrbifoldBaseDifferential
open NativeFixedChartTensorAssembly NativeCoverCoordinateDifferential

private theorem nativeNormalTensorCompositionContinuousAt {p : ℕ}
    {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : X → W →L[ℝ] W)
    (T : X → ContinuousMultilinearMap ℝ (fun _ : Fin p => V) W)
    (L : X → V →L[ℝ] V) (x : X)
    (hR : ContinuousAt R x) (hT : ContinuousAt T x) (hL : ContinuousAt L x) :
    ContinuousAt (fun y => (R y).compContinuousMultilinearMap
      ((T y).compContinuousLinearMap (fun _ : Fin p => L y))) x := by
  have hslots : ContinuousAt (fun y => (fun _ : Fin p => L y)) x :=
    continuousAt_pi.mpr (fun _ => hL)
  have hi : ContinuousAt (fun y => (T y).compContinuousLinearMap (fun _ : Fin p => L y)) x := by
    have hcomp := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin p => V) (fun _ : Fin p => V) W).cont
    exact (hcomp.continuousAt.comp hslots).clm_apply hT
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL
    ℝ (fun _ : Fin p => V) W W).continuous.continuousAt.comp hR).clm_apply hi

def actualNormalTensorModelComposition {p : ℕ}
    (R : AdjointModel →L[ℝ] AdjointModel)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (L : Model 4 →L[ℝ] Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  R.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _ => L))

theorem actualNormalTensorModelComposition_continuousAt {p : ℕ}
    {X : Type*} [TopologicalSpace X]
    (R : X → AdjointModel →L[ℝ] AdjointModel)
    (T : X → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (L : X → Model 4 →L[ℝ] Model 4) (x : X)
    (hR : ContinuousAt R x) (hT : ContinuousAt T x) (hL : ContinuousAt L x) :
    ContinuousAt (fun y => actualNormalTensorModelComposition (R y) (T y) (L y)) x := by
  exact nativeNormalTensorCompositionContinuousAt R T L x hR hT hL

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : Geometry E) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

theorem actualCoverCoordinates_fderiv_nativeChart (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (hz : coverPoint nu C.chart z ∈ (extChartAt (𝓡 4) a).source) (v : Model 4),
      fderiv ℝ (coverCoordinates E C a) z.val v =
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ
          (coverPoint nu C.chart z) (coverTangent nu C.chart z v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro hz v
  rw [coverCoordinates_fderiv_apply E C a z hz v]
  symm
  have hchart : coverPoint nu C.chart z ∈ (chartAt (Model 4) a).source := by
    simpa only [extChartAt_source] using hz
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 4) hchart]
  rfl

variable {p : ℕ} (T : CovariantTensor E p)
  (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
  (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
    f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
      (fun j => coverTangent nu C.chart z (v j))))

include heq in
theorem actualTensorLift_fixedChart (a : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ hz : coverPoint nu C.chart z ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a,
      actualNormalTensorModelComposition (actualOrbifoldFiberChartMap E J C a z)
        (nativeFixedChartModelTensor AdjointModel (V := Fiber E) a T (coverPoint nu C.chart z))
        (fderiv ℝ (coverCoordinates E C a) z.val) = f z.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz
  let q := coverPoint nu C.chart z
  let e := trivializationAt AdjointModel (Fiber E) a
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hzt := nativeTensorChartBase_tangent (n := 4) AdjointModel a q hz
  have hslot (v : Model 4) : et.symmL ℝ q (fderiv ℝ (coverCoordinates E C a) z.val v) =
      coverTangent nu C.chart z v := by
    rw [actualCoverCoordinates_fderiv_nativeChart E C a z hz.1 v]
    exact et.symmL_continuousLinearMapAt hzt _
  apply ContinuousMultilinearMap.ext
  intro v
  rw [heq z]
  change C.fiberIsometry z (e.symmL ℝ q (e.continuousLinearMapAt ℝ q
    (T q (fun j => et.symmL ℝ q (fderiv ℝ (coverCoordinates E C a) z.val (v j)))))) =
      C.fiberIsometry z (T q (fun j => coverTangent nu C.chart z (v j)))
  rw [e.symmL_continuousLinearMapAt hz.2]
  simp only [hslot]

include heq in
theorem actualTensorLift_continuousOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    (∀ a : ASDGeometry.Complement G,
      ContinuousOn (nativeFixedChartModelTensor AdjointModel (V := Fiber E) a T)
        (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)) →
      ContinuousOn f (OffAxisSource (G := G) nu C.chart) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hT
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) nu C.chart,C.offAxis_open⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun z : O => f z.val)
  rw [continuous_iff_continuousAt]
  intro z₀
  let a := coverPoint nu C.chart z₀
  have hbase : ContinuousAt (fun z : O => coverPoint nu C.chart z) z₀ :=
    (coverPoint_contMDiff E C).continuous.continuousAt (x := z₀)
  have hU := nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber E) a
  have haU := nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber E) a
  have hTa : ContinuousAt (nativeFixedChartModelTensor AdjointModel (V := Fiber E) a T) a :=
    (hT a).continuousAt (hU.mem_nhds haU)
  have hmodel : ContinuousAt (fun z : O =>
      nativeFixedChartModelTensor AdjointModel (V := Fiber E) a T (coverPoint nu C.chart z)) z₀ := by
    simpa only [Function.comp_def] using hTa.comp hbase
  have hD : ContinuousAt (fun z : O => fderiv ℝ (coverCoordinates E C a) z.val) z₀ :=
    ((coverCoordinates_contDiffAt E C a z₀ (mem_extChartAt_source a)).continuousAt_fderiv
      (by simp)).comp continuous_subtype_val.continuousAt
  have hR := actualOrbifoldFiberChartMap_continuousAt_center E J C z₀
  have hcomp := actualNormalTensorModelComposition_continuousAt
    (fun z : O => actualOrbifoldFiberChartMap E J C a z)
    (fun z : O => nativeFixedChartModelTensor AdjointModel (V := Fiber E) a T (coverPoint nu C.chart z))
    (fun z : O => fderiv ℝ (coverCoordinates E C a) z.val) z₀ hR hmodel hD
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hbase.eventually (hU.mem_nhds haU)] with z hz
  exact (actualTensorLift_fixedChart E J C T f heq a z hz).symm

#print axioms actualCoverCoordinates_fderiv_nativeChart
#print axioms actualTensorLift_fixedChart
#print axioms actualTensorLift_continuousOn

end KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
