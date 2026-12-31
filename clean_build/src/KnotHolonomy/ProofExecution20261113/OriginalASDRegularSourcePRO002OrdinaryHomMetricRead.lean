import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeOrdinaryBodyRead
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead

/-- The original anchored metric frame is the actual tangent return of its
smooth metric coefficient vector. This uses the same chart and tangent bundle. -/
theorem same_metric_frame_is_its_anchored_tangent_return
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric M) (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    ChartSmoothMetricFrame.nativeFrame g a z i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ
        ((extChartAt (𝓡 n) a).symm z) (ChartSmoothMetricFrame.frameCoeff g a z i) := by
  let c := extChartAt (𝓡 n) a
  let q := c.symm z
  let t := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hq : q ∈ (chartAt (Model n) a).source := by
    simpa only [c, q, extChartAt_source] using c.map_target hz
  have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hq
  rw [(𝓡 n).range_eq_univ, mfderivWithin_univ] at ht
  have hcf (j : Fin n) : chartFrame a z j =
      t.symmL ℝ q (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    rw [ht]
    change chartFrame a z j =
      mfderiv (𝓡 n) (𝓡 n) c.symm (c q) (EuclideanSpace.basisFun (Fin n) ℝ j)
    rw [show c q = z from c.right_inv hz]
    rfl
  change (∑ j : Fin n, (ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j •
    chartFrame a z j) = _
  calc
    (∑ j : Fin n, (ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j •
      chartFrame a z j) =
        ∑ j : Fin n, t.symmL ℝ q
          ((ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j •
            EuclideanSpace.basisFun (Fin n) ℝ j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hcf j]
      exact ((t.symmL ℝ q).map_smul _ _).symm
    _ = t.symmL ℝ q (∑ j : Fin n,
        (ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j •
          EuclideanSpace.basisFun (Fin n) ℝ j) := (map_sum (t.symmL ℝ q) _ _).symm
    _ = _ := congrArg (t.symmL ℝ q) (by
      simpa only [EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ChartSmoothMetricFrame.frameCoeff g a z i))

variable {K : Representative} {disk : ImmersedDisk K}
local notation "Ad" => ASDAdjoint.AdjointModel
abbrev ActualHomMetricCoordinates := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ Ad) 1)

/-- These are the existing operator-norm instances, named once to avoid
reconstructing the nested Hom instances at every smoothness application. -/
local instance : NormedAddCommGroup (Model 4 →L[ℝ] Ad) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Model 4 →L[ℝ] Ad) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup
    ((Model 4 →L[ℝ] Ad) →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ
    ((Model 4 →L[ℝ] Ad) →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedSpace

/-- The actual finite-dimensional smooth map from an anchored Hom read to
the same metric-normalized rank-one read. No frame measurability is used. -/
def actualHomMetricRead (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) (z : Model 4) :
    (Model 4 →L[ℝ] Ad) →L[ℝ] ActualHomMetricCoordinates := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  exact LinearMap.toContinuousLinearMap
    { toFun H := WithLp.toLp 2 (fun i => inner ℝ
        (H (ChartSmoothMetricFrame.frameCoeff g a z (i.1 0)))
        ((stdOrthonormalBasis ℝ Ad) i.2))
      map_add' H J := by
        apply PiLp.ext
        intro i
        simp only [add_apply, inner_add_left,
          PiLp.add_apply]
      map_smul' c H := by
        apply PiLp.ext
        intro i
        simp only [smul_apply, real_inner_smul_left,
          PiLp.smul_apply, RingHom.id_apply, smul_eq_mul] }

theorem actualHomMetricRead_smooth (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    ContDiffOn ℝ ∞ (fun z : Model 4 => (actualHomMetricRead G g a z :
      (Model 4 →L[ℝ] Ad) →L[ℝ] ActualHomMetricCoordinates)) (extChartAt (𝓡 4) a).target := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  apply contDiffOn_clm_apply.mpr
  intro H
  apply contDiffOn_euclidean.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun z => inner ℝ
    (H (ChartSmoothMetricFrame.frameCoeff g a z (i.1 0)))
      ((stdOrthonormalBasis ℝ Ad) i.2)) _
  exact (H.contDiff.comp_contDiffOn
    (ChartSmoothMetricFrame.frameCoeff_smooth g a (i.1 0))).inner ℝ contDiffOn_const

/-- This formula identifies the original CFC-normalized read of every
rank-one tensor with its actual anchored Hom read and the same smooth metric
coefficient map. It is not a native-domain admission theorem. -/
theorem same_original_rank_one_metric_read_has_its_actual_hom_formula
    (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
    (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (T : ASDAdjoint.CovariantTensor E 1)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
    let q := (extChartAt (𝓡 4) a).symm z
    AdjointTensorChartReadout.localReadout E J g a (stdOrthonormalBasis ℝ Ad) T z =
      actualHomMetricRead G g a z
        (((trivializationAt Ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q).comp
          (((continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)) (T q)).comp
            ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q))) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a T z hz q
  apply PiLp.ext
  intro i
  rw [AdjointTensorChartReadout.localReadout_full_value]
  change inner ℝ
    ((trivializationAt Ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
      (T q (fun j => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j))))
      ((stdOrthonormalBasis ℝ Ad) i.2) =
    inner ℝ
      ((trivializationAt Ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q
        ((continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)) (T q)
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q
            (ChartSmoothMetricFrame.frameCoeff g a z (i.1 0)))))
      ((stdOrthonormalBasis ℝ Ad) i.2)
  rw [← same_metric_frame_is_its_anchored_tangent_return g a z hz.1 (i.1 0),
    continuousMultilinearCurryFin1_apply]
  apply congrArg (fun v : ASDAdjoint.Fiber E q => inner ℝ
    ((trivializationAt Ad (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q v)
      ((stdOrthonormalBasis ℝ Ad) i.2))
  apply congrArg (T q)
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  simp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
