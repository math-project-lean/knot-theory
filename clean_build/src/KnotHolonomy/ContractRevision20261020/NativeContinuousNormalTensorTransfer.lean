import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-! A continuous full-cover representative of the SAME canonical tensor
agrees at every off-axis point with its one global regular physical
representative. Actual metric-volume a.e. transfer is used on compact
covering balls, followed by continuity and positivity of Euclidean volume.
Thus the axis contract receives a pointwise statement, not an a.e. substitute. -/
noncomputable section
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeContinuousNormalTensorTransfer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeCanonicalNormalTensor NativeFixedChartTensorAssembly NativeContinuousTensorNormalLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeContinuousNormalTransferMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
local instance nativeContinuousNormalTransferBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem nativeNormalTensorPullback_continuousOn {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a : ASDGeometry.Complement S.completion,
      ContinuousOn (nativeFixedChartModelTensor AdjointModel (V := Fiber S.bundle) a T)
        (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)) →
      ContinuousOn (nativeNormalTensorPullback S s T)
        (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  exact actualTensorLift_continuousOn S.bundle S.adjoint (S.atlas.charts s) T
    (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) hT

include hS in
theorem actualContinuousCoverTensor_eq_regularPullback {p : ℕ} (s : Completion.Surface d)
    (T₀ T : CovariantTensor S.bundle p)
    (hAE : ∀ᵐ q ∂S.measure, T₀ q = T q)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hfAE : ∀ P : Set (Model 4), IsCompact P →
      P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
        f =ᵐ[volume.restrict P] nativeNormalTensorPullback S s T₀) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a : ASDGeometry.Complement S.completion,
      ContinuousOn (nativeFixedChartModelTensor AdjointModel (V := Fiber S.bundle) a T)
        (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)) →
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin p → Model 4),
        f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT z v
  let C := S.atlas.charts s
  let g := nativeNormalTensorPullback S s T
  have hg := nativeNormalTensorPullback_continuousOn S s T hT
  obtain ⟨r,hr,hPr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (C.offAxis_open.mem_nhds z.property)
  let P := Metric.closedBall z.val r
  have hP : IsCompact P := isCompact_closedBall z.val r
  have hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu C.chart :=
    fun y hy => (hPr hy).1
  have hTP := nativeNormalCover_ae_compact S hS (coverPoint nu C.chart z) s P hP hPU
    (fun q => T₀ q = T q) hAE
  have hae : f =ᵐ[volume.restrict P] g := by
    filter_upwards [hfAE P hP hPU,hTP] with y hy hyT
    obtain ⟨hyoff,hyEq⟩ := hyT
    apply ContinuousMultilinearMap.ext
    intro w
    change f y w = nativeNormalTensorPullback S s T y w
    rw [hy,nativeNormalTensorPullback_offAxis S s T₀ ⟨y,hyoff⟩,
      nativeNormalTensorPullback_offAxis S s T ⟨y,hyoff⟩,hyEq]
  have haeB : f =ᵐ[volume.restrict (Metric.ball z.val r)] g :=
    ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hae
  have hBoff : Metric.ball z.val r ⊆ OffAxisSource (G := S.completion) nu C.chart :=
    Metric.ball_subset_closedBall.trans hPr
  have heq := Measure.eqOn_open_of_ae_eq haeB Metric.isOpen_ball
    (hf.mono (Metric.ball_subset_closedBall.trans hPU)) (hg.mono hBoff)
      (Metric.mem_ball_self hr)
  rw [heq]
  exact nativeNormalTensorPullback_offAxis S s T z v

#print axioms nativeNormalTensorPullback_continuousOn
#print axioms actualContinuousCoverTensor_eq_regularPullback

end KnotHolonomy.ContractRevision20261020.NativeContinuousNormalTensorTransfer
