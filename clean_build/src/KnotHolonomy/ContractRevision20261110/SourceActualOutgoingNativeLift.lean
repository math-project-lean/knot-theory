import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNativeNormalLift
import KnotHolonomy.ContractRevision20261110.SourceNativeLiftCoordinates
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! An actual native outgoing normal-cover lift into the SAME original
S.atlas chart. The ordinary base map is the literal original end tube;
normal q_n is radius-preserving. Whole-axis continuity and exact physical
projection are supplied, and full smoothness is proved off the axis.
Full-axis smoothness/local inverse remains a subsequent metric obligation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualOutgoingNativeLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open SourceOriginalOutgoingNormalRatio SourceNativeComplexCover SourceNativeLiftCoordinates
open SourceOriginalOutgoingNativeNormalLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def originalOutgoingOrdinaryCoordinates (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) : Model 4 :=
  originalEndTubeChartMap S.completion
    (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) true z hz
    (q.1,Complex.orthonormalBasisOneI.repr q.2)

theorem originalOutgoingOrdinaryCoordinates_smoothAt (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ)
    (hq : q∈originalOutgoingComplexChartSource S.completion
      (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz) :
    ContDiffAt ℝ ∞ (originalOutgoingOrdinaryCoordinates S z hz) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)
  have hc : ContMDiffAt 𝓘(ℝ,Model 2 × ℂ) 𝓘(ℝ,Model 4) ∞
      (fun q => C.chart.symm (originalOutgoingComplexParameter (d := d) z hz q)) q :=
    hi.comp q (originalOutgoingComplexParameter_smooth S.completion z hz).contMDiffAt
  exact hc.contDiffAt

def originalOutgoingCoveredCoordinates (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) : Model 4 :=
  originalOutgoingOrdinaryCoordinates S z hz (q.1,nativeComplexCover nu q.2)

theorem originalOutgoingCoveredCoordinates_continuousAt (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ)
    (hq : (q.1,nativeComplexCover nu q.2)∈originalOutgoingComplexChartSource S.completion
      (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz) :
    ContinuousAt (originalOutgoingCoveredCoordinates S z hz) q :=
  ContinuousAt.comp (g := originalOutgoingOrdinaryCoordinates S z hz)
    (f := fun p : Model 2 × ℂ => (p.1,nativeComplexCover nu p.2)) (x := q)
    (originalOutgoingOrdinaryCoordinates_smoothAt S z hz _ hq).continuousAt
    (continuousAt_fst.prodMk ((nativeComplexCover_continuous nu).continuousAt.comp continuousAt_snd))

theorem originalOutgoingCoveredCoordinates_smoothAt (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) (hqw : q.2≠0)
    (hq : (q.1,nativeComplexCover nu q.2)∈originalOutgoingComplexChartSource S.completion
      (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz) :
    ContDiffAt ℝ ∞ (originalOutgoingCoveredCoordinates S z hz) q :=
  (originalOutgoingOrdinaryCoordinates_smoothAt S z hz _ hq).comp q
    (contDiffAt_fst.prodMk ((nativeComplexCover_smoothAt nu hqw).comp q contDiffAt_snd))

def actualOutgoingNativeLift (hnu : 0<nu) (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) : Model 4 :=
  normalFirstSplit.symm
    (Complex.orthonormalBasisOneI.repr (actualOutgoingNativeNormalLift S hnu z hz q),
      baseCoordinates (originalOutgoingCoveredCoordinates S z hz q))

theorem actualOutgoingNativeLift_normal_readback (hnu : 0<nu)
    (z : Model 2) (hz : 0<z 1) (q : Model 2 × ℂ) :
    normalProjection (actualOutgoingNativeLift S hnu z hz q)=
      Complex.orthonormalBasisOneI.repr (actualOutgoingNativeNormalLift S hnu z hz q) :=
  normalFirstSplit_symm_normal _ _

theorem actualOutgoingNativeLift_normal_ne_zero
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) (hq : q.2≠0) :
    normalProjection (actualOutgoingNativeLift S hnu z hz q)≠0 := by
  rw [actualOutgoingNativeLift_normal_readback]
  exact fun h => actualOutgoingNativeNormalLift_ne_zero S hS hPositive hnu z hz q hq
    (Complex.orthonormalBasisOneI.repr.injective (by simpa only [map_zero] using h))

theorem actualOutgoingNativeLift_coordinates (hnu : 0<nu)
    (z : Model 2) (hz : 0<z 1) (q : Model 2 × ℂ)
    (hL : nativeComplexCover nu (actualOutgoingNativeNormalLift S hnu z hz q)=
      originalOutgoingNormalFamily S.completion
        (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz
        (q.1,nativeComplexCover nu q.2)) :
    normalUniformizingCoordinates nu (actualOutgoingNativeLift S hnu z hz q)=
      originalOutgoingCoveredCoordinates S z hz q := by
  rw [actualOutgoingNativeLift,normalUniformizingCoordinates_split,
    originalNormalCover_complex_readback,hL]
  have hn : Complex.orthonormalBasisOneI.repr
      (originalOutgoingNormalFamily S.completion
        (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz
        (q.1,nativeComplexCover nu q.2))=
      normalProjection (originalOutgoingCoveredCoordinates S z hz q) :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply _
  rw [hn]
  have h := normalFirstSplit.symm_apply_apply (originalOutgoingCoveredCoordinates S z hz q)
  rw [normalFirstSplit_apply] at h
  exact h

theorem actualOutgoingNativeLift_original_atlas (hS : S.GeometryConditions)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1) (q : Model 2 × ℂ)
    (hq : (q.1,nativeComplexCover nu q.2)∈originalOutgoingComplexChartSource S.completion
      (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz)
    (hL : nativeComplexCover nu (actualOutgoingNativeNormalLift S hnu z hz q)=
      originalOutgoingNormalFamily S.completion
        (S.metricData.normalCharts (surfaceEndPoint (d := d) true z)) z hz
        (q.1,nativeComplexCover nu q.2)) :
    actualOutgoingNativeLift S hnu z hz q∈uniformizingSource S.completion nu
      (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart ∧
    uniformizingMap S.completion nu (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart
      (actualOutgoingNativeLift S hnu z hz q)=
      originalOutgoingComplexParameter (d := d) z hz (q.1,nativeComplexCover nu q.2) := by
  rw [hS.atlasReduction.1 (surfaceEndPoint (d := d) true z)]
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  have hcoords := actualOutgoingNativeLift_coordinates S hnu z hz q hL
  constructor
  · change normalUniformizingCoordinates nu (actualOutgoingNativeLift S hnu z hz q)∈C.chart.source
    rw [hcoords]
    exact C.chart.map_target hq
  · change C.chart (normalUniformizingCoordinates nu (actualOutgoingNativeLift S hnu z hz q))=_
    rw [hcoords]
    exact C.chart.right_inv hq

theorem actualOutgoingNativeLift_original_offAxis
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1) (q : Model 2 × ℂ)
    (hq : q.2≠0)
    (hsource : actualOutgoingNativeLift S hnu z hz q∈uniformizingSource S.completion nu
      (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart) :
    actualOutgoingNativeLift S hnu z hz q∈ASDAdjoint.OffAxisSource (G := S.completion) nu
      (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart :=
  KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere.actualOffAxisSource_mem_of_normalProjection_ne_zero
    S.completion nu _ _ hsource
    (actualOutgoingNativeLift_normal_ne_zero S hS hPositive hnu z hz q hq)

theorem exists_actualOutgoingNativeLift_neighborhood
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1) :
    ∃ r : ℝ, 0<r ∧
      ContDiffOn ℝ ∞ (actualOutgoingNativeLift S hnu z hz)
        ((Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r)∩{q | q.2≠0}) ∧
      ContinuousOn (actualOutgoingNativeLift S hnu z hz)
        (Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r) ∧
      ∀ q∈Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r,
        actualOutgoingNativeLift S hnu z hz q∈uniformizingSource S.completion nu
          (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart ∧
        uniformizingMap S.completion nu (S.atlas.charts (surfaceEndPoint (d := d) true z)).chart
          (actualOutgoingNativeLift S hnu z hz q)=
          originalOutgoingComplexParameter (d := d) z hz (q.1,nativeComplexCover nu q.2) := by
  obtain ⟨r,hr,hcover,hnorm,hLsm,hLcont,hdom⟩ :=
    exists_actualOutgoingNativeNormalLift_neighborhood S hS hPositive hnu z hz
  let B : Set (Model 2 × ℂ) := Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r
  have hB : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hP : IsOpen (B∩{q : Model 2 × ℂ | q.2≠0}) :=
    hB.inter (isOpen_ne.preimage continuous_snd)
  refine ⟨r,hr,?_,?_,?_⟩
  · intro q hq
    have hN : ContDiffAt ℝ ∞
        (fun p => Complex.orthonormalBasisOneI.repr (actualOutgoingNativeNormalLift S hnu z hz p)) q :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp q
        (hLsm.contDiffAt (hP.mem_nhds hq))
    have hT : ContDiffAt ℝ ∞
        (fun p => baseCoordinates (originalOutgoingCoveredCoordinates S z hz p)) q :=
      originalBaseCoordinates_smooth.contDiffAt.comp q
        (originalOutgoingCoveredCoordinates_smoothAt S z hz q hq.2 (hdom q hq.1))
    exact (normalFirstSplit.symm.contDiff.contDiffAt.comp q (hN.prodMk hT)).contDiffWithinAt
  · intro q hq
    have hN : ContinuousWithinAt
        (fun p => Complex.orthonormalBasisOneI.repr (actualOutgoingNativeNormalLift S hnu z hz p)) B q :=
      Complex.orthonormalBasisOneI.repr.continuous.continuousAt.comp_continuousWithinAt (hLcont q hq)
    have hT : ContinuousAt
        (fun p => baseCoordinates (originalOutgoingCoveredCoordinates S z hz p)) q :=
      originalBaseCoordinates_smooth.continuous.continuousAt.comp
        (originalOutgoingCoveredCoordinates_continuousAt S z hz q (hdom q hq))
    exact normalFirstSplit.symm.continuous.continuousAt.comp_continuousWithinAt
      (hN.prodMk hT.continuousWithinAt)
  · intro q hq
    exact actualOutgoingNativeLift_original_atlas S hS hnu z hz q (hdom q hq) (hcover q hq)

end KnotHolonomy.ContractRevision20261110.SourceActualOutgoingNativeLift
