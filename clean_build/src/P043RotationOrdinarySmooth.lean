import P043RotationOrdinary
import P036OriginalMetricJetBudget

/-! Smoothness of the actual original tensor in every unchanged ordinary
normalized chart. The proof expands the TRUE manifold derivative in one
fixed ambient chart, contracts the original physical tensor, and returns
to the original coefficient frame. It applies to every tensor rank. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinary
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P026OrdinaryCurvature

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)

theorem ordered_fixed_chart_expansion (β : ℝ)
    (p : Complement S.completion) (z : E4)
    (hz : z ∈ ordinarySource x d S β q a) (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z ∈ (extChartAt (𝓡 4) p).source →
    ordered x d n S R s q a z v =
      ∑ index : Fin r → Fin 4,
        (∏ j, (fderiv ℝ (actualCoordinates x d S q a p) z (v j)) (index j)) •
          actualOriginalCoordinates S.bundle
            (fun y => physicalTensor S R s y
              (fun j => nativeFixedChartField p (index j) y))
            (ordinaryPoint x d S q a z) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  rw [ordered_slots]
  have he : (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j)) =
      (fun j => ∑ i : Fin 4,
        (fderiv ℝ (actualCoordinates x d S q a p) z (v j)) i •
          nativeFixedChartField p i (ordinaryPoint x d S q a z)) := by
    funext j
    exact actualTangent_coordinate_sum x d S β q a p z hz (v j) hp
  rw [he, ContinuousMultilinearMap.map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [ContinuousMultilinearMap.map_smul_univ, map_smul]
  rfl

theorem ordered_apply_smoothAt (β : ℝ) (z : E4)
    (hz : z ∈ ordinarySource x d S β q a) (v : Fin r → E4) :
    ContDiffAt ℝ ∞ (fun y => ordered x d n S R s q a y v) z := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ordinaryPoint x d S q a
  let p := P z
  have hP := ordinaryPoint_contMDiffAt x d S β q a z hz
  have hp : p ∈ (extChartAt (𝓡 4) p).source := mem_extChartAt_source p
  have hcoord := actualCoordinates_contDiffAt x d S β q a p z hz hp
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (actualCoordinates x d S q a p)) z :=
    hcoord.fderiv_right (by simp)
  have hcomponent (index : Fin r → Fin 4) :
      ContDiffAt ℝ ∞
        (fun y => actualOriginalCoordinates S.bundle
          (fun b => physicalTensor S R s b
            (fun j => nativeFixedChartField p (index j) b)) (P y)) z := by
    have hT := nativeSmoothTensor_fixedChart_contraction_contMDiffAt AdjointModel
      (physicalTensor S R s) (physicalTensor_smooth S R s) p p
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp) index
    have hc := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint
      (fun b => physicalTensor S R s b
        (fun j => nativeFixedChartField p (index j) b)) p hT
    exact (hc.comp z hP).contDiffAt
  have hsum : ContDiffAt ℝ ∞
      (fun y => ∑ index : Fin r → Fin 4,
        (∏ j, (fderiv ℝ (actualCoordinates x d S q a p) y (v j)) (index j)) •
          actualOriginalCoordinates S.bundle
            (fun b => physicalTensor S R s b
              (fun j => nativeFixedChartField p (index j) b)) (P y)) z := by
    apply ContDiffAt.sum
    intro index _
    apply ContDiffAt.fun_smul _ (hcomponent index)
    apply contDiffAt_prod
    intro j _
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (index j)).contDiff.contDiffAt.comp z
      (hd.clm_apply contDiffAt_const)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(ordinarySource x d S β q a).isOpen.mem_nhds hz,
    hP.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 4) p)] with y hy hpy
  exact ordered_fixed_chart_expansion x d n S R s q a β p y hy v hpy

theorem ordered_smooth (β : ℝ) :
    ContDiffOn ℝ ∞ (ordered x d n S R s q a) (ordinarySource x d S β q a) := by
  intro z hz
  have h := (KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr (fun index : Fin r → Fin 4 =>
      ordered_apply_smoothAt x d n S R s q a β z hz
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))))
  have he : (fun y => KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r
      (fun index => ordered x d n S R s q a y
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) =
      ordered x d n S R s q a := by
    funext y
    exact KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor_reconstruct r _
  change ContDiffAt ℝ ∞ (fun y =>
    KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r
      (fun index => ordered x d n S R s q a y
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) z at h
  rw [he] at h
  exact h.contDiffWithinAt

#print axioms ordered_fixed_chart_expansion
#print axioms ordered_apply_smoothAt
#print axioms ordered_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinary
