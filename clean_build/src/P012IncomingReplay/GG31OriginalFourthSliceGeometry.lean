/- P012 replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SelectedRegularNormalCoordinateClean
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012_GG31OriginalFourthSliceGeometry_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31OriginalFourthSliceGeometry_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31OriginalFourthSliceGeometry_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31OriginalFourthSliceGeometry_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31OriginalFourthSliceGeometry_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

local instance p012_GG31OriginalFourthSliceGeometry_local_6 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31OriginalFourthSliceGeometry_local_7 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (s : Completion.Surface d.disk)



/- The literal original native ODE clock uses the ordered Euclidean coordinate
directions, not a rotated or newly chosen frame. -/
theorem gg31NativeClockCoord (z : Model 4) (a : Fin 4 → ℝ) (i : Fin 4) :
    (nativeClockHomeomorph z a) i = z i + a i := by
  rw [← coordinateVertex_eq_nativeClockMap]
  unfold coordinateVertex
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

/- Actual ordered normal coordinates are the last two native directions. -/
theorem gg31NativeNormalCoords (w : Model 4) :
    (normalProjection w) 0 = w 2 ∧ (normalProjection w) 1 = w 3 := by
  constructor <;> simp [normalProjection, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.inner_single_left]

private theorem gg31NormalCoord2Dense : Dense {w : Model 4 | w (2 : Fin 4) ≠ 0} := by
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hw : w (2 : Fin 4) ≠ 0
  · exact ⟨w,hw,by simpa using hε⟩
  · let e : Model 4 := (EuclideanSpace.basisFun (Fin 4) ℝ) 2
    let v := w + (ε/2) • e
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one 2
    have hdist : dist v w < ε := by
      rw [dist_eq_norm]
      change ‖w + (ε/2) • e - w‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he, mul_one]
      linarith
    refine ⟨v,?_,?_⟩
    · change (w + (ε/2) • e) (2 : Fin 4) ≠ 0
      simp [e,PiLp.add_apply,PiLp.smul_apply,not_not.mp hw,
        show ε/2 ≠ 0 by linarith]
    · simpa [dist_comm] using hdist

/- The actual original affine selected-clock shift sends a real full box to
its positive fourth slice, preserving the third coordinate. Its regular
fourth-clock segments and the dense set of transverse third coordinate points
refer to the same genuine native axes. -/
theorem gg31OriginalFourthSlice (z : Model 4) (hz : normalProjection z = 0)
    (W : Set (Model 4)) (hW : IsOpen W) (hzW : z ∈ W) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    let N := fixedNativeBox z r
    let y := fun x t => nativeClockHomeomorph z
      (Function.update ((nativeClockHomeomorph z).symm x) (3 : Fin 4) t)
    let shift := fun x => y x (r/2)
    IsOpen N ∧ z ∈ N ∧ N ⊆ W ∧
    ContDiff ℝ ∞ shift ∧
    (∀ x ∈ N, (nativeClockHomeomorph z).symm x ∈ fixedClockBox r) ∧
    (∀ x ∈ N, ((nativeClockHomeomorph z).symm x) 3 ∈ Ioo (-r) r) ∧
    (∀ x, y x (((nativeClockHomeomorph z).symm x) 3) = x) ∧
    (∀ x ∈ N, shift x ∈ N ∧ normalProjection (shift x) ≠ 0) ∧
    (∀ x ∈ N, x (2 : Fin 4) ≠ 0 → ∀ t ∈ Ioo (-r) r,
      y x t ∈ N ∧ normalProjection (y x t) ≠ 0) ∧
    N ⊆ closure (N ∩ {x : Model 4 | x (2 : Fin 4) ≠ 0}) := by
  let χ := nativeClockHomeomorph z
  have hz0 : χ 0 = z := by simp [χ,nativeClockHomeomorph]
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((hW.preimage χ.continuous).mem_nhds (show χ 0 ∈ W from hz0 ▸ hzW))
  let r := min δ R
  have hr : 0 < r := lt_min hδ hR
  have hrR : r ≤ R := min_le_right _ _
  let N := fixedNativeBox z r
  let y := fun x t => χ (Function.update (χ.symm x) (3 : Fin 4) t)
  let shift := fun x => y x (r/2)
  have hN : IsOpen N := χ.isOpenMap _ Metric.isOpen_ball
  have hCenter : z ∈ N := ⟨0,Metric.mem_ball_self hr,hz0⟩
  have hSub : N ⊆ W := by
    rintro _ ⟨b,hb,rfl⟩
    exact hd (Metric.ball_subset_ball (min_le_left δ R) hb)
  have hsmall (x : Model 4) (hx : x ∈ N) : χ.symm x ∈ fixedClockBox r := by
    obtain ⟨b,hb,rfl⟩ := hx
    simpa [χ] using hb
  have hClockNorm (x : Model 4) (hx : x ∈ N) (i : Fin 4) : |(χ.symm x) i| < r := by
    have h' : ‖χ.symm x‖ < r := by simpa [fixedClockBox,Metric.mem_ball,dist_zero_right] using hsmall x hx
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hr).mp h' i
  have hLine (x : Model 4) (hx : x ∈ N) (t : ℝ) (ht : t ∈ Ioo (-r) r) : y x t ∈ N := by
    refine ⟨Function.update (χ.symm x) (3 : Fin 4) t,?_,rfl⟩
    change dist (Function.update (χ.symm x) (3 : Fin 4) t) 0 < r
    rw [dist_zero_right,pi_norm_lt_iff hr]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i = (3 : Fin 4)
    · subst i
      simpa only [Function.update_self] using (abs_lt.mpr ht : |t| < r)
    · rw [Function.update_of_ne hi]
      exact hClockNorm x hx i
  have hsame (x : Model 4) (i : Fin 4) : x i = z i + (χ.symm x) i := by
    simpa [χ] using gg31NativeClockCoord z (χ.symm x) i
  have hLineCoord (x : Model 4) (t : ℝ) (i : Fin 4) :
      y x t i = z i + Function.update (χ.symm x) (3 : Fin 4) t i :=
    gg31NativeClockCoord z _ i
  have hz3 : z 3 = 0 := by
    rw [← (gg31NativeNormalCoords z).2,hz]; rfl
  have hShiftR (x : Model 4) : normalProjection (shift x) ≠ 0 := by
    intro hzero
    have h3 : shift x (3 : Fin 4) = 0 := by
      rw [← (gg31NativeNormalCoords (shift x)).2,hzero]; rfl
    change y x (r/2) 3 = 0 at h3
    rw [hLineCoord,hz3,Function.update_self,zero_add] at h3
    linarith
  have hLineR (x : Model 4) (hx : x (2 : Fin 4) ≠ 0) (t : ℝ) :
      normalProjection (y x t) ≠ 0 := by
    intro hzero
    have h2 : y x t (2 : Fin 4) = 0 := by
      rw [← (gg31NativeNormalCoords (y x t)).1,hzero]; rfl
    rw [hLineCoord, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),← hsame] at h2
    exact hx h2
  let e₃ : Model 4 := (EuclideanSpace.basisFun (Fin 4) ℝ) 3
  let f₃ : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hSh : shift = fun x : Model 4 => x + ((r/2 + z 3) - f₃ x) • e₃ := by
    funext x
    ext i
    change y x (r/2) i = (x + ((r/2 + z 3) - x 3) • e₃) i
    rw [hLineCoord]
    by_cases hi : i = (3 : Fin 4)
    · subst i
      simp [e₃,PiLp.add_apply,PiLp.smul_apply]
      <;> ring
    · rw [Function.update_of_ne hi, ← hsame x i]
      simp [e₃,PiLp.add_apply,PiLp.smul_apply,hi]
  have hShSmooth : ContDiff ℝ ∞ shift := by
    rw [hSh]
    exact contDiff_id.add ((contDiff_const.sub f₃.contDiff).smul contDiff_const)
  refine ⟨r,hr,hrR,hN,hCenter,hSub,hShSmooth,hsmall,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact abs_lt.mp (hClockNorm x hx 3)
  · intro x
    change χ (Function.update (χ.symm x) (3 : Fin 4) ((χ.symm x) 3)) = x
    rw [Function.update_eq_self,χ.apply_symm_apply]
  · intro x hx
    exact ⟨hLine x hx (r/2) ⟨by linarith,by linarith⟩,hShiftR x⟩
  · intro x hx hx2 t ht
    exact ⟨hLine x hx t ht,hLineR x hx2 t⟩
  · exact gg31NormalCoord2Dense.open_subset_closure_inter hN

#print axioms gg31NativeClockCoord
#print axioms gg31NativeNormalCoords
#print axioms gg31OriginalFourthSlice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
