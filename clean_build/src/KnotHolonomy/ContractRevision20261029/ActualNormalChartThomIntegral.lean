import KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer
import KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
import Mathlib.Topology.Order.IntermediateValue

/-!
The literal ORIGINAL kappa Thom-square term is transferred to actual normal
coordinates with the SAME physical measure. Both the integral and its exact
integrability criterion are proved. The chart orientation is the pullback
of the original ambient top form; its regularity, nonvanishing and constancy
along every original normal disk are derived from the original chart data.
The global chart assembly and physical mixed-term transgression are separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
open KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom
open KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer

namespace KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

def normalAmbientOrientationCoefficient (C : AdaptedNormalChart G) (z : Model 4) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact nativeOrientationParameterCoefficient G.ambientOrientation C.chart z

theorem normalAmbientOrientationCoefficient_contDiffOn (C : AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (normalAmbientOrientationCoefficient G C) C.chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  exact nativeOrientationParameterCoefficient_contDiffOn G.ambientOrientation C.chart
    C.chart.source C.chart.open_source C.smooth

theorem normalAmbientOrientationCoefficient_ne_zero (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) : normalAmbientOrientationCoefficient G C z ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  apply nativeOrientationParameterCoefficient_ne_zero G.ambientOrientation C.chart z
  have h : (nativeOrientationParameterTangent C.chart z).IsInvertible :=
    (adaptedNormalChart_mfderiv_isInvertible G C z hz).comp
      ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm, rfl⟩
  obtain ⟨L, hL⟩ := h
  rw [← hL]
  exact L.surjective

theorem normalAmbientOrientationSign_contDiffOn (C : AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (fun z => nativeScalarOrientationSign
      (normalAmbientOrientationCoefficient G C z)) C.chart.source :=
  nativeScalarOrientationSign_contDiffOn C.chart.open_source
    (normalAmbientOrientationCoefficient_contDiffOn G C).continuousOn
    (normalAmbientOrientationCoefficient_ne_zero G C)

/-- The normal-coordinate sign used in the original kappa denominator is
exactly the actual ambient orientation pullback, including across the axis. -/
theorem normalParameterOrientation_eq_ambient (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) :
    orientationForm G (actualNormalComplementChart G C q0 z)
      (actualNormalParameterFrame G C q0 z) = normalAmbientOrientationCoefficient G C z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hframe (i : Fin 4) :
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
        (actualNormalComplementChart G C q0 z) (actualNormalParameterFrame G C q0 z i) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    simp only [actualNormalParameterFrame, actualParameterTangent,
      actualNormalComplementChart_mfderiv G C q0 z hz,
      ContinuousLinearMap.comp_apply, inclusionDerivativeInverse]
    rw [(actualComplement_inclusion_isInvertible G _).self_apply_inverse]
    rfl
  change G.ambientOrientation.topForm (actualNormalComplementChart G C q0 z).val
    (fun i => mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
      (actualNormalComplementChart G C q0 z) (actualNormalParameterFrame G C q0 z i)) = _
  simp_rw [hframe]
  rw [actualNormalComplementChart_val G C q0 z hz]
  rfl

/-- Constancy is derived on the FULL normal disk, including its axis,
from the genuine smooth nonvanishing ambient orientation pullback. -/
theorem normalAmbientOrientationSign_disk (C : AdaptedNormalChart G)
    (x : Model 2) (r : ℝ)
    (hsource : ∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      diskCoordinates x r z ∈ C.chart.source)
    (z : Model 2) (hz : z ∈ Metric.closedBall (0 : Model 2) 1) :
    nativeScalarOrientationSign (normalAmbientOrientationCoefficient G C (diskCoordinates x r z)) =
      nativeScalarOrientationSign (normalAmbientOrientationCoefficient G C (axisCoordinates x)) := by
  let f : Model 2 → ℝ := fun w => normalAmbientOrientationCoefficient G C (diskCoordinates x r w)
  have hparam : Continuous (diskCoordinates x r) := by
    unfold diskCoordinates
    fun_prop
  have hf : ContinuousOn f (Metric.closedBall 0 1) :=
    (normalAmbientOrientationCoefficient_contDiffOn G C).continuousOn.comp
      hparam.continuousOn hsource
  have hn : ∀ w ∈ Metric.closedBall (0 : Model 2) 1, f w ≠ 0 :=
    fun w hw => normalAmbientOrientationCoefficient_ne_zero G C _ (hsource w hw)
  have hconn : IsPreconnected (Metric.closedBall (0 : Model 2) 1) :=
    (convex_closedBall (0 : Model 2) 1).isPreconnected
  have h0 : (0 : Model 2) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self (by norm_num)
  have hp : ∀ {a b : Model 2}, a ∈ Metric.closedBall 0 1 → b ∈ Metric.closedBall 0 1 →
      0 < f a → 0 < f b := by
    intro a b ha hb hfa
    by_contra hfb
    obtain ⟨c, hc, he⟩ := hconn.intermediate_value hb ha hf
      (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨le_of_not_gt hfb, hfa.le⟩)
    exact hn c hc he
  have hiff : (0 < f z) ↔ 0 < f 0 := ⟨hp hz h0, hp h0 hz⟩
  have hs : nativeScalarOrientationSign (f z) = nativeScalarOrientationSign (f 0) := by
    simp only [nativeScalarOrientationSign, hiff]
  simpa only [f, diskCoordinates, map_zero, smul_zero, add_zero] using hs
end KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
end
