import FiniteBranch036
import ChartProductDet036
import ZeroPatch036
import ScaledDerivative036
import SegmentPotential036
import ProjectedHomotopy036
import DualSpan036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import P040SigmaTE12Call
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import MakeScalar036
import LineField036
import ThreeTest036
import TraceSlots036
import InnerTrace036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import PairSign036
import SmoothHarmonic036
import TraceMetric036
import TraceDensity036
import SplittingColumns036
import ChartConeLift036
import FlatTargetPosting036
import FlatSourcePosting036
import FlatPostedDerivative036
import Helmholtz036
import P040NE02SignedCount
import NativeGradient
import RadialPositive
import RadialMetric
import ZeroTags036
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import SectionCoordinates036
import ChartCoefficient036
import OutgoingPosting
import FullEndStar
import NativePack
import ReadOperator
import IncomingPosting
import RegularDetection
import RegularEndExtension
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import PhysicalTrace
import OrdinaryFirst
import CylinderRanks
import AddedFirst
import CenterDerivative036
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import FixedInverse036
import EndRawFirst
import AddedStar
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 11900
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Knot036.Recolour
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.NativeGraph Knot036.Cutoff
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open NativePositiveWeights NativeFiniteJets NativeCompactCore
open P053N12OriginalChannelDifferential I13OriginalNormalizedConjugation
open P043ChannelMeasureTransport

universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V W : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℝ (W i)]
  {g : NativeMetricData A} {L : NativeAtlasLaws A}

structure Paint {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
    (g : NativeMetricData A) (L : NativeAtlasLaws A) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] where
  B : NativeAdjointData A V
  laws : NativeAdjointLaws A L V B
  C : LocalConnectionCoefficients A V
  hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i)
  hL : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)
  first : ActualFirstCovariantArrowLaw B C
  T : ∀ p, NativeOrderedTensorData A V B p
  R : NativeAlternatingTensorData A V B 2
  H : NativeHodgeTwoData A V
  hH : NativeHodgeTwoLaws A V B R H
  colour_zero : ∀ i z a b, C.coefficient i z a b = 0
  connection : ∀ i z a b, C.christoffel i z a b = P026LC.nativeLC A g i z a b

variable (P : Paint g L V) (Q : Paint g L W)
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (h4 : A.dimension = 4) (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (w : BaseWeight A)

def channel : OriginalNativeAnalyticChannel where
  Base := M
  atlas := A
  dimension_four := h4
  atlasLaws := L
  colour := V
  adjoint := P.B
  connection := P.C
  metric := g
  reference_smooth := P.hC
  lc_smooth := P.hL
  actual_first_covariant := P.first
  measure := μ
  ordered := P.T
  alternating2 := P.R
  hodge := P.H
  hodgeLaws := P.hH
  weight := w

local notation "D" => channel P h4 μ w
local notation "E" => channel Q h4 μ w
variable (e : ∀ i, V i ≃ₗᵢ[ℝ] W i)

theorem source_norm (s : (D).SourceCore) (t : (E).SourceCore)
    (h : ∀ i z, z ∈ A.domain i → ∀ v, t.val i z v = e i (s.val i z v)) :
    ‖(E).sourceInsertion 0 t‖ = ‖(D).sourceInsertion 0 s‖ := by
  have he : sourceEnergy (E) 0 t = sourceEnergy (D) 0 s := by
    funext p
    obtain ⟨i,z,hz,rfl⟩ := A.covers p
    have h1 := source_zero_energy (E) t i z hz
    have h2 := source_zero_energy (D) s i z hz
    refine h1.trans (Eq.trans ?_ h2.symm)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a => ‖a‖ ^ 2) (h i z hz ![Geometry.GG37.nativeMetricFrame A g i z j]) |>.trans
      (congrArg (fun r : ℝ => r ^ 2) ((e i).norm_map _))
  have hh : ‖(E).sourceInsertion 0 t‖ ^ 2 = ‖(D).sourceInsertion 0 s‖ ^ 2 := by
    rw [source_norm_sq_integral,source_norm_sq_integral,he]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem target_norm (s : (D).TargetCore) (t : (E).TargetCore)
    (h : ∀ i z, z ∈ A.domain i → t.1.val i z Fin.elim0 = e i (s.1.val i z Fin.elim0) ∧
      ∀ v, t.2.val.val i z v = e i (s.2.val.val i z v)) :
    ‖(E).targetInsertion 0 t‖ = ‖(D).targetInsertion 0 s‖ := by
  have he : targetEnergy (E) 0 t = targetEnergy (D) 0 s := by
    funext p
    obtain ⟨i,z,hz,rfl⟩ := A.covers p
    have h1 := target_zero_energy (E) t i z hz
    have h2 := target_zero_energy (D) s i z hz
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine congrArg₂ (· + ·) ?_ (congrArg (fun a : ℝ => (1 / 2 : ℝ) * a) ?_)
    · exact (congrArg (fun a => ‖a‖ ^ 2) (h i z hz).1).trans
        (congrArg (fun r : ℝ => r ^ 2) ((e i).norm_map _))
    apply Finset.sum_congr rfl
    intro j _
    let F := Geometry.GG37.nativeMetricFrame A g i z
    exact (congrArg (fun a => ‖a‖ ^ 2) ((h i z hz).2 ![F (j 0), F (j 1)])).trans
      (congrArg (fun r : ℝ => r ^ 2) ((e i).norm_map _))
  have hh : ‖(E).targetInsertion 0 t‖ ^ 2 = ‖(D).targetInsertion 0 s‖ ^ 2 := by
    rw [target_norm_sq_integral,target_norm_sq_integral,he]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

#print axioms Paint
#print axioms channel
#print axioms source_norm
#print axioms target_norm
end Knot036.Recolour
end
