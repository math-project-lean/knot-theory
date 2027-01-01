import FiniteBranch036
import ChartProductDet036
import ZeroPatch036
import ScaledDerivative036
import EndControl036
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
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12500
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas P043N01
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "N" => ActualIncomingNativeCap x d
local notation "O" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "r₁" => endHeight x d
local notation "r₂" => actualOutgoingNativeEndHeight x d n hn
local notation "π₁" => physicalProjection x d n
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor B t (-t)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d n hn S anchor B hS t (-t)
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B

theorem onto_in : Surjective (π₁) := by
  intro p
  obtain ⟨z,hz⟩ := P043IncomingPhysicalProjection.projection_surjective n x d p
  refine ⟨(radialHomeomorph x d).symm z,?_⟩
  rw [physicalProjection,Homeomorph.apply_symm_apply]
  exact hz

theorem in_continuous (t : ℝ) : Continuous (fun p => ((W₁) t).val (π₁ p)) := by
  letI := c₁
  simp_rw [P043IncomingPhysicalWeight.weight_original_readback]
  exact (P043N01CapWeights.Incoming.value_smooth x d n hn S anchor B t (-t)).continuous

theorem out_continuous (t : ℝ) : Continuous (fun p => ((W₂) t).val (π₂ p)) := by
  letI := c₂
  simp_rw [P043OutgoingPhysical.weight_original_readback]
  exact (P043N01CapWeights.Outgoing.value_smooth x d n hn S hS anchor B t (-t)).continuous

theorem in_exp (t : ℝ) (p : N) (hp : 0 < r₁ p) :
    ((W₁) t).val (π₁ p) = Real.exp (t*r₁ p) := by
  letI := c₁
  have hg : 0<B.gamma := B.gamma_pos
  rw [P043IncomingPhysicalWeight.weight_original_readback]
  obtain ⟨v,rfl⟩ := Quotient.exists_rep p
  rcases v with a | q
  · have ha : 0 < endHeight x d (capPoint x d a) := hp
    rw [endHeight_cap] at ha
    exact (lt_irrefl _ ha).elim
  change 0 < endHeight x d (tailPoint x d q) at hp
  rw [endHeight_tail] at hp
  have hq : 0 < q.2.val := (lt_max_iff.mp hp).resolve_left (lt_irrefl 0)
  let y : ShortTail B.gamma := (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans hq⟩)
  have he : tailPoint x d q =
      shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le y :=
    (shortTailPosting_value x d B.gamma B.gamma_pos B.gamma_lt_width.le y).symm
  change P043N01CapWeights.Incoming.value x d n hn S anchor B t (-t) (tailPoint x d q) =
    Real.exp (t*(endHeight x d (tailPoint x d q)))
  rw [endHeight_tail,max_eq_right hq.le,he,P043N01CapWeights.Incoming.value_posted x d n hn
    S anchor B t (-t) y (by change -5*B.gamma/6 ≤ q.2.val; linarith only [hg,hq])]
  rw [signedCylinderValue_cap_outward hg t (-t) (show 0 ≤ y.2.val from hq.le),neg_neg]

theorem out_exp (t : ℝ) (p : O) (hp : 0 < r₂ p) :
    ((W₂) t).val (π₂ p) = Real.exp (t*r₂ p) := by
  letI := c₂
  have hg : 0<B.gamma := B.gamma_pos
  rw [P043OutgoingPhysical.weight_original_readback]
  have hp' : p ∈ actualOutgoingNativeEndHeight x d n hn ⁻¹' Ioi (0:ℝ) := hp
  rw [actualOutgoingNativeEndHeight_superlevel x d n hn 0 le_rfl] at hp'
  obtain ⟨q,hq,rfl⟩ := hp'
  change 0 < q.2.val at hq
  let y : OutgoingBoundary x d n × ↥(gg40SignedTailTime B.gamma) :=
    (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans hq⟩)
  have he : actualOutgoingNativeClosedTailMap x d n hn q =
      outgoingTailPosting x d n hn S anchor B hS y :=
    (outgoingTailPosting_value x d n hn S anchor B hS y).symm
  rw [actualOutgoingNativeEndHeight_on_closedTail,he,P043N01CapWeights.Outgoing.value_posted x d n hn
    S hS anchor B t (-t) y (by change -5*B.gamma/6 ≤ q.2.val; linarith only [hg,hq])]
  rw [signedCylinderValue_cap_outward hg t (-t) (show 0 ≤ y.2.val from hq.le),neg_neg]

theorem ratio_in (t b : ℝ) (ht : t ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, (((W₁) b).val y)⁻¹ * ((W₁) t).val y ≤ K :=
  end_ratio π₁ r₁ (fun t => ((W₁) t).val) (endHeight_sublevel_compact x d 0)
    (fun t p => ((W₁) t).pos _) (in_continuous x d n hn S anchor B)
    (in_exp x d n hn S anchor B) (onto_in x d n) t b ht

theorem ratio_out (t b : ℝ) (ht : t ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, (((W₂) b).val y)⁻¹ * ((W₂) t).val y ≤ K :=
  end_ratio π₂ r₂ (fun t => ((W₂) t).val) (actualOutgoingNativeEndHeight_sublevel_compact x d n hn 0)
    (fun t p => ((W₂) t).pos _) (out_continuous x d n hn S hS anchor B)
    (out_exp x d n hn S hS anchor B) (outgoingNativeToPhysical_surjective x d n hn) t b ht

#print axioms onto_in
#print axioms in_continuous
#print axioms out_continuous
#print axioms in_exp
#print axioms out_exp
#print axioms ratio_in
#print axioms ratio_out
end Knot036.Tail
end
