import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalSeedFactory
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalFilledCollarHomeomorphism
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13 GG22 GG24

open GG17 GG13CoverNative SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open ASDNormalConventions
universe u
namespace Geometry.GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)


open GG14 GG16 GG25Axis ASDSectors
variable (hAb : AbelianBoundary S)
theorem shrink_actual_full_flat_box (p : Completion.Surface d.disk) (a : axisPlane)
    (ht : a.val∈actualStrictTail S p) (R : ℝ) (rp : 0<R) :
    ∃ r : ℝ,0<r ∧ r≤R ∧ ∀ q : Metric.ball a r × fullDisk r,
      originalBoxPos q∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p := by
  let c : axisPlane × E2 := (a,0)
  have cx : Continuous axisBoxJoin := (continuous_subtype_val.comp continuous_fst).add (normalInclusion.continuous.comp continuous_snd)
  have xc : axisBoxJoin c=a.val := by simp [c,axisBoxJoin]
  let V := fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p
  have vc : axisBoxJoin c∈V := xc ▸ ⟨fixedNativeBox_center a.val (actualFlatMetricRadius_pos S hS hAb p a.val ht),ht⟩
  obtain ⟨δ,dp,ok⟩ := Metric.mem_nhds_iff.mp (cx.continuousAt.preimage_mem_nhds (((fixedNativeBox_isOpen a.val _).inter (actualStrictTail_open S p)).mem_nhds vc))
  refine ⟨min δ R,lt_min dp rp,min_le_right _ _,?_⟩
  intro q
  let b : axisPlane × E2 := (q.1.val,q.2.val)
  apply ok (a:=b)
  change dist b c<δ; rw [Prod.dist_eq,max_lt_iff]
  exact ⟨lt_of_lt_of_le q.1.property (min_le_left _ _),lt_of_lt_of_le (by simpa [b,c] using q.2.property) (min_le_left _ _)⟩
#print axioms shrink_actual_full_flat_box
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
