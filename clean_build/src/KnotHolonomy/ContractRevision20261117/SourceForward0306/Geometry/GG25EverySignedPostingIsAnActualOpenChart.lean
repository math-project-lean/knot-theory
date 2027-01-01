import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueSaturatedFullPostingHasOpenRange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmallerNormalBoxEmbedsThroughClosedDisks
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueSignedFullPostingInjective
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

open _root_.Topology
include hS hAb in
theorem actual_full_posting_open_embedding [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈actualStrictTail S p) (P : FullClockedPosting x d n (NeZero.pos n) S p a) (T : ℝ) (hT : 0<T) :
    ∃ s : ℝ, 0<s ∧ s≤T ∧ ∃ le : s≤P.r,IsOpenEmbedding (P.F ∘ boxIncl (a:=a) le) := by
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨R,hR,Rp,inj⟩ := actual_filled_posting_locally_injective x d n S hS hAb p a ha P
  obtain ⟨r,hr,rR,fit⟩ := shrink_actual_full_flat_box x d n S hS hAb p a ha R hR
  let s := min (r/2) T
  have sr : s<r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have sR : s<R := sr.trans_le rR
  let F := P.F.comp ⟨boxIncl Rp,boxIncl_cont Rp⟩
  have em := smaller_full_box_is_embedding_of_injective a sR F inj
  have op := genuine_saturated_posting_open_range x d n S p a P (sR.le.trans Rp) (fun q=> (fit (boxIncl sr.le q)).2)
  exact ⟨s,lt_min (half_pos hr) hT,min_le_right _ _,sR.le.trans Rp,em,op⟩
#print axioms actual_full_posting_open_embedding
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
