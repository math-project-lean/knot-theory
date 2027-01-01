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
open _root_.Topology
variable {a b : axisPlane} {s R : ℝ}
def recenterFull (ball : Metric.ball b s ⊆ Metric.ball a R) (le : s≤R) (q : axisBox b s) : axisBox a R :=
  (⟨q.1.val,ball q.1.property⟩,⟨q.2.val,q.2.property.trans_le le⟩)
def recenterPunct (ball : Metric.ball b s ⊆ Metric.ball a R) (le : s≤R) (q : punctBox (a:=b) (R:=s)) : punctBox (a:=a) (R:=R) :=
  (⟨q.1.val,ball q.1.property⟩,⟨q.2.val,q.2.property.1,q.2.property.2.trans_le le⟩)
theorem recenterFull_cont (ball : Metric.ball b s ⊆ Metric.ball a R) (le : s≤R) : Continuous (recenterFull ball le) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
theorem axis_open_subtype_inclusion {Y : Type*} [TopologicalSpace Y] {U V : Set Y} (o : IsOpen U) (uv : U⊆V) :
    IsOpenEmbedding (Set.inclusion uv) := by
  have em : IsEmbedding (Set.inclusion uv) := IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding (Subtype.val ∘ Set.inclusion uv) from IsEmbedding.subtypeVal)
  have eq : range (Set.inclusion uv)=(Subtype.val : V→Y) ⁻¹' U := by
    ext t; constructor
    · rintro ⟨z,rfl⟩; exact z.property
    · intro hu; exact ⟨⟨t.val,hu⟩,Subtype.ext rfl⟩
  exact ⟨em,eq ▸ o.preimage continuous_subtype_val⟩
theorem recenterPunct_isOpenEmbedding (ball : Metric.ball b s ⊆ Metric.ball a R) (le : s≤R) :
    IsOpenEmbedding (recenterPunct ball le) := by
  have od : IsOpen {v : E2 | v≠0 ∧ ‖v‖<s} := isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have ds : {v : E2 | v≠0 ∧ ‖v‖<s}⊆{v : E2 | v≠0 ∧ ‖v‖<R} := fun _ h=>⟨h.1,h.2.trans_le le⟩
  exact (axis_open_subtype_inclusion Metric.isOpen_ball ball).prodMap (axis_open_subtype_inclusion od ds)
theorem original_axis_point_has_subbox {a : axisPlane} {R : ℝ} (b : Metric.ball a R) :
    ∃ s : ℝ, 0<s ∧ s≤R ∧ Metric.ball b.val s ⊆ Metric.ball a R := by
  obtain ⟨s,sp,inside⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball b.val b.property
  have rp : 0<R := lt_of_le_of_lt dist_nonneg b.property
  exact ⟨min s R,lt_min sp rp,min_le_right _ _,(Metric.ball_subset_ball (min_le_left _ _)).trans inside⟩
#print axioms recenterPunct_isOpenEmbedding
#print axioms original_axis_point_has_subbox
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
