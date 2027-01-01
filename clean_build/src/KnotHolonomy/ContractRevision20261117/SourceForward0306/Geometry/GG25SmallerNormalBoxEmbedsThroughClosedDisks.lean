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
theorem smaller_full_box_is_embedding_of_injective {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (a : axisPlane) {r R : ℝ} (ltR : r<R) (f : C(axisBox a R,Z)) (inj : Injective f) :
    IsEmbedding (f ∘ boxIncl (a:=a) ltR.le) := by
  let K₁ := Metric.closedBall a r
  let K₂ := Metric.closedBall (0:E2) r
  letI : CompactSpace K₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall a r)
  letI : CompactSpace K₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E2) r)
  let big (t : K₁ × K₂) : axisBox a R := (⟨t.1.val,lt_of_le_of_lt t.1.property ltR⟩,
    ⟨t.2.val,lt_of_le_of_lt (by have e : dist t.2.val 0≤r := t.2.property; simpa only [dist_zero_right] using e) ltR⟩)
  have cb : Continuous big :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have ib : Injective big := by
    intro z w e
    exact Prod.ext (Subtype.ext (congrArg (fun t : axisBox a R=>t.1.val) e)) (Subtype.ext (congrArg (fun t : axisBox a R=>t.2.val) e))
  have ef : IsEmbedding (f ∘ big) := ((f.continuous.comp cb).isClosedEmbedding (inj.comp ib)).isEmbedding
  let u (z : Metric.ball a r) : K₁ := ⟨z.val,show dist z.val a≤r from (show dist z.val a<r from z.property).le⟩
  let v (z : fullDisk r) : K₂ := ⟨z.val,by change dist z.val 0≤r; rw [dist_zero_right]; exact z.property.le⟩
  have iu : IsEmbedding u := IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding (Subtype.val ∘ u) from IsEmbedding.subtypeVal)
  have iv : IsEmbedding v := IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding (Subtype.val ∘ v) from IsEmbedding.subtypeVal)
  exact ef.comp (iu.prodMap iv)
#print axioms smaller_full_box_is_embedding_of_injective
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
