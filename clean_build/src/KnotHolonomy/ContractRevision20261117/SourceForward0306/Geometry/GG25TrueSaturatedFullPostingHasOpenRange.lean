import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TruePostingIsSaturatedOverCoarseCollar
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

/-- The coarse chart is open on a full strict-tail disk even at branch, by the genuine radial power-map openness. Full fibre saturation converts this to openness for the whole physical image. -/
theorem genuine_saturated_posting_open_range [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) {r : ℝ} (le : r≤P.r)
    (fit : ∀ q : axisBox a r,boxPost q∈actualStrictTail S p) :
    IsOpen (range (P.F ∘ boxIncl (a:=a) le)) := by
  let C := (S.atlas.charts p).chart
  let N := normalUniformizingCoordinates n
  let B := {y | boxFits a r y}
  have bo : IsOpen B := boxFits_open a r
  have no : IsOpen (N '' B) := GG06.originalUniformizing_open n (NeZero.pos n) B bo
  have sub : N '' B ⊆ C.chart.source := by
    rintro _ ⟨y,hy,rfl⟩
    have ht := (fit (boxRestrict y hy)).1
    rw [boxPost_restrict] at ht; exact ht
  let O := C.chart '' (N '' B)
  have oo : IsOpen O := C.chart.isOpen_image_of_subset_source no sub
  let π := fun w : ActualOutgoingFilledSeam x d n=>originalCollarAmbient x d S.completion true w.val.1
  have cπ : Continuous π := (originalCollar_embedding x d S.completion true).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have re : range (P.F ∘ boxIncl (a:=a) le)=π ⁻¹' O := by
    ext w; constructor
    · rintro ⟨q,rfl⟩
      exact ⟨N (boxPost q),⟨boxPost q,boxFits_post q,rfl⟩,(P.physical (boxIncl le q)).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,ey⟩
      let q := boxRestrict y hy
      have base := P.physical (boxIncl le q)
      have xy := congrArg (uniformizingMap S.completion n C) (boxPost_restrict y hy)
      apply full_physical_posting_range_is_saturated x d n S p a P le w q
      exact (originalCollar_embedding x d S.completion true).injective (base.trans (xy.trans ey))
  rw [re]; exact oo.preimage cπ
#print axioms genuine_saturated_posting_open_range
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
