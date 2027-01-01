import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GaugeCentreInLiteralSecondChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineSignedFullChartData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25WholeFilledPostingComparison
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



open ASDSectors GG26CanonicalFibre
variable (hAb : AbelianBoundary S) (anchor : Circle)
theorem match_two_charts_on_the_actual_gauge_window [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂)
    (common : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val=uniformizingMap S.completion n (S.atlas.charts p₂).chart b.val)
    (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    {R T : ℝ} (rp : 0<R) (tp : 0<T)
    (X : C(axisBox a R,ActualOutgoingFilledSeam x d n)) (Y : C(axisBox b T,ActualOutgoingFilledSeam x d n))
    (sx : ∀ z,originalCollarAmbient x d S.completion true (X z).val.1=uniformizingMap S.completion n (S.atlas.charts p₁).chart (boxPost z))
    (sy : ∀ z,originalCollarAmbient x d S.completion true (Y z).val.1=uniformizingMap S.completion n (S.atlas.charts p₂).chart (boxPost z))
    (ax : ∀ z,(X z).val.1.1∈range d.representative ↔ z.2.val=0) :
    ∃ r : ℝ,∃ hr : 0<r, ∃ le : r≤R, ∃ lv : r≤P.radius, ∃ θ : C(axisBox a r,axisBox b T),
      (∀ q,boxPost (θ q)=P.base (boxIncl lv q)) ∧
      (boxPost (θ (boxCenter a hr))=b.val) ∧
      (∀ q, uniformizingMap S.completion n (S.atlas.charts p₂).chart (boxPost (θ q))=
        uniformizingMap S.completion n (S.atlas.charts p₁).chart (boxPost q)) ∧
      ∃ k : ℕ,k<n ∧ ∀ q,(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (X (boxIncl le q))=Y (θ q) := by
  let f := P.base
  have vp := P.positive
  have post := P.post
  have fc := physical_window_hits_exact_matched_center x d S p₁ p₂ hS hAb anchor P b hb common
  obtain ⟨u,up,luv,fit⟩ := exists_box_shrink vp tp f fc
  let r := min R u
  have hr : 0<r := lt_min rp up
  have ru : r≤u := min_le_right _ _
  have rr : r≤R := min_le_left _ _
  let g := f.comp ⟨boxIncl (ru.trans luv),boxIncl_cont _⟩
  have inside (z : axisBox a r) : boxFits b T (g z) := fit (boxIncl ru z)
  let θ : C(axisBox a r,axisBox b T) := ⟨fun z=>boxRestrict (g z) (inside z),boxRestrict_cont g inside⟩
  have back (q) : boxPost (θ q)=g q := boxPost_restrict (g q) (inside q)
  have ph (q) : uniformizingMap S.completion n (S.atlas.charts p₂).chart (boxPost (θ q))=
      uniformizingMap S.completion n (S.atlas.charts p₁).chart (boxPost q) := by
    rw [back]; exact (post (boxIncl (ru.trans luv) q)).2.2.1
  let X' := X.comp ⟨boxIncl rr,boxIncl_cont rr⟩
  let Y' := Y.comp θ
  have eq (q) : (X' q).val.1=(Y' q).val.1 := (originalCollar_embedding x d S.completion true).injective
    ((sx (boxIncl rr q)).trans ((ph q).symm.trans (sy (θ q)).symm))
  have kx (q) : (X' q).val.1.1∈range d.representative ↔ q.2.val=0 := ax _
  obtain ⟨k,kn,all⟩ := two_full_native_postings_match_by_one_clock x d n S hr X' Y' eq kx
  exact ⟨r,hr,rr,ru.trans luv,θ,back,(back _).trans fc,ph,k,kn,all⟩
#print axioms match_two_charts_on_the_actual_gauge_window
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
