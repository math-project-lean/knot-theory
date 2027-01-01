import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SingleCapResidueOnWholeOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueCylinderFullNativePosting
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



open SourceCapLocalNativeLift
def punctResize {a : axisPlane} {r R : ℝ} (le : r≤R) (q : punctBox (a:=a) (R:=r)) : punctBox (a:=a) (R:=R) :=
  (⟨q.1.val,lt_of_lt_of_le q.1.property le⟩,⟨q.2.val,q.2.property.1,lt_of_lt_of_le q.2.property.2 le⟩)
theorem punctResize_cont {a : axisPlane} {r R : ℝ} (le : r≤R) : Continuous (punctResize (a:=a) le) := by
  exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
theorem extend_same_prescribed_seam [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    {R : ℝ} (rp : 0<R) (H : C(punctBox (a:=a) (R:=R),regularInterior x d n))
    (ph : ∀ z,originalCollarAmbient x d S.completion true (H z).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos z)) :
    ∃ r : ℝ,0<r ∧ ∃ le : r≤R, ∃ F : C(axisBox a r,ActualOutgoingFilledSeam x d n),
      (∀ q,F (incDiskBox q)=(H (punctResize le q)).val) ∧
      ∀ z,originalCollarAmbient x d S.completion true (F z).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos z) ∧
        ((F z).val.1.1∈range d.representative ↔ z.2.val=0) := by
  obtain ⟨T,tp,W,cov⟩ := true_boundary_entire_native_posting x d n (NeZero.pos n) S p a ha hp
  let r := min R T
  have hr : 0<r := lt_min rp tp
  have lR : r≤R := min_le_left _ _
  have lT : r≤T := min_le_right _ _
  let j := boxIncl (a:=a) lT
  let C := actualFullCollarHomeomorph x d n (NeZero.pos n)
  let D := actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)
  let P := C ∘ W ∘ j
  have cP : Continuous P := C.continuous.comp (W.continuous.comp (boxIncl_cont lT))
  have read (z : axisBox a r) : originalCollarAmbient x d S.completion true (P z).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos z) := (cov (j z)).2.1
  have knot (z : axisBox a r) : (P z).val.1.1∈range d.representative ↔ z.2.val=0 := (cov (j z)).2.2
  let A (q : punctBox (a:=a) (R:=r)) : regularInterior x d n :=
    ⟨P (incDiskBox q),fun h=>q.2.property.1 ((knot _).mp h)⟩
  have ci : Continuous (incDiskBox (a:=a) (R:=r)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let B := H.comp ⟨punctResize lR,punctResize_cont lR⟩
  let z := polarPoint (r/2,0)
  have nz : ‖z‖=r/2 := by rw [show z=polarPoint (r/2,0) from rfl,polarPoint_norm,abs_of_pos (half_pos hr)]
  let w : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,⟨z,norm_pos_iff.mp (nz ▸ half_pos hr),nz ▸ half_lt_self hr⟩)
  letI : PreconnectedSpace (Metric.ball a r) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a r).isPreconnected
  letI := nativeDisk_pathConnected w.2
  have eq (q) : (A q).val.val.1=(B q).val.val.1 := (originalCollar_embedding x d S.completion true).injective ((read (incDiskBox q)).trans (ph (punctResize lR q)).symm)
  obtain ⟨k,_,all⟩ := true_seam_whole_overlap_one_residue x d n S.completion ⟨A,(cP.comp ci).subtype_mk _⟩ B w eq
  refine ⟨r,hr,lR,⟨D^[k] ∘ P,(D.continuous.iterate k).comp cP⟩,all,?_⟩
  intro z
  have coarse (i : ℕ) : (D^[i] (P z)).val.1=(P z).val.1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact ih
  change originalCollarAmbient x d S.completion true (D^[k] (P z)).val.1=_ ∧ ((D^[k] (P z)).val.1.1∈_ ↔ _)
  rw [coarse]; exact ⟨read z,knot z⟩
#print axioms extend_same_prescribed_seam
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
