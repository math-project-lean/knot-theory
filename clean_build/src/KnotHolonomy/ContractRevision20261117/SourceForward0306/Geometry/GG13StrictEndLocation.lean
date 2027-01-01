import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open Completion
universe u
variable {K : Representative} {d : ImmersedDisk K}

theorem actualAttachedTime_gt_one_mem_end (G : Completion.Geometry d)
    (q : Completion.Ambient d) :
    1 < actualAttachedTime d q → ∃ side : Bool, q ∈ actualEndOpen G side := by
  refine Quotient.inductionOn q ?_
  intro a
  cases a with
  | inl x =>
    intro ht
    change (1 : ℝ) < 0 at ht
    norm_num at ht
  | inr a =>
    rcases a with ⟨b,t⟩
    intro ht
    change 1 < (t : ℝ) at ht
    have hb := b.property
    change b.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at hb
    rw [global_boundary_collar_ends d] at hb
    rcases hb with ⟨s,hs⟩ | ⟨s,hs⟩
    · have he : outerBoundary d s = b := Subtype.ext hs
      refine ⟨true, ?_⟩
      change ∃ x, ASDGeometry.openEndMap true x = Quotient.mk _ (Sum.inr (b,t))
      refine ⟨(s,⟨t.val,lt_trans zero_lt_one ht⟩), ?_⟩
      change ambientEnd d (outerBoundary d s, _) = ambientEnd d (b,t)
      rw [he]
      rfl
    · have he : innerBoundary d s = b := Subtype.ext hs
      refine ⟨false, ?_⟩
      change ∃ x, ASDGeometry.openEndMap false x = Quotient.mk _ (Sum.inr (b,t))
      refine ⟨(s,⟨t.val,lt_trans zero_lt_one ht⟩), ?_⟩
      change ambientEnd d (innerBoundary d s, _) = ambientEnd d (b,t)
      rw [he]
      rfl

theorem actualAttachedTime_gt_one_physicalEnd (G : Completion.Geometry d)
    (q : ASDGeometry.Complement G) (ht : 1 < actualAttachedTime d q.val) :
    ∃ side : Bool, q ∈ physicalEndOpen G side :=
  actualAttachedTime_gt_one_mem_end G q.val ht

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem actualStrictTail_coverPoint_time (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ actualStrictTail S p) :
    1 < actualAttachedTime d (coverPoint nu (S.atlas.charts p).chart z).val := hz.2

theorem actualStrictTail_coverPoint_physicalEnd (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ actualStrictTail S p) :
    ∃ side : Bool, coverPoint nu (S.atlas.charts p).chart z ∈ physicalEndOpen S.completion side :=
  actualAttachedTime_gt_one_physicalEnd S.completion _ (actualStrictTail_coverPoint_time S p z hz)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation.actualAttachedTime_gt_one_mem_end
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation.actualAttachedTime_gt_one_physicalEnd
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation.actualStrictTail_coverPoint_time
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation.actualStrictTail_coverPoint_physicalEnd
