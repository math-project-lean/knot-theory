import CT05OriginalWPositiveSeam
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPaddingReadback
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPositiveSeam

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "Domain" => UnitS3 × CollarTime (globalCollarWidth d.disk)
local notation "W" => GlobalBlowup d.disk

private abbrev i₀ := globalInnerCollar_isOpenEmbedding d.disk
private abbrev i₁ := globalOuterCollar_isOpenEmbedding d.disk

private def padFormula (t : Clock) (w : W) : CT05Cut x d t := by
  classical
  exact if h : w ∈ range (globalInnerCollar d.disk) then
      actualInwardPad x d false t ((i₀ x d).isEmbedding.toHomeomorph.symm ⟨w,h⟩)
    else if h : w ∈ range (globalOuterCollar d.disk) then
      actualInwardPad x d true t ((i₁ x d).isEmbedding.toHomeomorph.symm ⟨w,h⟩)
    else ⟨ambientCore d.disk w,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩

private theorem padFormula_eq (t : Clock) (w : W) :
    originalWToPositiveCut x d t w = padFormula x d t w := rfl

theorem originalW_padding_apply_collar (t : Clock) (b : Bool) (p : Domain) :
    originalWToPositiveCut x d t (originalInwardCollar x d b p) = actualInwardPad x d b t p := by
  classical
  rw [padFormula_eq]
  cases b
  · change padFormula x d t (globalInnerCollar d.disk p) = _
    unfold padFormula
    rw [dite_eq_left (mem_range_self p)]
    exact congrArg (actualInwardPad x d false t) ((i₀ x d).isEmbedding.toHomeomorph.symm_apply_apply p)
  · change padFormula x d t (globalOuterCollar d.disk p) = _
    unfold padFormula
    have hn : globalOuterCollar d.disk p ∉ range (globalInnerCollar d.disk) :=
      fun h => disjoint_left.mp (global_collar_ranges_disjoint d.disk) (mem_range_self p) h
    rw [dite_eq_right hn, dite_eq_left (mem_range_self p)]
    exact congrArg (actualInwardPad x d true t) ((i₁ x d).isEmbedding.toHomeomorph.symm_apply_apply p)

theorem originalW_padding_apply_outside (t : Clock) (w : W)
    (h₀ : w ∉ range (globalInnerCollar d.disk)) (h₁ : w ∉ range (globalOuterCollar d.disk)) :
    (originalWToPositiveCut x d t w).val = ambientCore d.disk w := by
  classical
  rw [padFormula_eq]
  unfold padFormula
  rw [dite_eq_right h₀,dite_eq_right h₁]

def inwardBranchTime (s : CollarTime (globalCollarWidth d.disk)) :
    CollarTime (globalCollarWidth d.disk) :=
  ⟨max 0 (min s.val (2*s.val-inwardRadius x d)),le_max_left _ _,
    max_lt (lt_of_le_of_lt s.property.1 s.property.2) ((min_le_left _ _).trans_lt s.property.2)⟩

def outwardBranchTime (t : Clock) (s : CollarTime (globalCollarWidth d.disk)) : EndTime :=
  ⟨min (2+t.val) (max 0 ((2+t.val)*(1-2*s.val/inwardRadius x d))),
    le_min (by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]) (le_max_left _ _)⟩

private def band : Set Domain := {p | p.2.val ≤ inwardRadius x d / 2}
private def branchFormula (t : Clock) (b : Bool) (p : Domain) : CT05Cut x d t := by
  classical
  exact Set.piecewise (band x d)
    (fun p => (⟨ambientEnd d.disk (originalBoundaryLabel x d b p.1,outwardBranchTime x d t p.2),
      by change (outwardBranchTime x d t p.2).val ≤ 2+t.val; exact min_le_left _ _⟩ : CT05Cut x d t))
    (fun p => (⟨ambientCore d.disk (originalInwardCollar x d b (p.1,inwardBranchTime x d p.2)),
      by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩ : CT05Cut x d t)) p

private theorem branchFormula_eq (t : Clock) (b : Bool) (p : Domain) :
    actualInwardPad x d b t p = branchFormula x d t b p := rfl

theorem padding_apply_inward (t : Clock) (b : Bool) (p : Domain)
    (h : inwardRadius x d / 2 < p.2.val) :
    (actualInwardPad x d b t p).val =
      ambientCore d.disk (originalInwardCollar x d b (p.1,inwardBranchTime x d p.2)) := by
  classical
  rw [branchFormula_eq]
  unfold branchFormula
  rw [piecewise_eq_of_notMem (band x d) _ _ (show p ∉ band x d from not_le.mpr h)]

theorem padding_apply_outward (t : Clock) (b : Bool) (p : Domain)
    (h : p.2.val ≤ inwardRadius x d / 2) :
    (actualInwardPad x d b t p).val =
      ambientEnd d.disk (originalBoundaryLabel x d b p.1,outwardBranchTime x d t p.2) := by
  classical
  rw [branchFormula_eq]
  unfold branchFormula
  rw [piecewise_eq_of_mem (band x d) _ _ (show p ∈ band x d from h)]

#print axioms originalW_padding_apply_collar
#print axioms originalW_padding_apply_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPaddingReadback
