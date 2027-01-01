import CT05OriginalWPaddingReadback
import Mathlib.Topology.Piecewise
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06LiteralAbsolutePaddingHomotopy
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPaddingReadback
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "T" => CollarTime (globalCollarWidth d.disk)
local notation "Dom" => (unitInterval × (UnitS3 × T))
local notation "ρ" => inwardRadius x d

private theorem rho_pos : 0 < ρ := by
  have h : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  dsimp [inwardRadius]; linarith

private def signed (p : Dom) : ℝ :=
  (1-p.1.val)*p.2.2.val+p.1.val*min p.2.2.val (2*p.2.2.val-ρ)

private theorem signed_continuous : Continuous (signed x d) := by
  have hu : Continuous (fun p : Dom => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : Dom => p.2.2.val) := continuous_subtype_val.comp continuous_snd.snd
  exact ((continuous_const.sub hu).mul hs).add
    (hu.mul (hs.min ((continuous_const.mul hs).sub continuous_const)))

private theorem signed_le (p : Dom) : signed x d p ≤ p.2.2.val := by
  dsimp only [signed]
  nlinarith [mul_nonneg p.1.property.1
    (sub_nonneg.mpr (min_le_left p.2.2.val (2*p.2.2.val-ρ)))]

private def innerH (p : Dom) : T :=
  ⟨max 0 (signed x d p),le_max_left _ _,
    max_lt (lt_of_le_of_lt p.2.2.property.1 p.2.2.property.2)
      ((signed_le x d p).trans_lt p.2.2.property.2)⟩
private def outerH (t : Clock) (p : Dom) : EndTime :=
  ⟨min (2+t.val) (max 0 ((2+t.val)*(-signed x d p/ρ))),
    le_min (by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]) (le_max_left _ _)⟩

private theorem boundary_cont (b : Bool) : Continuous (originalBoundaryLabel x d b) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun θ : UnitS3 => originalInwardCollar x d b (θ,globalCollarTimeZero d.disk)) :=
    (nativeCollarContinuous x d b).comp (continuous_id.prodMk continuous_const)
  cases b <;> exact h

private def coreH (t : Clock) (b : Bool) : C(Dom,CT05Cut x d t) := by
  have c : Continuous (fun p => innerH x d p) :=
    (continuous_const.max (signed_continuous x d)).subtype_mk _
  have h (p : Dom) : ambientCore d.disk (originalInwardCollar x d b (p.2.1,innerH x d p)) ∈ CT05Cut x d t := by
    change (0:ℝ) ≤ 2+t.val
    linarith [t.property.1]
  exact ⟨fun p => ⟨_,h p⟩,((core_continuous _).comp ((nativeCollarContinuous x d b).comp
    (continuous_snd.fst.prodMk c))).subtype_mk h⟩

private def endH (t : Clock) (b : Bool) : C(Dom,CT05Cut x d t) := by
  have c : Continuous (fun p => outerH x d t p) :=
    (continuous_const.min (continuous_const.max (continuous_const.mul
      ((signed_continuous x d).neg.div_const _)))).subtype_mk _
  have e : Continuous (ambientEnd d.disk) := continuous_quot_mk.comp continuous_inr
  have h (p : Dom) : ambientEnd d.disk (originalBoundaryLabel x d b p.2.1,outerH x d t p) ∈ CT05Cut x d t := by
    change (outerH x d t p).val ≤ 2+t.val
    exact min_le_left _ _
  exact ⟨fun p => ⟨_,h p⟩,(e.comp (((boundary_cont x d b).comp continuous_snd.fst).prodMk c)).subtype_mk h⟩

private theorem core_end_join (t : Clock) (b : Bool) (p : Dom) (hp : signed x d p = 0) :
    coreH x d t b p = endH x d t b p := by
  have hi : innerH x d p = globalCollarTimeZero d.disk := Subtype.ext (by
    change max 0 (signed x d p) = 0
    rw [hp,max_self])
  have ho : outerH x d t p = endTimeZero := Subtype.ext (by
    change min (2+t.val) (max 0 ((2+t.val)*(-signed x d p/ρ))) = 0
    simp [hp,min_eq_right (show (0:ℝ) ≤ 2+t.val by linarith [t.property.1])])
  apply Subtype.ext
  change ambientCore d.disk (originalInwardCollar x d b (p.2.1,innerH x d p)) =
    ambientEnd d.disk (originalBoundaryLabel x d b p.2.1,outerH x d t p)
  rw [hi,ho]
  cases b
  · exact core_eq_end_zero _ (innerBoundary d.disk p.2.1)
  · exact core_eq_end_zero _ (outerBoundary d.disk p.2.1)

private def negBand : Set Dom := {p | signed x d p ≤ 0}
def actualPaddingClockHomotopy (t : Clock) (b : Bool) : C(Dom,CT05Cut x d t) := by
  classical
  let f := endH x d t b
  let g := coreH x d t b
  let S := negBand x d
  let U := {p : Dom | 0 ≤ signed x d p}
  have cs : IsClosed S := isClosed_le (signed_continuous x d) continuous_const
  have cu : IsClosed U := isClosed_le continuous_const (signed_continuous x d)
  have hcov : S ∪ U = univ := eq_univ_of_forall (fun p => le_total (signed x d p) 0)
  let k := S.piecewise f g
  have hks : ContinuousOn k S :=
    f.continuous.continuousOn.congr (fun p hp => piecewise_eq_of_mem S (⇑f) (⇑g) hp)
  have hku : ContinuousOn k U := g.continuous.continuousOn.congr (fun p hp => by
    by_cases hps : p ∈ S
    · rw [show k p = f p from piecewise_eq_of_mem S (⇑f) (⇑g) hps]
      exact (core_end_join x d t b p (le_antisymm hps hp)).symm
    · exact piecewise_eq_of_notMem S (⇑f) (⇑g) hps)
  exact ⟨k,continuousOn_univ.mp (hcov ▸ (continuousOn_union_iff_of_isClosed cs cu).2 ⟨hks,hku⟩)⟩

private theorem clock_homotopy_core (t : Clock) (b : Bool) (p : Dom) (h : 0 ≤ signed x d p) :
    actualPaddingClockHomotopy x d t b p = coreH x d t b p := by
  classical
  change (negBand x d).piecewise (endH x d t b) (coreH x d t b) p = _
  by_cases hp : p ∈ negBand x d
  · rw [piecewise_eq_of_mem _ _ _ hp]
    exact (core_end_join x d t b p (le_antisymm hp h)).symm
  · rw [piecewise_eq_of_notMem _ _ _ hp]

private theorem clock_homotopy_end (t : Clock) (b : Bool) (p : Dom) (h : signed x d p ≤ 0) :
    actualPaddingClockHomotopy x d t b p = endH x d t b p := by
  classical
  exact piecewise_eq_of_mem (negBand x d) _ _ (show p ∈ negBand x d from h)

theorem actualPaddingClockHomotopy_atZero (t : Clock) (b : Bool) (p : UnitS3 × T) :
    (actualPaddingClockHomotopy x d t b (0,p)).val = ambientCore d.disk (originalInwardCollar x d b p) := by
  have hs : signed x d (0,p) = p.2.val := by simp [signed]
  rw [clock_homotopy_core x d t b _ (hs.symm ▸ p.2.property.1)]
  have h : innerH x d (0,p) = p.2 := Subtype.ext (by
    change max 0 (signed x d (0,p)) = p.2.val
    rw [hs,max_eq_right p.2.property.1])
  change ambientCore d.disk (originalInwardCollar x d b (p.1,innerH x d (0,p))) = _
  rw [h]

theorem actualPaddingClockHomotopy_off (t : Clock) (b : Bool) (p : Dom) (hp : ρ ≤ p.2.2.val) :
    (actualPaddingClockHomotopy x d t b p).val = ambientCore d.disk (originalInwardCollar x d b p.2) := by
  have hs : signed x d p = p.2.2.val := by
    dsimp only [signed]
    rw [min_eq_left (by linarith)]
    ring
  rw [clock_homotopy_core x d t b _ (hs.symm ▸ p.2.2.property.1)]
  have h : innerH x d p = p.2.2 := Subtype.ext (by
    change max 0 (signed x d p) = p.2.2.val
    rw [hs,max_eq_right p.2.2.property.1])
  change ambientCore d.disk (originalInwardCollar x d b (p.2.1,innerH x d p)) = _
  rw [h]

theorem actualPaddingClockHomotopy_atOne (t : Clock) (b : Bool) (p : UnitS3 × T) :
    (actualPaddingClockHomotopy x d t b (1,p)).val = (actualInwardPad x d b t p).val := by
  have hs : signed x d (1,p) = min p.2.val (2*p.2.val-ρ) := by simp [signed]
  by_cases hp : p.2.val ≤ ρ/2
  · have hmin : min p.2.val (2*p.2.val-ρ) = 2*p.2.val-ρ := min_eq_right (by linarith [rho_pos x d])
    rw [hmin] at hs
    rw [clock_homotopy_end x d t b _ (by linarith),padding_apply_outward x d t b p hp]
    have h : outerH x d t (1,p) = outwardBranchTime x d t p.2 := Subtype.ext (by
      change min (2+t.val) (max 0 ((2+t.val)*(-signed x d (1,p)/ρ))) =
        min (2+t.val) (max 0 ((2+t.val)*(1-2*p.2.val/ρ)))
      rw [hs]
      have hr : -(2*p.2.val-ρ)/ρ = 1-2*p.2.val/ρ := by
        rw [neg_sub,sub_div,div_self (ne_of_gt (rho_pos x d))]
      rw [hr])
    change ambientEnd d.disk (originalBoundaryLabel x d b p.1,outerH x d t (1,p)) = _
    rw [h]
  · rw [clock_homotopy_core x d t b _ (by
      rw [hs]
      exact le_min p.2.property.1 (by linarith [lt_of_not_ge hp])),
      padding_apply_inward x d t b p (lt_of_not_ge hp)]
    have h : innerH x d (1,p) = inwardBranchTime x d p.2 := Subtype.ext (by
      change max 0 (signed x d (1,p)) = max 0 (min p.2.val (2*p.2.val-ρ))
      rw [hs])
    change ambientCore d.disk (originalInwardCollar x d b (p.1,innerH x d (1,p))) = _
    rw [h]
#print axioms actualPaddingClockHomotopy_atZero
#print axioms actualPaddingClockHomotopy_atOne
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06LiteralAbsolutePaddingHomotopy
