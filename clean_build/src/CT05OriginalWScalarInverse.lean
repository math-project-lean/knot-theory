import CT05OriginalWPaddingReadback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWScalarInverse
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT05OriginalInwardPadding CT05OriginalWPaddingReadback
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "T" => CollarTime (globalCollarWidth d.disk)
local notation "r" => inwardRadius x d
local notation "L" => (fun t : Clock => 2+t.val)

theorem r_pos : 0 < r := by
  have h : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  dsimp [inwardRadius]; linarith
theorem r_lt_width : r < globalCollarWidth d.disk := by
  have h : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  dsimp [inwardRadius]; linarith
private theorem L_pos (t : Clock) : 0 < L t := by
  change (0:ℝ) < 2+t.val
  linarith [t.property.1]

def restoreIn (s : T) : T := by
  let f := max s.val ((s.val+r)/2)
  have hh : f < globalCollarWidth d.disk := max_lt s.property.2
    (by linarith [s.property.2,r_lt_width x d])
  exact ⟨f,s.property.1.trans (le_max_left _ _),hh⟩

def restoreOut (t : Clock) (s : EndTime) : T := by
  let f := r/2*(1-min (s.val/(L t)) 1)
  have hm₀ : 0 ≤ min (s.val/(L t)) 1 := le_min
    (div_nonneg s.property (L_pos x d t).le) zero_le_one
  have hf₀ : 0 ≤ f := mul_nonneg (by linarith [r_pos x d])
    (sub_nonneg.mpr (min_le_right _ _))
  have hf : f ≤ r/2 := by
    dsimp only [f]
    exact mul_le_of_le_one_right (by linarith [r_pos x d]) (by linarith)
  exact ⟨f,hf₀,lt_of_le_of_lt hf (by linarith [r_pos x d,r_lt_width x d])⟩

theorem restoreIn_le_edge (s : T) : r/2 ≤ (restoreIn x d s).val := by
  change r/2 ≤ max s.val ((s.val+r)/2)
  exact le_trans (by linarith [s.property.1]) (le_max_right _ _)

theorem restoreIn_edge_iff (s : T) : (restoreIn x d s).val = r/2 ↔ s.val = 0 := by
  change max s.val ((s.val+r)/2) = r/2 ↔ s.val = 0
  constructor
  · intro h
    have hh : (s.val+r)/2 ≤ r/2 := h ▸ le_max_right _ _
    linarith [s.property.1]
  · intro h
    rw [h,zero_add,max_eq_right (by linarith [r_pos x d])]

theorem restoreIn_right (s : T) : inwardBranchTime x d (restoreIn x d s) = s := by
  apply Subtype.ext
  change max 0 (min (max s.val ((s.val+r)/2)) (2*max s.val ((s.val+r)/2)-r)) = s.val
  by_cases h : s.val ≤ r
  · rw [max_eq_right (by linarith : s.val ≤ (s.val+r)/2)]
    rw [show 2*((s.val+r)/2)-r = s.val by ring, min_eq_right (by linarith),max_eq_right s.property.1]
  · rw [max_eq_left (by linarith : (s.val+r)/2 ≤ s.val),min_eq_left (by linarith),max_eq_right s.property.1]

theorem restoreIn_left (s : T) (h : r/2 ≤ s.val) :
    restoreIn x d (inwardBranchTime x d s) = s := by
  apply Subtype.ext
  change max (max 0 (min s.val (2*s.val-r)))
    ((max 0 (min s.val (2*s.val-r))+r)/2) = s.val
  by_cases ht : s.val ≤ r
  · rw [min_eq_right (by linarith : 2*s.val-r ≤ s.val),max_eq_right (by linarith : 0 ≤ 2*s.val-r)]
    rw [show (2*s.val-r+r)/2 = s.val by ring,max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith : s.val ≤ 2*s.val-r),max_eq_right s.property.1,max_eq_left (by linarith)]

theorem restoreOut_le_edge (t : Clock) (s : EndTime) : (restoreOut x d t s).val ≤ r/2 := by
  change r/2*(1-min (s.val/(L t)) 1) ≤ r/2
  have hh : 0 ≤ min (s.val/(L t)) 1 :=
    le_min (div_nonneg s.property (L_pos x d t).le) zero_le_one
  exact mul_le_of_le_one_right (by linarith [r_pos x d]) (by linarith)

theorem outward_exact_value (t : Clock) (s : T) (hs : s.val ≤ r/2) :
    (outwardBranchTime x d t s).val = L t * (1-2*s.val/r) := by
  change min (L t) (max 0 (L t * (1-2*s.val/r))) = _
  have hj : 0 ≤ 2*s.val/r := div_nonneg (by linarith [s.property.1]) (r_pos x d).le
  have hk : 2*s.val/r ≤ 1 := (div_le_iff₀ (r_pos x d)).2 (by linarith)
  rw [max_eq_right (mul_nonneg (L_pos x d t).le (by linarith)),
    min_eq_right (mul_le_of_le_one_right (L_pos x d t).le (by linarith))]

theorem restoreOut_right (t : Clock) (s : EndTime) (hs : s.val ≤ L t) :
    outwardBranchTime x d t (restoreOut x d t s) = s := by
  apply Subtype.ext
  rw [outward_exact_value x d t _ (restoreOut_le_edge x d t s)]
  change L t * (1-2*(r/2*(1-min (s.val / (L t)) 1))/r) = s.val
  rw [min_eq_left ((div_le_iff₀ (L_pos x d t)).2 (by simpa using hs))]
  have hr : globalCollarWidth d.disk ≠ 0 :=
    ne_of_gt ((globalCollarTimeZero d.disk).property.2 : (0:ℝ) < globalCollarWidth d.disk)
  field_simp [hr,ne_of_gt (r_pos x d),ne_of_gt (L_pos x d t)]
  ring

theorem restoreOut_left (t : Clock) (s : T) (hs : s.val ≤ r/2) :
    restoreOut x d t (outwardBranchTime x d t s) = s := by
  apply Subtype.ext
  change r/2*(1-min ((outwardBranchTime x d t s).val/(L t)) 1) = s.val
  rw [outward_exact_value x d t s hs]
  have hh : L t * (1-2*s.val/r) / (L t) = 1-2*s.val/r :=
    mul_div_cancel_left₀ _ (ne_of_gt (L_pos x d t))
  rw [hh,min_eq_left (by
    have h := div_nonneg (show 0 ≤ 2*s.val by linarith [s.property.1]) (r_pos x d).le
    linarith)]
  have hr : globalCollarWidth d.disk ≠ 0 :=
    ne_of_gt ((globalCollarTimeZero d.disk).property.2 : (0:ℝ) < globalCollarWidth d.disk)
  field_simp [hr,ne_of_gt (r_pos x d)]
  ring

theorem restoreOut_zero (t : Clock) :
    restoreOut x d t endTimeZero = restoreIn x d (globalCollarTimeZero d.disk) := by
  apply Subtype.ext
  change r/2*(1-min (0 / (L t)) 1) = max 0 ((0+r)/2)
  simp [max_eq_right (show 0 ≤ r/2 by linarith [r_pos x d])]

theorem outward_zero_iff_edge (t : Clock) (s : T) (hs : s.val ≤ r/2) :
    (outwardBranchTime x d t s).val = 0 ↔ s.val = r/2 := by
  rw [outward_exact_value x d t s hs]
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt (L_pos x d t))
    have hh : 2*s.val/r = 1 := by linarith
    have hs' := (div_eq_iff (ne_of_gt (r_pos x d))).mp hh
    linarith
  · intro h
    rw [h,show 2*(r/2) = r by ring,div_self (ne_of_gt (r_pos x d)),sub_self,mul_zero]

#print axioms restoreIn_right
#print axioms restoreOut_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWScalarInverse
