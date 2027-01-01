import CT01ActualLocalSquareNative
noncomputable section
set_option autoImplicit false
open Set Function
namespace CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval
def mid : unitInterval := ⟨(1/2:ℝ), by constructor <;> norm_num⟩
def center : Q := (mid,mid)
def puncture : Set Q := ({center}:Set Q)ᶜ
def sides : Set Q := {p | p.1=0 ∨ p.1=1 ∨ p.2=0 ∨ p.2=1}
def radius (p : Q) : ℝ := max |p.1.val-1/2| |p.2.val-1/2|

theorem radius_pos (p : puncture) : 0 < radius p.val := by
  by_contra! h
  have a := le_trans (le_max_left |p.val.1.val-1/2| |p.val.2.val-1/2|) h
  have b := le_trans (le_max_right |p.val.1.val-1/2| |p.val.2.val-1/2|) h
  have ea := abs_eq_zero.mp (le_antisymm a (abs_nonneg _))
  have eb := abs_eq_zero.mp (le_antisymm b (abs_nonneg _))
  apply p.property
  exact Prod.ext (Subtype.ext (by change p.val.1.val = 1/2; linarith))
    (Subtype.ext (by change p.val.2.val = 1/2; linarith))

private def normCoord (k r : ℝ) (hr : 0 < r) (hk : |k-1/2| ≤ r) : unitInterval := by
  have hden : 0 < 2*r := by positivity
  have hm : |(k-1/2)/(2*r)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    linarith
  have hm' := abs_le.mp hm
  exact ⟨1/2+(k-1/2)/(2*r),by constructor <;> linarith [hm'.1,hm'.2]⟩

def radialPoint (p : puncture) : Q :=
  (normCoord p.val.1.val (radius p.val) (radius_pos p) (le_max_left _ _),
   normCoord p.val.2.val (radius p.val) (radius_pos p) (le_max_right _ _))

private theorem normCoord_on_end {k r : ℝ} (hr : 0 < r) (h : |k-1/2|=r) :
    normCoord k r hr h.le = 0 ∨ normCoord k r hr h.le = 1 := by
  rcases (abs_eq hr.le).mp h with h | h
  · right
    apply Subtype.ext
    change 1/2+(k-1/2)/(2*r)=1
    rw [h]
    have he : r/(2*r)=(1/2:ℝ) := (div_eq_iff (mul_ne_zero (by norm_num) hr.ne')).2 (by ring)
    rw [he]
    norm_num
  · left
    apply Subtype.ext
    change 1/2+(k-1/2)/(2*r)=0
    rw [h]
    have he : (-r)/(2*r)=-(1/2:ℝ) := (div_eq_iff (mul_ne_zero (by norm_num) hr.ne')).2 (by ring)
    rw [he]
    norm_num

theorem radialPoint_on_sides (p : puncture) : radialPoint p ∈ sides := by
  change (radialPoint p).1=0 ∨ (radialPoint p).1=1 ∨ (radialPoint p).2=0 ∨ (radialPoint p).2=1
  rcases le_total |p.val.1.val-1/2| |p.val.2.val-1/2| with h | h
  · have eq : |p.val.2.val-1/2|=radius p.val := (max_eq_right h).symm
    rcases normCoord_on_end (radius_pos p) eq with hz | ho
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr ho))
  · have eq : |p.val.1.val-1/2|=radius p.val := (max_eq_left h).symm
    rcases normCoord_on_end (radius_pos p) eq with hz | ho
    · exact Or.inl hz
    · exact Or.inr (Or.inl ho)

theorem radialPoint_continuous : Continuous radialPoint := by
  have ca : Continuous (fun p : puncture => p.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have cb : Continuous (fun p : puncture => p.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have cr : Continuous (fun p : puncture => radius p.val) :=
    (ca.sub continuous_const).abs.max ((cb.sub continuous_const).abs)
  have cd : Continuous (fun p : puncture => 2*radius p.val) := continuous_const.mul cr
  have nz (p : puncture) : 2*radius p.val ≠ 0 := mul_ne_zero (by norm_num) (radius_pos p).ne'
  exact ((continuous_const.add ((ca.sub continuous_const).div cd nz)).subtype_mk _).prodMk
    ((continuous_const.add ((cb.sub continuous_const).div cd nz)).subtype_mk _)

def radialToSides : C(puncture,sides) :=
  ⟨fun p => ⟨radialPoint p,radialPoint_on_sides p⟩,radialPoint_continuous.subtype_mk _⟩

theorem radialPoint_fixes_sides (p : puncture) (hp : p.val ∈ sides) :
    radialPoint p = p.val := by
  have a : |p.val.1.val-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [p.val.1.property.1],by linarith [p.val.1.property.2]⟩
  have b : |p.val.2.val-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [p.val.2.property.1],by linarith [p.val.2.property.2]⟩
  have u : radius p.val ≤ 1/2 := max_le a b
  have l : 1/2 ≤ radius p.val := by
    rcases hp with ha | ha | hb | hb
    · have he : p.val.1.val = 0 := congrArg (fun t : unitInterval => t.val) ha
      have ha0 : |p.val.1.val-1/2| = (1/2:ℝ) := by norm_num [he]
      exact ha0.symm.le.trans (le_max_left _ _)
    · have he : p.val.1.val = 1 := congrArg (fun t : unitInterval => t.val) ha
      have ha0 : |p.val.1.val-1/2| = (1/2:ℝ) := by norm_num [he]
      exact ha0.symm.le.trans (le_max_left _ _)
    · have he : p.val.2.val = 0 := congrArg (fun t : unitInterval => t.val) hb
      have hb0 : |p.val.2.val-1/2| = (1/2:ℝ) := by norm_num [he]
      exact hb0.symm.le.trans (le_max_right _ _)
    · have he : p.val.2.val = 1 := congrArg (fun t : unitInterval => t.val) hb
      have hb0 : |p.val.2.val-1/2| = (1/2:ℝ) := by norm_num [he]
      exact hb0.symm.le.trans (le_max_right _ _)
  have h := le_antisymm u l
  apply Prod.ext <;> apply Subtype.ext
  · change 1/2+(p.val.1.val-1/2)/(2*radius p.val)=p.val.1.val
    rw [h]
    ring
  · change 1/2+(p.val.2.val-1/2)/(2*radius p.val)=p.val.2.val
    rw [h]
    ring

#print axioms radius_pos
#print axioms radialPoint_on_sides
#print axioms radialPoint_continuous
#print axioms radialPoint_fixes_sides
end CT01NativeSquareRadial
