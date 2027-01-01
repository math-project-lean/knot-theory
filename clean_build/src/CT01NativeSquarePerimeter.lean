import CT01NativeSquareRadial
noncomputable section
set_option autoImplicit false
open Set Function
open CT01NativeSquareRadial
namespace CT01NativeSquarePerimeter
def bottom : Set sides := {p | p.val.2=0}
def right : Set sides := {p | p.val.1=1}
def top : Set sides := {p | p.val.2=1}
def left : Set sides := {p | p.val.1=0}
def angleB (p : sides) : ℝ := (Real.pi/2)*p.val.1.val
def angleR (p : sides) : ℝ := Real.pi/2+(Real.pi/2)*p.val.2.val
def angleT (p : sides) : ℝ := Real.pi+(Real.pi/2)*(1-p.val.1.val)
def angleL (p : sides) : ℝ := 3*Real.pi/2+(Real.pi/2)*(1-p.val.2.val)

/-- The winding convention is lower/right/upper/left; choose the same CCW
clock used by the literal B−A square connecting boundary. -/
def perimeter (p : sides) : Circle := by
  classical
  exact if p∈bottom then Circle.exp (angleB p)
    else if p∈right then Circle.exp (angleR p)
    else if p∈top then Circle.exp (angleT p)
    else Circle.exp (angleL p)

theorem perimeter_bottom (p : sides) (hp : p ∈ bottom) : perimeter p = Circle.exp (angleB p) := by
  simp only [perimeter,ite_eq_left hp]

theorem perimeter_right (p : sides) (hp : p ∈ right) : perimeter p = Circle.exp (angleR p) := by
  by_cases h : p∈bottom
  · rw [perimeter_bottom p h]
    change p.val.2=0 at h
    change p.val.1=1 at hp
    simp [angleB,angleR,h,hp]
  · simp only [perimeter,ite_eq_right h,ite_eq_left hp]

theorem perimeter_top (p : sides) (hp : p ∈ top) : perimeter p = Circle.exp (angleT p) := by
  have hn : p∉bottom := by
    intro h
    exact one_ne_zero (hp.symm.trans h)
  by_cases h : p ∈ right
  · rw [perimeter_right p h]
    change p.val.1=1 at h
    change p.val.2=1 at hp
    apply congrArg Circle.exp
    simp [angleR,angleT,h,hp]
  · simp only [perimeter,ite_eq_right hn,ite_eq_right h,ite_eq_left hp]

theorem perimeter_left (p : sides) (hp : p ∈ left) : perimeter p = Circle.exp (angleL p) := by
  have hn : p∉right := by
    intro h
    exact zero_ne_one (hp.symm.trans h)
  by_cases h : p ∈ bottom
  · rw [perimeter_bottom p h]
    change p.val.2=0 at h
    change p.val.1=0 at hp
    have a : angleB p = 0 := by simp [angleB,hp]
    have b : angleL p = 2*Real.pi := by simp [angleL,h]; ring
    rw [a,b,Circle.exp_zero,Circle.exp_two_pi]
  · by_cases k : p∈top
    · rw [perimeter_top p k]
      change p.val.2=1 at k
      change p.val.1=0 at hp
      apply congrArg Circle.exp
      simp [angleT,angleL,k,hp]; ring
    · simp only [perimeter,ite_eq_right h,ite_eq_right hn,ite_eq_right k]

theorem perimeter_continuous : Continuous perimeter := by
  have cx : Continuous (fun p : sides => p.val.1) := continuous_fst.comp continuous_subtype_val
  have cy : Continuous (fun p : sides => p.val.2) := continuous_snd.comp continuous_subtype_val
  have bx : Continuous (fun p : sides => p.val.1.val) := continuous_subtype_val.comp cx
  have by' : Continuous (fun p : sides => p.val.2.val) := continuous_subtype_val.comp cy
  have cb : IsClosed bottom := isClosed_eq cy continuous_const
  have cr : IsClosed right := isClosed_eq cx continuous_const
  have ct : IsClosed top := isClosed_eq cy continuous_const
  have cl : IsClosed left := isClosed_eq cx continuous_const
  have hb : ContinuousOn perimeter bottom := by
    apply (Circle.exp.continuous.comp (continuous_const.mul bx : Continuous angleB)).continuousOn.congr
    intro p hp
    exact perimeter_bottom p hp
  have hr : ContinuousOn perimeter right := by
    apply (Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul by') : Continuous angleR)).continuousOn.congr
    intro p hp
    exact perimeter_right p hp
  have ht : ContinuousOn perimeter top := by
    apply (Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul (continuous_const.sub bx)) : Continuous angleT)).continuousOn.congr
    intro p hp
    exact perimeter_top p hp
  have hl : ContinuousOn perimeter left := by
    apply (Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul (continuous_const.sub by')) : Continuous angleL)).continuousOn.congr
    intro p hp
    exact perimeter_left p hp
  have cov : ((bottom ∪ right) ∪ top) ∪ left = univ := by
    apply eq_univ_of_forall
    intro p
    rcases p.property with h | h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
  exact continuousOn_univ.mp (cov ▸
    ((hb.union_of_isClosed hr cb cr).union_of_isClosed ht (cb.union cr) ct).union_of_isClosed
      hl ((cb.union cr).union ct) cl)

def positiveSquarePerimeterMap : C(sides,Circle) := ⟨perimeter,perimeter_continuous⟩
def normalizedPuncturedSquareClock : C(puncture,Circle) := positiveSquarePerimeterMap.comp radialToSides

#print KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop.squareBoundaryLoopZ
#print KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop.squareHorizontalPathZ
#print KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop.squareVerticalPathZ
#print axioms perimeter_bottom
#print axioms perimeter_right
#print axioms perimeter_top
#print axioms perimeter_left
#print axioms perimeter_continuous
end CT01NativeSquarePerimeter
