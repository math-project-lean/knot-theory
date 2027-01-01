import KnotHolonomy.ContractRevision20261109.SourceCapPinchedGaussPair
import KnotHolonomy.ContractRevision20261109.SourceOriginalCircleTorus001

/-! The two opposite-ray complements of the SAME original oriented E4
puncture. The displayed spatial projection is (v1,v2,-v3), exactly the
reflection in the original oriented stereographic chart. This sign is
explicit; no local fundamental class is selected or identified here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceAmbientFourCover001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open SourceCapSmallConePair

abbrev AmbientFourPuncture := ambientFourPuncturedPair.snd

def orientedSpatialPart : C(E4,E3) where
  toFun v:=WithLp.toLp 2 ![v 1,v 2,-v 3]
  continuous_toFun:=by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 3=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

theorem orientedSpatialPart_value (v : E4) :
    orientedSpatialPart v=WithLp.toLp 2 ![v 1,v 2,-v 3] := rfl

theorem ambientVector_zero_of_first_spatial (v : E4)
    (h0 : v 0=0) (hs : orientedSpatialPart v=0) : v=0 := by
  have h1:=congrArg (fun w:E3=>w 0) hs
  have h2:=congrArg (fun w:E3=>w 1) hs
  have h3:=congrArg (fun w:E3=>w 2) hs
  simp only [orientedSpatialPart,ContinuousMap.coe_mk,PiLp.toLp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,PiLp.zero_apply] at h1 h2 h3
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact neg_eq_zero.mp h3

def ambientFirstCoordinate : C(AmbientFourPuncture,ℝ) :=
  ⟨fun p=>p.val 0,(EuclideanSpace.proj 0).continuous.comp continuous_subtype_val⟩

def ambientPuncturedSpatial : C(AmbientFourPuncture,E3) :=
  orientedSpatialPart.comp (ContinuousMap.subtypeVal _)

def ambientPositiveOpen : Set AmbientFourPuncture :=
  {p | 0<ambientFirstCoordinate p ∨ ambientPuncturedSpatial p≠0}
def ambientNegativeOpen : Set AmbientFourPuncture :=
  {p | ambientFirstCoordinate p<0 ∨ ambientPuncturedSpatial p≠0}
def ambientEquatorOpen : Set AmbientFourPuncture := ambientPositiveOpen ∩ ambientNegativeOpen

theorem ambientPositiveOpen_isOpen : IsOpen ambientPositiveOpen :=
  (isOpen_lt continuous_const ambientFirstCoordinate.continuous).union
    (isClosed_eq ambientPuncturedSpatial.continuous continuous_const).isOpen_compl
theorem ambientNegativeOpen_isOpen : IsOpen ambientNegativeOpen :=
  (isOpen_lt ambientFirstCoordinate.continuous continuous_const).union
    (isClosed_eq ambientPuncturedSpatial.continuous continuous_const).isOpen_compl

theorem ambientFour_cover : ambientPositiveOpen ∪ ambientNegativeOpen=univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hs:ambientPuncturedSpatial p=0
  · have h0:ambientFirstCoordinate p≠0:=by
      intro h
      exact p.property (ambientVector_zero_of_first_spatial p.val h hs)
    rcases lt_or_gt_of_ne h0 with hn|hp
    · exact Or.inr (Or.inl hn)
    · exact Or.inl (Or.inl hp)
  · exact Or.inl (Or.inr hs)

theorem ambientEquatorOpen_iff (p : AmbientFourPuncture) :
    p∈ambientEquatorOpen ↔ orientedSpatialPart p.val≠0 := by
  change (0<p.val 0 ∨ orientedSpatialPart p.val≠0) ∧
    (p.val 0<0 ∨ orientedSpatialPart p.val≠0) ↔ orientedSpatialPart p.val≠0
  constructor
  · rintro ⟨ha,hb⟩ hz
    exact lt_asymm (ha.resolve_right (fun hn=>hn hz)) (hb.resolve_right (fun hn=>hn hz))
  · intro h
    exact ⟨Or.inr h,Or.inr h⟩

def ambientEquatorSpatial : C(ambientEquatorOpen,E3) :=
  orientedSpatialPart.comp ((ContinuousMap.subtypeVal _).comp (ContinuousMap.subtypeVal _))

theorem ambientEquatorSpatial_ne_zero (p : ambientEquatorOpen) :
    ambientEquatorSpatial p≠0 :=
  (ambientEquatorOpen_iff p.val).mp p.property

def ambientEquatorProjection : C(ambientEquatorOpen,Sphere2) :=
  normalizeToSphere2 ambientEquatorSpatial ambientEquatorSpatial.continuous
    ambientEquatorSpatial_ne_zero

theorem ambientEquatorProjection_value (p : ambientEquatorOpen) :
    (ambientEquatorProjection p:E3)=
      ‖orientedSpatialPart p.val.val‖⁻¹ • orientedSpatialPart p.val.val := rfl

#print axioms ambientFour_cover
#print axioms ambientEquatorProjection
end KnotHolonomy.ContractRevision20261109.SourceAmbientFourCover001
