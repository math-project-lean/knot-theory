import KnotHolonomy.ContractRevision20261109.SourceCapPinchedGaussPair
import KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexEquiv001

/-! The two coordinate-nonzero opens of the ACTUAL original C² puncture.
Their overlap retracts onto the same ordered Circle × Circle. No new
torus class or choice of orientation is made here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceComplexProductCover001
open SourceCapSmallConePair SourceContractiblePairBoundary SourcePuncturedComplexRadial
open SourcePuncturedComplexEquiv001

abbrev ComplexProductPuncture := coneProductPuncturedPair.snd

def complexLeftOpen : Set ComplexProductPuncture := {z | z.val.1≠0}
def complexRightOpen : Set ComplexProductPuncture := {z | z.val.2≠0}
def complexOverlapOpen : Set ComplexProductPuncture := complexLeftOpen ∩ complexRightOpen

theorem complexLeftOpen_isOpen : IsOpen complexLeftOpen :=
  (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).isOpen_compl
theorem complexRightOpen_isOpen : IsOpen complexRightOpen :=
  (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).isOpen_compl

theorem complexProduct_cover : complexLeftOpen ∪ complexRightOpen=univ := by
  apply eq_univ_of_forall
  intro z
  by_cases hz:z.val.1=0
  · right
    intro hw
    exact z.property (Prod.ext hz hw)
  · exact Or.inl hz

def complexLeftProjection : C(complexLeftOpen,complexPuncturedPair.snd) where
  toFun z:=⟨z.val.val.1,z.property⟩
  continuous_toFun:=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def complexRightProjection : C(complexRightOpen,complexPuncturedPair.snd) where
  toFun z:=⟨z.val.val.2,z.property⟩
  continuous_toFun:=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def complexOverlapFirst : C(complexOverlapOpen,complexPuncturedPair.snd) where
  toFun z:=⟨z.val.val.1,z.property.1⟩
  continuous_toFun:=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def complexOverlapSecond : C(complexOverlapOpen,complexPuncturedPair.snd) where
  toFun z:=⟨z.val.val.2,z.property.2⟩
  continuous_toFun:=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def complexOverlapTorus : C(complexOverlapOpen,Circle×Circle) where
  toFun z:=(puncturedRadial (complexOverlapFirst z),puncturedRadial (complexOverlapSecond z))
  continuous_toFun:=(puncturedRadial.continuous.comp complexOverlapFirst.continuous).prodMk
    (puncturedRadial.continuous.comp complexOverlapSecond.continuous)

def complexTorusSection : C(Circle×Circle,complexOverlapOpen) where
  toFun z:=⟨⟨((z.1:ℂ),(z.2:ℂ)),fun h=>circle_ne_zero z.1 (congrArg Prod.fst h)⟩,
    ⟨circle_ne_zero z.1,circle_ne_zero z.2⟩⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)

theorem complexOverlapTorus_section :
    complexOverlapTorus.comp complexTorusSection=ContinuousMap.id (Circle×Circle) := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · change puncturedRadial (unitCircleInclusion z.1)=z.1
    exact congrArg (fun f:C(Circle,Circle)=>f z.1) puncturedRadial_unitCircleInclusion
  · change puncturedRadial (unitCircleInclusion z.2)=z.2
    exact congrArg (fun f:C(Circle,Circle)=>f z.2) puncturedRadial_unitCircleInclusion

theorem complexOverlapTorus_value (z : complexOverlapOpen) :
    complexOverlapTorus z=
      (puncturedRadial ⟨z.val.val.1,z.property.1⟩,
       puncturedRadial ⟨z.val.val.2,z.property.2⟩) := rfl

#print axioms complexProduct_cover
#print axioms complexOverlapTorus_section
end KnotHolonomy.ContractRevision20261109.SourceComplexProductCover001
