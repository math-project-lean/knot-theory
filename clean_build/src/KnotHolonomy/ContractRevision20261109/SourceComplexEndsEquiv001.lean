import KnotHolonomy.ContractRevision20261109.SourceComplexProductCover001

/-! Both actual coordinate-nonzero opens of the original C² puncture
are homotopy equivalent to the literal positive Circle. These equivalences
will supply the higher-homology vanishing needed by its actual MV map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceComplexEndsEquiv001
open SourceContractiblePairBoundary SourcePuncturedComplexRadial SourcePuncturedComplexEquiv001
open SourceComplexProductCover001

def complexLeftHomeomorph : complexLeftOpen ≃ₜ complexPuncturedPair.snd × ℂ where
  toFun z:=(⟨z.val.val.1,z.property⟩,z.val.val.2)
  invFun z:=⟨⟨(z.1.val,z.2),fun h=>z.1.property (congrArg Prod.fst h)⟩,z.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

def complexRightHomeomorph : complexRightOpen ≃ₜ complexPuncturedPair.snd × ℂ where
  toFun z:=(⟨z.val.val.2,z.property⟩,z.val.val.1)
  invFun z:=⟨⟨(z.2,z.1.val),fun h=>z.1.property (congrArg Prod.snd h)⟩,z.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)

def complexLeftCircleEquiv : ContinuousMap.HomotopyEquiv complexLeftOpen Circle :=
  (complexLeftHomeomorph.toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible complexPuncturedPair.snd ℂ)).trans
      puncturedCircleHomotopyEquiv

def complexRightCircleEquiv : ContinuousMap.HomotopyEquiv complexRightOpen Circle :=
  (complexRightHomeomorph.toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible complexPuncturedPair.snd ℂ)).trans
      puncturedCircleHomotopyEquiv

theorem complexLeftCircleEquiv_forward :
    complexLeftCircleEquiv.toFun=puncturedRadial.comp complexLeftProjection := by
  apply ContinuousMap.ext
  intro z
  change puncturedRadial
    ((ContinuousMap.HomotopyEquiv.prodContractible complexPuncturedPair.snd ℂ).toFun
      (complexLeftHomeomorph z))=puncturedRadial (complexLeftProjection z)
  rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun]
  rfl

theorem complexRightCircleEquiv_forward :
    complexRightCircleEquiv.toFun=puncturedRadial.comp complexRightProjection := by
  apply ContinuousMap.ext
  intro z
  change puncturedRadial
    ((ContinuousMap.HomotopyEquiv.prodContractible complexPuncturedPair.snd ℂ).toFun
      (complexRightHomeomorph z))=puncturedRadial (complexRightProjection z)
  rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun]
  rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

def complexLeftCircleHomologyIso (R : C) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of complexLeftOpen)).homology R n ≅
      (TopCat.toSSet.obj (TopCat.of Circle)).homology R n :=
  complexLeftCircleEquiv.singularHomologyIso R n

def complexRightCircleHomologyIso (R : C) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of complexRightOpen)).homology R n ≅
      (TopCat.toSSet.obj (TopCat.of Circle)).homology R n :=
  complexRightCircleEquiv.singularHomologyIso R n

#print axioms complexLeftCircleEquiv_forward
#print axioms complexRightCircleEquiv_forward
end KnotHolonomy.ContractRevision20261109.SourceComplexEndsEquiv001
