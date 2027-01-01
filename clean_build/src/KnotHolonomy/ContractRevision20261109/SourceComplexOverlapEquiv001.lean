import KnotHolonomy.ContractRevision20261109.SourceComplexProductCover001

/-! The actual overlap of the C² puncture cover retracts to its SAME
ordered two positive circles. The forward homology map is exactly the
two radial projections; no local or torus generator is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory Limits AlgebraicTopology
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceComplexOverlapEquiv001
open SourceContractiblePairBoundary SourcePuncturedComplexRadial SourcePuncturedComplexEquiv001
open SourceComplexProductCover001

def complexOverlapRadialHomotopy :
    (complexTorusSection.comp complexOverlapTorus).Homotopy
      (ContinuousMap.id complexOverlapOpen) where
  toFun q:=by
    let a:=puncturedCircleRadialHomotopy (q.1,complexOverlapFirst q.2)
    let b:=puncturedCircleRadialHomotopy (q.1,complexOverlapSecond q.2)
    exact ⟨⟨(a.val,b.val),fun h=>a.property (congrArg Prod.fst h)⟩,⟨a.property,b.property⟩⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have ha:Continuous (fun q:I×complexOverlapOpen=>
        puncturedCircleRadialHomotopy (q.1,complexOverlapFirst q.2)):=
      puncturedCircleRadialHomotopy.continuous.comp
        (continuous_fst.prodMk (complexOverlapFirst.continuous.comp continuous_snd))
    have hb:Continuous (fun q:I×complexOverlapOpen=>
        puncturedCircleRadialHomotopy (q.1,complexOverlapSecond q.2)):=
      puncturedCircleRadialHomotopy.continuous.comp
        (continuous_fst.prodMk (complexOverlapSecond.continuous.comp continuous_snd))
    exact (continuous_subtype_val.comp ha).prodMk (continuous_subtype_val.comp hb)
  map_zero_left z:=by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (puncturedCircleRadialHomotopy.map_zero_left (complexOverlapFirst z))
    · exact congrArg Subtype.val (puncturedCircleRadialHomotopy.map_zero_left (complexOverlapSecond z))
  map_one_left z:=by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (puncturedCircleRadialHomotopy.map_one_left (complexOverlapFirst z))
    · exact congrArg Subtype.val (puncturedCircleRadialHomotopy.map_one_left (complexOverlapSecond z))

def complexOverlapHomotopyEquiv :
    ContinuousMap.HomotopyEquiv complexOverlapOpen (Circle×Circle) where
  toFun:=complexOverlapTorus
  invFun:=complexTorusSection
  left_inv:=⟨complexOverlapRadialHomotopy⟩
  right_inv:=by rw [complexOverlapTorus_section]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

def complexOverlapHomologyIso (R : C) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of complexOverlapOpen)).homology R n ≅
      (TopCat.toSSet.obj (TopCat.of (Circle×Circle))).homology R n :=
  complexOverlapHomotopyEquiv.singularHomologyIso R n

theorem complexOverlapHomologyIso_hom (R : C) (n : ℕ) :
    (complexOverlapHomologyIso R n).hom=
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexOverlapTorus)) R n := rfl

theorem complexOverlapHomologyIso_inv (R : C) (n : ℕ) :
    (complexOverlapHomologyIso R n).inv=
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom complexTorusSection)) R n := rfl

#print axioms complexOverlapHomotopyEquiv
#print axioms complexOverlapHomologyIso
end KnotHolonomy.ContractRevision20261109.SourceComplexOverlapEquiv001
