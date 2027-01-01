import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSigmaRationalMV
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP02 DG01 DG01.RationalCap DG08.CurrentMVShortExact
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "W" => (A ∩ B)
local notation "S" => (ct08ActualSigmaRationalMV x d G)

def ct08OverlapToRetainedRange : C(↥W,↥A) := ContinuousMap.inclusion inter_subset_left
def ct08OverlapToCapUnion : C(↥W,↥B) := ContinuousMap.inclusion inter_subset_right

/-- Both actual inclusion-induced H1 maps kill the native connecting
value. The chain signed convention is +retained, -cap union. -/
theorem ct08_actual_connecting_ordinary_inclusion_zeros :
    ct08SigmaActualRationalConnecting x d G ≫ HomologicalComplex.homologyMap
      (qPush (TopCat.ofHom (ct08OverlapToRetainedRange x d G))) 1 = 0 ∧
    ct08SigmaActualRationalConnecting x d G ≫ HomologicalComplex.homologyMap
      (qPush (TopCat.ofHom (ct08OverlapToCapUnion x d G))) 1 = 0 := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  let f := (S).f
  let l : (S).X₂ ⟶ ct08QChain A := biprod.fst
  let r : (S).X₂ ⟶ ct08QChain ↥B := biprod.snd
  let a := qPush (TopCat.ofHom (ct08OverlapToRetainedRange x d G))
  let b := qPush (TopCat.ofHom (ct08OverlapToCapUnion x d G))
  have e₀ : f ≫ l = a := by
    change biprod.lift a (-b) ≫ biprod.fst = a
    exact biprod.lift_fst _ _
  have e₁ : f ≫ r = -b := by
    change biprod.lift a (-b) ≫ biprod.snd = -b
    exact biprod.lift_snd _ _
  have hl : H.map f ≫ H.map l = H.map a := (H.map_comp _ _).symm.trans (congrArg H.map e₀)
  have hr : H.map f ≫ H.map r = -H.map b := by
    rw [←H.map_comp,e₁,Functor.map_neg]
  have zl := congrArg (fun q => q ≫ H.map l) (ct08SigmaActualRationalConnecting_signed_zero x d G)
  have zr := congrArg (fun q => q ≫ H.map r) (ct08SigmaActualRationalConnecting_signed_zero x d G)
  change (_ ≫ H.map f) ≫ H.map l = _ at zl
  change (_ ≫ H.map f) ≫ H.map r = _ at zr
  rw [Category.assoc,hl,zero_comp] at zl
  rw [Category.assoc,hr,zero_comp,Preadditive.comp_neg] at zr
  exact ⟨zl,neg_eq_zero.mp zr⟩

#print axioms ct08_actual_connecting_ordinary_inclusion_zeros
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
