import CT01ActualOutgoingIntegerCoordinate
import CT01ActualPointChainCompare
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingAbsCoordinate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar
open CategoryTheory
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

open CT01ActualOutgoingOpenSquare CT01OriginalOutgoingPointedProduct
open DifferentialGeometry.Topology
open CategoryTheory
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => (Ioo (0:ℝ) 1)

open CT01ActualOutgoingPointExcision CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval

open CT01ActualOutgoingSquarePair
local notation "p0" => CT01NativeSquareRadial.center

open CT01ActualOutgoingPointIso
open CT01ActualOutgoingPointMap
open CT01NativeSquarePerimeter CT01NativeSquareBoundaryLift CT01NativeSquarePositiveWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT01ActualOutgoingIntegerCoordinate CT01ActualLocalSquareNative CT01ActualPointChainCompare
open CT01OriginalIntegralClockRectangle CT01OutgoingSameSeamSupportedChain
open CategoryTheory.Limits

private theorem class_eq_of_kernel_diff {S : ShortComplex (ModuleCat ℤ)}
    (a b : LinearMap.ker S.g.hom) (u : S.X₁) (h : a.val-b.val=S.f.hom u) :
    moduleHomologyClass S a = moduleHomologyClass S b :=
  (moduleHomologyClass_eq_iff S a b).2 ⟨u,h.symm⟩

private theorem π_nat {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X,Z))
    {A : Set X} {B : Set Z} (h : MapsTo f A B) :
    (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f h =
      integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
  simp only [integralRelativeChainSequence,integralRelativeChainMap,cokernel.map]
  exact cokernel.π_desc _ _ _

def actualClosedTwoChainKer (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z=0) :
    LinearMap.ker ((chains Y).sc 2).g.hom := ⟨Z,by
  change (chains Y).d 2 ((ComplexShape.down ℕ).next 2) Z = 0
  rw [ChainComplex.next_nat_succ 1]
  exact hZ⟩

def classOfActualClosedTwoChain (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z=0) :
    integralSingularHomology 2 Y :=
  moduleHomologyClass ((chains Y).sc 2) (actualClosedTwoChainKer x d G Z hZ)

/-- Every original integral closed cycle with the proved r367 chain readback
has literal +1 in the original actual outgoing same-point restriction. -/
theorem original_closed_two_chain_has_same_q_integral_unit
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z=0)
    (U : (chains Y).X 3)
    (V : (chains (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ:Set Y)).X 2)
    (h : let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ
         Z - rectangleZ (exactNativeSquarePosting x d G t η hη hlt) =
           (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V) :
    let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ
    originalOutgoingIntegralPointCoordinate x d G t η hη hlt
      (integralAbsoluteToRelative 2 A (classOfActualClosedTwoChain x d G Z hZ)) = 1 := by
  let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ
  let F := exactNativeSquarePosting x d G t η hη hlt
  let hF := exactPostingMapsPuncture x d G t η hη hlt
  let P := (integralRelativeChainSequence A).g
  let QMap := integralRelativeChainMap F hF
  let R := integralRelativeChains A
  let B := integralRelativeChains puncture
  let S := R.sc 2
  let SB := B.sc 2
  let SCF := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2
  let cyc := actualClosedTwoChainKer x d G Z hZ
  let model := squareRelative2CycleZ p0 center_interior (ULift.up (1:ℤ))
  let m : LinearMap.ker SB.g.hom := SB.moduleCatCyclesIso.hom model
  have inv : SB.moduleCatCyclesIso.inv m = model :=
    ConcreteCategory.congr_hom SB.moduleCatCyclesIso.hom_inv_id model
  have mc : moduleHomologyClass SB m = squareRelative2ClassZ p0 center_interior := by
    change SB.homologyπ (SB.moduleCatCyclesIso.inv m) = _
    exact congrArg SB.homologyπ.hom inv
  let v := square2ChainZ (ULift.up (1:ℤ))
  have mv : m.val = (integralRelativeChainSequence puncture).g.f 2 v := by
    have e₁ := ConcreteCategory.congr_hom SB.moduleCatCyclesIso_hom_i model
    have e₂ := ConcreteCategory.congr_hom (squareRelative2CycleZ_iCycles p0 center_interior) (ULift.up (1:ℤ))
    exact e₁.trans e₂
  let zQ : LinearMap.ker S.g.hom := moduleCycleMap (SCF.map P) cyc
  let mQ : LinearMap.ker S.g.hom := moduleCycleMap (SCF.map QMap) m
  have pushVal : (push F).f 2 v = rectangleZ F := native_square_posts_as_rectangle F
  have mval : mQ.val = P.f 2 (rectangleZ F) := by
    change QMap.f 2 m.val = _
    have em := congrArg (QMap.f 2).hom mv
    have e := ConcreteCategory.congr_hom
      (congrArg (fun g => g.f 2) (π_nat F hF)) v
    change QMap.f 2 ((integralRelativeChainSequence puncture).g.f 2 v) =
      P.f 2 ((push F).f 2 v) at e
    exact em.trans (e.trans (congrArg (P.f 2).hom pushVal))
  have hv : zQ.val - mQ.val = R.d 3 2 (P.f 3 U) := by
    let f : S.X₂ := P.f 2 Z
    let w : S.X₂ := P.f 2 (rectangleZ F)
    have ez : zQ.val = f := rfl
    have ew : mQ.val = w := mval
    have he : f-w = R.d 3 2 (P.f 3 U) :=
      same_point_relative_projection_diff_boundary x d G t η hη hlt Z U V h
    exact (congrArg₂ (fun z u : S.X₂ => z-u) ez ew).trans he
  have hprev : ∃ w : R.X ((ComplexShape.down ℕ).prev 2),
      R.d ((ComplexShape.down ℕ).prev 2) 2 w = zQ.val-mQ.val := by
    rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)]
    exact ⟨P.f 3 U,hv.symm⟩
  have eClass : moduleHomologyClass S zQ = moduleHomologyClass S mQ :=
    (moduleHomologyClass_eq_iff S zQ mQ).2 hprev
  have az : integralAbsoluteToRelative 2 A (classOfActualClosedTwoChain x d G Z hZ) =
      moduleHomologyClass S zQ := moduleHomologyClass_map (SCF.map P) cyc
  have bm : integralRelativeHomologyMap 2 F hF (moduleHomologyClass SB m) =
      moduleHomologyClass S mQ := moduleHomologyClass_map (SCF.map QMap) m
  have eqR : integralAbsoluteToRelative 2 A (classOfActualClosedTwoChain x d G Z hZ) =
      integralRelativeHomologyMap 2 F hF (squareRelative2ClassZ p0 center_interior) :=
    az.trans (eClass.trans (bm.symm.trans (congrArg (integralRelativeHomologyMap 2 F hF) mc)))
  exact (congrArg (originalOutgoingIntegralPointCoordinate x d G t η hη hlt) eqR).trans
    (original_actual_posted_square_coordinate_one x d G t η hη hlt)

#print axioms original_closed_two_chain_has_same_q_integral_unit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingAbsCoordinate
