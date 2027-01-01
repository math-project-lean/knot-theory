import MP01PhysicalBalancedPositiveDeck
import SC30NamedMembraneStrips
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapSlitContraction
open SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNativeCoverTransition SourceCapFullDiskTransition
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem positiveDeck_radial_lift (e : CurrentRadialOriginFiber x d n) (q : CapRadialOpenParameters x) :
    capPositiveDeck x d n (currentRadialSheetLift x d n e q) =
      currentRadialSheetLift x d n (currentRadialPositiveDeck x d n e) q := by
  let L : C(CapRadialOpenParameters x,CapCyclicComplementCover x d n) :=
    (⟨capPositiveDeck x d n,(capPositiveDeck x d n).continuous⟩ : C(_,_)).comp (currentRadialSheetLift x d n e)
  have h := currentRadialSheetLift_unique x d n (currentRadialPositiveDeck x d n e) L
    (fun q => (capPositiveDeck_projection x d n _).trans (currentRadialSheetLift_projection x d n e q))
    (fun a => congrArg (capPositiveDeck x d n) (currentRadialSheetLift_zero x d n e a))
  exact congrArg (fun f => f q) h

theorem positiveDeck_filled_sheet (e : CurrentRadialOriginFiber x d n) (q : CapSurface x × unitInterval) :
    capFilledPositiveDeckMap x d n hn (currentRadialFilledMap x d n hn e q) =
      currentRadialFilledMap x d n hn (currentRadialPositiveDeck x d n e) q := by
  change capFilledPositiveDeck x d n (currentRadialFilled x d n e q) = currentRadialFilled x d n _ q
  by_cases h : q.2.val<1
  · rw [currentRadialFilled_interior x d n e q h,currentRadialFilled_interior x d n _ q h]
    change capCoverInclusion x d n (capPositiveDeck x d n (currentRadialSheetLift x d n e _)) = _
    rw [positiveDeck_radial_lift]
  · simp only [currentRadialFilled,dite_eq_right h,capFilledPositiveDeck_axis]

theorem positiveDeck_numbered_sheet (j : Fin n) (q : CapSurface x × unitInterval) :
    letI : NeZero n := ⟨hn.ne'⟩
    capFilledPositiveDeckMap x d n hn
      (currentRadialFilledMap x d n hn (currentNumberedRadialSheet x d n hn j) q) =
      currentRadialFilledMap x d n hn (currentNumberedRadialSheet x d n hn (j+1)) q := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [positiveDeck_filled_sheet,currentNumberedRadialSheet_positiveDeck]

theorem positiveDeck_loop_square (j : Fin n) {a : CapSurface x} (γ : Path a a) :
    letI : NeZero n := ⟨hn.ne'⟩
    (capFilledPositiveDeckMap x d n hn).comp (capLoopRadialSquare x d n hn j γ) =
      capLoopRadialSquare x d n hn (j+1) γ := by
  let : NeZero n := ⟨hn.ne'⟩
  ext q
  exact positiveDeck_numbered_sheet x d n hn j (γ q.2,q.1)

#print axioms positiveDeck_radial_lift
#print axioms positiveDeck_filled_sheet
#print axioms positiveDeck_numbered_sheet
#print axioms positiveDeck_loop_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
