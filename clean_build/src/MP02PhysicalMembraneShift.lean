import MP02PhysicalSheetShift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapSlitContraction
open SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNativeCoverTransition SourceCapFullDiskTransition
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
theorem positiveDeck_numbered_origin (j : Fin n) :
    letI : NeZero n := ⟨hn.ne'⟩
    capFilledPositiveDeckMap x d n hn
      (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn j).val) =
      capCoverInclusion x d n (currentNumberedRadialSheet x d n hn (j+1)).val := by
  let : NeZero n := ⟨hn.ne'⟩
  change capCoverInclusion x d n (capPositiveDeck x d n _) = _
  exact congrArg (fun e : CurrentRadialOriginFiber x d n => capCoverInclusion x d n e.val)
    (currentNumberedRadialSheet_positiveDeck x d n hn j)

theorem positiveDeck_membrane_chain (j : Fin n) {a : CapSurface x} (γ : Path a a) :
    letI : NeZero n := ⟨hn.ne'⟩
    capLoopMembrane x d n hn j γ ≫ (chainMap (capFilledPositiveDeckMap x d n hn)).f 2 =
      capLoopMembrane x d n hn (j+1) γ := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold capLoopMembrane
  rw [freeLoopMembrane_map,positiveDeck_loop_square,positiveDeck_numbered_origin]

theorem positiveDeck_difference_cycle (j k : Fin n) {a : CapSurface x} (γ : Path a a) :
    letI : NeZero n := ⟨hn.ne'⟩
    capMembraneDifferenceCycle x d n hn j k γ ≫
        HomologicalComplex.cyclesMap (chainMap (capFilledPositiveDeckMap x d n hn)) 2 =
      capMembraneDifferenceCycle x d n hn (j+1) (k+1) γ := by
  let : NeZero n := ⟨hn.ne'⟩
  apply (cancel_mono ((chainComplexQ (CapFilledCarrier x d n)).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    capMembraneDifferenceCycle_iCycles,capMembraneDifferenceCycle_iCycles,
    Preadditive.sub_comp,positiveDeck_membrane_chain,positiveDeck_membrane_chain]

theorem positiveDeck_difference_class (j k : Fin n) {a : CapSurface x} (γ : Path a a) :
    letI : NeZero n := ⟨hn.ne'⟩
    capMembraneDifferenceClass x d n hn j k γ ≫
        HomologicalComplex.homologyMap (chainMap (capFilledPositiveDeckMap x d n hn)) 2 =
      capMembraneDifferenceClass x d n hn (j+1) (k+1) γ := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold capMembraneDifferenceClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    positiveDeck_difference_cycle]
#print axioms positiveDeck_numbered_origin
#print axioms positiveDeck_membrane_chain
#print axioms positiveDeck_difference_cycle
#print axioms positiveDeck_difference_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
