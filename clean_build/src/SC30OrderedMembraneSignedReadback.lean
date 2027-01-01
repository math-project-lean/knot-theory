import SC30PhysicalMembraneActualBoundary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
open SC30OwnedSquareSubdivision SC30OwnedMembraneSplit SC30NativeSignedSmallCycle
open CategoryTheory.Limits AlgebraicTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
private abbrev n := p+1
private abbrev hn := Nat.zero_lt_succ p
private abbrev num := currentNumberedRadialSheet x d (n p) (hn p)
private abbrev filled := CapFilledCarrier x d (n p)
def namedSurfacePath (L : C(Circle,ActualInteriorMouthSource x d)) : Path (L 1).val (L 1).val where
  toFun t := (L (positiveCircleParam t)).val
  continuous_toFun := continuous_subtype_val.comp (L.continuous.comp positiveCircleParam.continuous)
  source' := by rw [positiveCircleParam_zero]
  target' := by rw [positiveCircleParam_one]
theorem namedFilledSheetClass (L : C(Circle,ActualInteriorMouthSource x d)) (e f : Fin (n p)) :
    currentInteriorAdjacentClass x d (n p) (hn p) (num x d p e) (num x d p f) L ≫
    HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (n p) (hn p))) 2 =
    capMembraneDifferenceClass x d (n p) (hn p) e f (namedSurfacePath x d L) := by
  unfold currentInteriorAdjacentClass capMembraneDifferenceClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc]
  congr 1
  apply (cancel_mono ((chainComplexQ (filled x d p)).iCycles 2)).mp
  rw [currentInteriorAdjacentCycle_filled_readback,capMembraneDifferenceCycle_iCycles]
  rfl
theorem nativeSheetClassBoundary (L : C(Circle,ActualInteriorMouthSource x d)) (e f : Fin (n p)) :
    (currentInteriorAdjacentClass x d (n p) (hn p) (num x d p e) (num x d p f) L ≫
      HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (n p) (hn p))) 2) ≫
      originalWholeCoverδ x d (n p) =
    loopClassMap ((namedSurfacePath x d L).map (physicalOverlapSection x d p f).continuous) -
      loopClassMap ((namedSurfacePath x d L).map (physicalOverlapSection x d p e).continuous) := by
  rw [namedFilledSheetClass,middleDifference_actual_boundary]
  have h (j : Fin (n p)) := H1_map_eq_of_homotopy (originalSectionToMiddle x d p j)
  simp only [←loopClassMap_map]
  rw [h f,h e]
private abbrev Cf := CurrentRadialOriginFiber x d (n p) → Fin 2 → ℚ
def physicalUnitBand (k : Fin (n p)) (i : Fin 2) : Cf x d p :=
  fun e => if (num x d p).symm e = k then Pi.single i 1 else 0
def physicalAdjacentBandArray (k : Fin (n p)) (i : Fin 2) : Cf x d p :=
  physicalUnitBand x d p k i - physicalUnitBand x d p (currentPreviousSheet (n p) k) i
private theorem basisSingle (i : Fin 2) : (currentOriginalOrderedSurfaceBasis x).equivFun.symm (Pi.single i 1) =
    currentOriginalOrderedSurfaceBasis x i := by
  apply (currentOriginalOrderedSurfaceBasis x).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  simp [Pi.single_apply,eq_comm]
theorem physicalUnitBand_cycle (k : Fin (n p)) (i : Fin 2) :
    physicalOverlapBandCycle x d p (physicalUnitBand x d p k i) =
    (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p k))).hom (currentOriginalOrderedSurfaceBasis x i) := by
  unfold physicalOverlapBandCycle
  rw [Finset.sum_eq_single k]
  · change (H1Functor.map _).hom ((currentOriginalOrderedSurfaceBasis x).equivFun.symm
      (physicalUnitBand x d p k i (num x d p k))) = _
    simp only [physicalUnitBand,Equiv.symm_apply_apply,ite_true,basisSingle]
    rfl
  · intro j _ h
    change (H1Functor.map _).hom ((currentOriginalOrderedSurfaceBasis x).equivFun.symm
      (physicalUnitBand x d p k i (num x d p j))) = _
    simp [physicalUnitBand,h]
  · simp
private theorem namedPathClass (i : Fin 2) :
    loopClass (namedSurfacePath x d (originalInteriorCircle x d i)) = currentOriginalOrderedSurfaceBasis x i := by
  rw [currentOriginalOrderedSurfaceBasis_actual_loop]
  have h := congrArg (fun m : rationalCoefficient ⟶ H1Object (CapSurface x) => m.hom (ULift.up (1:ℚ)))
    (currentOrderedClampedLoop_retains_H1 x d i)
  apply Eq.trans _ h
  change (loopClassMap _).hom _ = (loopClassMap _).hom _
  congr 2
  unfold loopClassMap
  congr 1
  apply (cancel_mono ((chainComplexQ (CapSurface x)).iCycles 1)).mp
  rw [loopCycle_iCycles,loopCycle_iCycles]
  apply pathChain_eq_of_pointwise
  exact originalInteriorCircle_exact_path x d i
theorem physicalNamedAdjacentBoundary (k : Fin (n p)) (i : Fin 2) :
    (originalWholeCoverδ x d (n p)).hom (sheetClassInFilled x d p (originalInteriorCircle x d i)
      (currentPreviousSheet (n p) k) k) = physicalOverlapBandCycle x d p (physicalAdjacentBandArray x d p k i) := by
  let g := namedSurfacePath x d (originalInteriorCircle x d i)
  let e := currentPreviousSheet (n p) k
  have h := ConcreteCategory.congr_hom (nativeSheetClassBoundary x d p (originalInteriorCircle x d i) e k) (ULift.up (1:ℚ))
  change _ = ((loopClassMap (g.map (physicalOverlapSection x d p k).continuous)) -
    (loopClassMap (g.map (physicalOverlapSection x d p e).continuous))).hom _ at h
  refine h.trans ?_
  simp only [←loopClassMap_map]
  change (H1Functor.map _).hom (loopClass g) - (H1Functor.map _).hom (loopClass g) =
    physicalOverlapBandLinear x d p (physicalUnitBand x d p k i - physicalUnitBand x d p e i)
  rw [map_sub,show loopClass g = _ from namedPathClass x d i]
  exact congrArg₂ (· - ·) (physicalUnitBand_cycle x d p k i).symm (physicalUnitBand_cycle x d p e i).symm
theorem physicalAdjacentBandArray_balanced (k : Fin (n p)) (i : Fin 2) :
    physicalAdjacentBandArray x d p k i ∈ LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ)) :=
  actualCapBoundaryBandBalance x d p _ _ (physicalNamedAdjacentBoundary x d p k i)
theorem actualBalancedEquiv_recovers_named_membrane (k : Fin (n p)) (i : Fin 2) :
    actualFilledCapH2Equiv x d p ⟨physicalAdjacentBandArray x d p k i,physicalAdjacentBandArray_balanced x d p k i⟩ =
    sheetClassInFilled x d p (originalInteriorCircle x d i) (currentPreviousSheet (n p) k) k := by
  let b : LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ)) :=
    ⟨_,physicalAdjacentBandArray_balanced x d p k i⟩
  change balancedBandLift x d p b = _
  apply originalFilledBoundaryInjective x d p
  rw [physicalNamedAdjacentBoundary]
  change ((originalWholeCoverδ x d (n p)).hom.comp (balancedBandLift x d p)) b = balancedOverlapBandLinear x d p b
  rw [balancedBandLift_boundary]
  rfl
#print axioms actualBalancedEquiv_recovers_named_membrane
#print axioms physicalNamedAdjacentBoundary
#print axioms nativeSheetClassBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
