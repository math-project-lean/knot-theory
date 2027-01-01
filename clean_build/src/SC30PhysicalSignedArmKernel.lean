import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30OriginalWholeCoverMVMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30PhysicalSectionsOnOriginalBandGenerators
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30PhysicalSheetSumNullity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open scoped BigOperators
variable (p : ℕ)
private abbrev N := p+1
private abbrev coords := Fin 2 → ℚ
private abbrev fiber := CurrentRadialOriginFiber x d (N p)
private abbrev homV := H1Object (originalWholeV x d (N p))
private abbrev homS := H1Object (CapSurface x)
private abbrev lab := currentNumberedRadialSheet x d (N p) (Nat.zero_lt_succ p)
private abbrev band (v : coords) : homS x := (currentOriginalOrderedSurfaceBasis x).equivFun.symm v
/-- Negative V arm on the literal sections of the open overlap pieces. -/
def originalSignedVArm (a : fiber x d p → coords) : homV x d p :=
  -(∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (sectionInV x d (N p) (Nat.zero_lt_succ p) j))).hom
    (band x (a ((lab x d p) j))))
theorem originalSignedArmEndpoint (a : fiber x d p → coords) :
    (H1Functor.map (TopCat.ofHom (wholeVEndpoint x d (N p)))).hom (originalSignedVArm x d p a) =
    -(band x (physicalSheetTotal x d p coords a)) := by
  simp only [originalSignedVArm,map_neg,map_sum]
  congr 1
  have h (j : Fin (N p)) (v : homS x) :
      (H1Functor.map (TopCat.ofHom (wholeVEndpoint x d (N p)))).hom
      ((H1Functor.map (TopCat.ofHom (sectionInV x d (N p) (Nat.zero_lt_succ p) j))).hom v) = v :=
    congrArg (fun f : homS x ⟶ homS x => f.hom v) (actualH1SectionInV_recovers_original x d (N p) (Nat.zero_lt_succ p) j)
  simp_rw [h]
  change (∑ j : Fin (N p), (currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (lab x d p j))) =
    (currentOriginalOrderedSurfaceBasis x).equivFun.symm (∑ j : Fin (N p), a (lab x d p j))
  rw [map_sum]
theorem originalSignedEndpointZeroIff (a : fiber x d p → coords) :
    (H1Functor.map (TopCat.ofHom (wholeVEndpoint x d (N p)))).hom (originalSignedVArm x d p a) = 0 ↔
    a ∈ LinearMap.ker (physicalSheetTotal x d p coords) := by
  rw [originalSignedArmEndpoint,neg_eq_zero,LinearMap.mem_ker]
  exact (currentOriginalOrderedSurfaceBasis x).equivFun.symm.map_eq_zero_iff
private abbrev U := slitOpenPart x d (N p)
private abbrev V := originalWholeV x d (N p)
private abbrev overlap := ↥(U x d p ∩ V x d p)
private abbrev vInc : C(overlap x d p,V x d p) := ContinuousMap.inclusion inter_subset_right
def physicalOverlapSection (j : Fin (N p)) : C(CapSurface x,overlap x d p) :=
  (ContinuousMap.inclusion (show filledSheetPiece x d (N p) (Nat.zero_lt_succ p) j ∩ V x d p ⊆
      U x d p ∩ V x d p from fun {z} hz => ⟨(originalPieceToU x d (N p) (Nat.zero_lt_succ p) j ⟨z,hz⟩).property,hz.2⟩)).comp
    (sectionOnPiece x d (N p) (Nat.zero_lt_succ p) j)
def physicalOverlapBandCycle (a : fiber x d p → coords) : H1Object (overlap x d p) :=
  ∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j))).hom
    (band x (a (lab x d p j)))
theorem physicalOverlapSection_in_V (j : Fin (N p)) :
    H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j)) ≫
    H1Functor.map (TopCat.ofHom (vInc x d p)) =
    H1Functor.map (TopCat.ofHom (sectionInV x d (N p) (Nat.zero_lt_succ p) j)) := by
  rw [←Functor.map_comp]
  rfl
theorem physicalOverlap_signed_V (a : fiber x d p → coords) :
    -((H1Functor.map (TopCat.ofHom (vInc x d p))).hom (physicalOverlapBandCycle x d p a)) =
    originalSignedVArm x d p a := by
  simp only [physicalOverlapBandCycle,originalSignedVArm,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun f : homS x ⟶ homV x d p => f.hom _) (physicalOverlapSection_in_V x d p j)
def projectedOverlapArm : (fiber x d p → coords) →ₗ[ℚ] homS x :=
  -((currentOriginalOrderedSurfaceBasis x).equivFun.symm.toLinearMap.comp (physicalSheetTotal x d p coords))
theorem projectedOverlapArm_actual (a : fiber x d p → coords) :
    projectedOverlapArm x d p a =
    (H1Functor.map (TopCat.ofHom (wholeVEndpoint x d (N p)))).hom
      (-((H1Functor.map (TopCat.ofHom (vInc x d p))).hom (physicalOverlapBandCycle x d p a))) := by
  rw [physicalOverlap_signed_V,originalSignedArmEndpoint]
  rfl
theorem physicalProjectedOverlapNullity : Module.finrank ℚ (LinearMap.ker (projectedOverlapArm x d p)) = p*2 := by
  have h : LinearMap.ker (projectedOverlapArm x d p) = LinearMap.ker (physicalSheetTotal x d p coords) := by
    ext a
    rw [LinearMap.mem_ker,projectedOverlapArm_actual,physicalOverlap_signed_V]
    exact originalSignedEndpointZeroIff x d p a
  rw [h]
  exact physicalTwoBandSheetNullity x d p
open CategoryTheory.Limits
private abbrev seq := originalMVSeq x d (N p)
private abbrev qH := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
def nativeSignedVProjection : H1Object (overlap x d p) ⟶ homV x d p :=
  qH.map (seq x d p).f ≫ qH.map (biprod.snd : (seq x d p).X₂ ⟶ chainComplexQ (V x d p))
theorem nativeSignedVProjection_eq : nativeSignedVProjection x d p =
    -(H1Functor.map (TopCat.ofHom (vInc x d p))) := by
  let f := (seq x d p).f
  let r : (seq x d p).X₂ ⟶ chainComplexQ (V x d p) := biprod.snd
  let b : (seq x d p).X₁ ⟶ chainComplexQ (V x d p) := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (vInc x d p))) rationalCoefficient
  have e : f ≫ r = -b := biprod.lift_snd _ _
  change qH.map f ≫ qH.map r = -qH.map b
  rw [←qH.map_comp,e]
  exact qH.map_neg
theorem nativePhysicalArmReadback (a : fiber x d p → coords) :
    ((nativeSignedVProjection x d p ≫ H1Functor.map (TopCat.ofHom (wholeVEndpoint x d (N p)))).hom
      (physicalOverlapBandCycle x d p a)) = projectedOverlapArm x d p a := by
  rw [nativeSignedVProjection_eq,projectedOverlapArm_actual]
  rfl
theorem actualCapBoundaryProjectedArmZero :
    originalWholeCoverδ x d (N p) ≫ nativeSignedVProjection x d p = 0 := by
  have h : originalWholeCoverδ x d (N p) ≫ qH.map (seq x d p).f = 0 := by
    unfold originalWholeCoverδ
    rw [Category.assoc]
    exact (congrArg (fun f => (originalSmallH2Iso x d (N p)).inv ≫ f)
      ((CurrentMVShortExact.currentSmallCoverChainShortExact (X:=TopCat.of (CapFilledCarrier x d (N p))) (U x d p) (V x d p)).δ_comp 2 1 rfl)).trans (comp_zero)
  unfold nativeSignedVProjection
  rw [←Category.assoc,h,zero_comp]
theorem actualCapBoundaryBandBalance (a : fiber x d p → coords)
    (z : (chainComplexQ (CapFilledCarrier x d (N p))).homology 2)
    (hz : (originalWholeCoverδ x d (N p)).hom z = physicalOverlapBandCycle x d p a) :
    a ∈ LinearMap.ker (physicalSheetTotal x d p coords) := by
  apply (originalSignedEndpointZeroIff x d p a).mp
  rw [←physicalOverlap_signed_V,←projectedOverlapArm_actual,←nativePhysicalArmReadback,←hz]
  have e := congrArg (fun f : (chainComplexQ (CapFilledCarrier x d (N p))).homology 2 ⟶ homV x d p => f.hom z)
    (actualCapBoundaryProjectedArmZero x d p)
  change (H1Functor.map _).hom ((nativeSignedVProjection x d p).hom ((originalWholeCoverδ x d (N p)).hom z)) = _
  change (nativeSignedVProjection x d p).hom ((originalWholeCoverδ x d (N p)).hom z) = 0 at e
  rw [e,map_zero]
#print axioms actualCapBoundaryBandBalance
#print axioms nativePhysicalArmReadback
#print axioms physicalProjectedOverlapNullity
#print axioms projectedOverlapArm_actual
#print axioms originalSignedEndpointZeroIff
#print axioms originalSignedArmEndpoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
