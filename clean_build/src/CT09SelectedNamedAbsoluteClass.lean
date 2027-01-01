import CT09ActualPrismAbsoluteChain
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SelectedNamedAbsoluteClass
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d


private def cycleKer {A : Type} [TopologicalSpace A]
    (z : (chains A).X 2) (hz : (chains A).d 2 1 z = 0) :
    LinearMap.ker ((chains A).sc 2).g.hom := ⟨z,by
  change (chains A).d 2 ((ComplexShape.down ℕ).next 2) z = 0
  rw [ChainComplex.next_nat_succ 1]
  exact hz⟩

private theorem class_rep {A : Type} [TopologicalSpace A] (c : (chains A).X 2)
    (z : integralSingularHomology 2 A) (h : RepresentsH2 c z) :
    moduleHomologyClass ((chains A).sc 2) (cycleKer c (Classical.choose h)) = z := by
  apply (integralSingularHomologyCycleEquiv 1 A).injective
  refine Eq.trans ?_ (Classical.choose_spec h).symm
  let C := chains A
  let S := C.sc' 3 2 1
  let e := C.isoSc' 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    (ChainComplex.next_nat_succ 1)
  let q := cycleKer c (Classical.choose h)
  let p := moduleCycleMap e.hom q
  have t := moduleHomologyClass_map e.hom q
  change S.moduleCatHomologyIso.hom (ShortComplex.homologyMap e.hom
    (moduleHomologyClass (C.sc 2) q)) = _
  rw [t]
  have k : S.homologyπ ≫ S.moduleCatHomologyIso.hom =
      S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.π := by
    simp [ShortComplex.moduleCatHomologyIso, ShortComplex.moduleCatCyclesIso]
  have kt := ConcreteCategory.congr_hom k (S.moduleCatCyclesIso.inv p)
  change S.moduleCatHomologyIso.hom (moduleHomologyClass S p) =
    S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom (S.moduleCatCyclesIso.inv p)) at kt
  rw [show S.moduleCatCyclesIso.hom (S.moduleCatCyclesIso.inv p) = p from
    ConcreteCategory.congr_hom S.moduleCatCyclesIso.inv_hom_id p] at kt
  refine kt.trans ?_
  rfl

private def shortMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) :
    (chains A).sc 2 ⟶ (chains B).sc 2 :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map (push f)

theorem actual_CT09_coefficient_map_commutes_absolute {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A,B)) :
    ((integerHomology 2).map (push f)) ≫ integerToRationalAbsoluteH B 2 =
    integerToRationalAbsoluteH A 2 ≫
      asIntegerModule.map ((rationalHomology 2).map (qPush (TopCat.ofHom f))) := by
  let ff := qPush (TopCat.ofHom f)
  have h := congrArg ((integerHomology 2).map) (basisCoefficientChain_natural f)
  rw [Functor.map_comp,Functor.map_comp] at h
  have k := (asIntegerHomologyNat 2).hom.naturality ff
  change ((integerHomology 2).map (asIntegerComplex.map ff)) ≫
      ((asIntegerHomologyNat 2).app (awQChains (TopCat.of B))).hom =
    ((asIntegerHomologyNat 2).app (awQChains (TopCat.of A))).hom ≫
      asIntegerModule.map ((rationalHomology 2).map ff) at k
  unfold integerToRationalAbsoluteH
  change ((integerHomology 2).map (push f)) ≫
      (((integerHomology 2).map (basisCoefficientChain B)) ≫
        ((asIntegerHomologyNat 2).app (awQChains (TopCat.of B))).hom) = _
  rw [←Category.assoc,h,Category.assoc,k,←Category.assoc]
  rfl

/-- The very same selected CT08 cap witness yields the original integral
pushforward comparison and its literal rational coefficient readback. -/
theorem actual_CT09_selected_CT08_actual_absolute_class
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface)
    (hz : SourceFundamentalCycle d.disk D.sourceCycle)
    (t : T) (w : AbsoluteH Y 2)
    (F : LiteralCT08SelectedClockCappingFamily x d G t w) :
    let := actualAmbientTopology x d G
    ∃ (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z = 0),
      (integerToRationalAbsoluteH Y 2).hom (classOfActualClosedTwoChain x d G Z hZ) = w ∧
      integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
          (classOfActualClosedTwoChain x d G Z hZ) =
        integralSingularHomologyMap 2 (actualCT09WInX x d G) D.surface ∧
      ((rationalHomology 2).map (qPush (TopCat.ofHom (actualCT09SigmaInX x d G)))).hom w =
        (integerToRationalAbsoluteH X 2).hom
          (integralSingularHomologyMap 2 (actualCT09WInX x d G) D.surface) := by
  let := actualAmbientTopology x d G
  obtain ⟨a,b,_,_,pi,po,inc,out,hi,ho,_,_,_,hseam,hZ,hw⟩ := F D.sourceCycle hz
  let r := (push (exactCT08CoreLift x d G)).f 2 D.sourceCycle + pi + po
  let Z := (push (retainedMap x d G)).f 2 r +
    (push (incomingMap x d G)).f 2 inc - (push (physicalCapMap x d G)).f 2 out
  let s := actualCT09SigmaInX x d G
  let j := actualCT09WInX x d G
  let c := Classical.choose hs
  let cw := cycleKer c (Classical.choose (Classical.choose_spec hs).1)
  let cy := cycleKer Z hZ
  let cz := moduleCycleMap (shortMap s) cy
  let cwX := moduleCycleMap (shortMap j) cw
  have cwC : moduleHomologyClass ((chains W).sc 2) cw = D.surface :=
    class_rep c D.surface (Classical.choose_spec hs).1
  have cyC : moduleHomologyClass ((chains Y).sc 2) cy = classOfActualClosedTwoChain x d G Z hZ :=
    rfl
  obtain ⟨B,hB⟩ := actual_CT09_original_absolute_chain_comparison x d G D hs t pi po a b
    inc out hi ho hZ hseam
  have eB : ∃ w₀ : (chains X).X ((ComplexShape.down ℕ).prev 2),
      (chains X).d ((ComplexShape.down ℕ).prev 2) 2 w₀ = cz.val - cwX.val := by
    rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)]
    refine ⟨B,?_⟩
    change (chains X).d 3 2 B = (push s).f 2 Z - (push j).f 2 c
    rw [hB]
    abel
  have eqX : moduleHomologyClass ((chains X).sc 2) cz = moduleHomologyClass ((chains X).sc 2) cwX :=
    (moduleHomologyClass_eq_iff _ _ _).2 eB
  have eZ := moduleHomologyClass_map (shortMap s) cy
  have eW := moduleHomologyClass_map (shortMap j) cw
  change integralSingularHomologyMap 2 s (moduleHomologyClass ((chains Y).sc 2) cy) =
    moduleHomologyClass ((chains X).sc 2) cz at eZ
  change integralSingularHomologyMap 2 j (moduleHomologyClass ((chains W).sc 2) cw) =
    moduleHomologyClass ((chains X).sc 2) cwX at eW
  rw [cwC] at eW
  rw [cyC] at eZ
  have hc := eZ.trans (eqX.trans eW.symm)
  refine ⟨Z,hZ,hw,hc,?_⟩
  have hn := ConcreteCategory.congr_hom (actual_CT09_coefficient_map_commutes_absolute s)
    (classOfActualClosedTwoChain x d G Z hZ)
  change (integerToRationalAbsoluteH X 2).hom
      (integralSingularHomologyMap 2 s (classOfActualClosedTwoChain x d G Z hZ)) =
    ((rationalHomology 2).map (qPush (TopCat.ofHom s))).hom
      ((integerToRationalAbsoluteH Y 2).hom (classOfActualClosedTwoChain x d G Z hZ)) at hn
  rw [hc,hw] at hn
  exact hn.symm

#print integralSingularHomologyCycleEquiv
#print moduleHomologyClass
#print ShortComplex.moduleCatHomologyIso
#print HomologicalComplex.isoSc'
#print ShortComplex.moduleCatCyclesIso
#check ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom
#print axioms actual_CT09_coefficient_map_commutes_absolute
#print axioms actual_CT09_selected_CT08_actual_absolute_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SelectedNamedAbsoluteClass
