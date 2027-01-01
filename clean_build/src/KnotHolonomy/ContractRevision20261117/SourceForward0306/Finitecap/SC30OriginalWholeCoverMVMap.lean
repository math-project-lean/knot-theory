import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30PhysicalOverlapPieceOverActualBase
noncomputable section
set_option autoImplicit false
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
open SourceCurtainPolarNeighborhood
open CurrentMVShortExact
variable (n : ℕ)
private abbrev U := slitOpenPart x d n
private abbrev V := originalWholeV x d n
private theorem openFamily : ∀ j, IsOpen (![U x d n,V x d n] j) := by
  intro j
  fin_cases j
  · exact (slitUpInFilled_openEmbedding x d n).isOpen_range
  · exact originalWholeV_isOpen x d n
private theorem coverFamily : ⋃ j, ![U x d n,V x d n] j = Set.univ := by
  rw [←originalWholeV_cover x d n]
  ext z
  simp only [mem_iUnion,Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,mem_union]
abbrev originalMVSeq := signedPushoutComplex
  (currentSmallCoverChainPushout (X:=TopCat.of (CapFilledCarrier x d n)) (U x d n) (V x d n)).toCommSq
def originalSmallH2Iso : (originalMVSeq x d n).X₃.homology 2 ≅
    (chainComplexQ (CapFilledCarrier x d n)).homology 2 :=
  TauCeti.smallSingularHomologyIso (X:=TopCat.of (CapFilledCarrier x d n)) rationalCoefficient
    ![U x d n,V x d n] (openFamily x d n) (coverFamily x d n) 2
def originalWholeCoverδ : (chainComplexQ (CapFilledCarrier x d n)).homology 2 ⟶
    (chainComplexQ ↥(U x d n ∩ V x d n)).homology 1 :=
  (originalSmallH2Iso x d n).inv ≫ (currentSmallCoverChainShortExact
    (X:=TopCat.of (CapFilledCarrier x d n)) (U x d n) (V x d n)).δ 2 1 rfl
theorem originalSmall_inclusion_delta :
    (originalSmallH2Iso x d n).hom ≫ originalWholeCoverδ x d n =
    (currentSmallCoverChainShortExact (X:=TopCat.of (CapFilledCarrier x d n))
      (U x d n) (V x d n)).δ 2 1 rfl := by
  exact (originalSmallH2Iso x d n).hom_inv_id_assoc _
#print axioms originalSmall_inclusion_delta
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
