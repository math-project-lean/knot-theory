import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30OriginalWholeCurtainCover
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
variable (n : ℕ) (hn : 0<n) (j : Fin n)
private abbrev liftj := wholeSlitSheet x d n (currentNumberedRadialSheet x d n hn j)
private abbrev fj (s : SourceCapSlit x d) := capCoverInclusion x d n (liftj x d n hn j s)
def actualBaseW : Set (SourceCapSlit x d) :=
  {s | (sourceCapSlitInclusion x d s).val ∈ curtainBallNeighborhood x d}
theorem trueSheetOverWholeV (s : SourceCapSlit x d) :
    fj x d n hn j s ∈ originalWholeV x d n ↔ s ∈ actualBaseW x d := by
  change (capCyclicCoverProjection x d n (liftj x d n hn j s)).val ∈ curtainBallNeighborhood x d ↔ s ∈ actualBaseW x d
  rw [show capCyclicCoverProjection x d n (liftj x d n hn j s) = sourceCapSlitInclusion x d s from
    congrFun (wholeSlitSheet_projects x d n _) s]
  rfl
def actualOverlapPieceHomeomorph :
    actualBaseW x d ≃ₜ ↥(filledSheetPiece x d n hn j ∩ originalWholeV x d n) := by
  let f := fj x d n hn j
  have emb : IsOpenEmbedding f := (capCoverInclusion_isOpenEmbedding x d n).comp (wholeSlitSheet_openEmbedding x d n _)
  let e : SourceCapSlit x d ≃ₜ range f := emb.isEmbedding.toHomeomorph
  let g (a : ↥(filledSheetPiece x d n hn j ∩ originalWholeV x d n)) : range f := ⟨a.val,a.property.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  exact {
    toFun := fun s => ⟨f s.val,⟨s.val,rfl⟩,(trueSheetOverWholeV x d n hn j s.val).2 s.property⟩
    invFun := fun a => ⟨e.symm (g a),(trueSheetOverWholeV x d n hn j _).1 (by
      have he : f (e.symm (g a)) = a.val := congrArg Subtype.val (e.apply_symm_apply (g a))
      change f (e.symm (g a)) ∈ originalWholeV x d n; rw [he];exact a.property.2)⟩
    left_inv := fun s => Subtype.ext (e.symm_apply_apply s.val)
    right_inv := fun a => Subtype.ext (congrArg (fun a : range f => a.val) (e.apply_symm_apply (g a)))
    continuous_toFun := (emb.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp hg).subtype_mk _ }
#print axioms actualOverlapPieceHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
