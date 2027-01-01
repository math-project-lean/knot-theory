import SC30PhysicalSignedArmKernel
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
open Filter CategoryTheory.Limits AlgebraicTopology
variable (p : ℕ)
private abbrev N := p+1
private abbrev U := slitOpenPart x d (N p)
private abbrev V := originalWholeV x d (N p)
private abbrev actualO := ↥(U x d p ∩ V x d p)
private abbrev piece (j : Fin (N p)) : Set (actualO x d p) :=
  Subtype.val ⁻¹' filledSheetPiece x d (N p) (Nat.zero_lt_succ p) j
private abbrev ep : C(actualO x d p,CapSurface x) := (wholeVEndpoint x d (N p)).comp (ContinuousMap.inclusion inter_subset_right)
private theorem piece_open (j : Fin (N p)) : IsOpen (piece x d p j) :=
  (wholeFilledSheetOpen x d (N p) _ j).preimage continuous_subtype_val
private theorem piece_disj {j k : Fin (N p)} (h : j ≠ k) : Disjoint (piece x d p j) (piece x d p k) :=
  (wholePiecesDisjoint x d (N p) (Nat.zero_lt_succ p) h).preimage _
private theorem exists_piece (z : actualO x d p) : ∃ j, z ∈ piece x d p j := by
  have h : z.val ∈ slitOpenPart x d (N p) := z.property.1
  rw [←wholePiecesUnion x d (N p) (Nat.zero_lt_succ p)] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact ⟨j,hj⟩
private theorem sec_mem (j : Fin (N p)) (a : CapSurface x) :
    physicalOverlapSection x d p j a ∈ piece x d p j :=
  (sectionOnPiece x d (N p) (Nat.zero_lt_succ p) j a).property.1
def separatedCapEndpoint (j : Fin (N p)) : C(actualO x d p,CapSurface x) := by
  classical
  let f (z : actualO x d p) := if z ∈ piece x d p j then ep x d p z else currentOriginalSurfaceBase x
  refine ⟨f,continuous_iff_continuousAt.mpr fun z => ?_⟩
  obtain ⟨k,hk⟩ := exists_piece x d p z
  by_cases h : k = j
  · subst k
    have e : f =ᶠ[𝓝 z] ep x d p := Filter.mem_of_superset ((piece_open x d p j).mem_nhds hk) (fun y hy => if_pos hy)
    exact (ep x d p).continuous.continuousAt.congr_of_eventuallyEq e
  · have e : f =ᶠ[𝓝 z] (fun _ => currentOriginalSurfaceBase x) :=
      Filter.mem_of_superset ((piece_open x d p k).mem_nhds hk) (fun y hy => if_neg (fun h' => disjoint_left.mp (piece_disj x d p h) hy h'))
    exact continuousAt_const.congr_of_eventuallyEq e
theorem separatedSection_on (j : Fin (N p)) :
    (separatedCapEndpoint x d p j).comp (physicalOverlapSection x d p j) = ContinuousMap.id _ := by
  classical
  ext a
  change (if _ then _ else _) = _
  rw [if_pos (sec_mem x d p j a)]
  exact congrArg (fun f : C(CapSurface x,CapSurface x) => f a) (wholeVEndpoint_section x d (N p) _ j)
theorem separatedSection_off {j k : Fin (N p)} (h : k ≠ j) :
    (separatedCapEndpoint x d p j).comp (physicalOverlapSection x d p k) =
    ContinuousMap.const _ (currentOriginalSurfaceBase x) := by
  classical
  apply ContinuousMap.ext
  intro a
  change (if _ then _ else _) = _
  rw [if_neg (fun hj => disjoint_left.mp (piece_disj x d p h) (sec_mem x d p k a) hj)]
  rfl
private theorem h1_const {Y : Type} [TopologicalSpace Y] (a : Y) :
    H1Functor.map (TopCat.ofHom (ContinuousMap.const Y a)) = 0 := by
  let f := TopCat.ofHom (ContinuousMap.const Y PUnit.unit)
  let g := TopCat.ofHom (ContinuousMap.const PUnit a)
  have h : TopCat.ofHom (ContinuousMap.const Y a) = f ≫ g := rfl
  rw [h,H1Functor.map_comp]
  have z : CategoryTheory.Limits.IsZero (H1Functor.obj (TopCat.of PUnit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ) 1 rationalCoefficient (TopCat.of PUnit) (by decide)
  rw [z.eq_of_tgt (H1Functor.map f) 0,zero_comp]
private abbrev num := currentNumberedRadialSheet x d (N p) (Nat.zero_lt_succ p)
private abbrev cf := CurrentRadialOriginFiber x d (N p) → Fin 2 → ℚ
theorem physicalOverlapBandReadout (a : cf x d p) (j : Fin (N p)) :
    (H1Functor.map (TopCat.ofHom (separatedCapEndpoint x d p j))).hom (physicalOverlapBandCycle x d p a) =
    (currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (num x d p j)) := by
  unfold physicalOverlapBandCycle
  rw [map_sum, Finset.sum_eq_single j]
  · let v := (currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (num x d p j))
    have h : H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j)) ≫
        H1Functor.map (TopCat.ofHom (separatedCapEndpoint x d p j)) = 𝟙 _ := by
      rw [← H1Functor.map_comp]
      change H1Functor.map (TopCat.ofHom ((separatedCapEndpoint x d p j).comp (physicalOverlapSection x d p j))) = _
      rw [separatedSection_on];exact H1Functor.map_id _
    exact congrArg (fun f : H1Object (CapSurface x) ⟶ H1Object (CapSurface x) => f.hom v) h
  · intro k _ hk
    have h : H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p k)) ≫
        H1Functor.map (TopCat.ofHom (separatedCapEndpoint x d p j)) = 0 := by
      rw [← H1Functor.map_comp]
      change H1Functor.map (TopCat.ofHom ((separatedCapEndpoint x d p j).comp (physicalOverlapSection x d p k))) = _
      rw [separatedSection_off x d p hk]
      exact h1_const _
    exact congrArg (fun f : H1Object (CapSurface x) ⟶ H1Object (CapSurface x) =>
      f.hom ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (num x d p k)))) h
  · simp
theorem physicalOverlapBandCycle_injective : Function.Injective (physicalOverlapBandCycle x d p) := by
  intro a b h
  funext e
  obtain ⟨j,rfl⟩ := (num x d p).surjective e
  apply (currentOriginalOrderedSurfaceBasis x).equivFun.symm.injective
  rw [←physicalOverlapBandReadout,←physicalOverlapBandReadout,h]
#print axioms physicalOverlapBandCycle_injective
#print axioms separatedSection_on
#print axioms separatedSection_off
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
