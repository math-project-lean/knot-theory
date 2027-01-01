import SC30OriginalVSectionsToAxis
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualQDisjointFromIntegral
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
open KnotHolonomy.ContractRevision20261117.SourceForward0306 CategoryTheory.Limits AlgebraicTopology
open scoped BigOperators
private abbrev push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  (H1Functor.map (TopCat.ofHom f)).hom
private theorem push_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (v : H1Object X) :
    push g (push f v) = push (g.comp f) v := by
  have h := H1Functor.map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact (ConcreteCategory.congr_hom h v).symm
private theorem finiteOpenSum {X : Type} [TopologicalSpace X] {J : Type} [DecidableEq J]
    (A : J → Set X) (op : ∀ j, IsOpen (A j)) (dis : Pairwise fun j k => Disjoint (A j) (A k))
    (M : Submodule ℚ (H1Object X)) (single : ∀ j (w : H1Object (A j)), push (ContinuousMap.subtypeVal (A j)) w ∈ M)
    (S : Finset J) : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y,X)),
    (∀ y, ∃ j ∈ S, f y ∈ A j) → ∀ w : H1Object Y, push f w ∈ M := by
  induction S using Finset.induction_on with
  | empty =>
    intro Y _ f cv w
    let : IsEmpty Y := ⟨fun y => by obtain ⟨j,h,-⟩ := cv y; simp at h⟩
    have z : IsZero (H1Object Y) := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ) 1 rationalCoefficient (TopCat.of Y) (by decide)
    have e := z.eq_of_src (H1Functor.map (TopCat.ofHom f)) 0
    change (H1Functor.map (TopCat.ofHom f)).hom w ∈ M
    rw [e];exact M.zero_mem
  | insert j S hj ih =>
    intro Y _ f cv w
    let L : Set Y := f ⁻¹' A j
    let R : Set Y := ⋃ k ∈ (S : Set J), f ⁻¹' A k
    have ol : IsOpen L := (op j).preimage f.continuous
    have orr : IsOpen R := isOpen_iUnion (fun k => isOpen_iUnion (fun _ => (op k).preimage f.continuous))
    have hd : Disjoint L R := by
      apply disjoint_left.mpr
      intro y yl yr
      obtain ⟨k,hk,yk⟩ := mem_iUnion₂.mp yr
      exact disjoint_left.mp (dis (show j ≠ k from fun e => hj (e ▸ hk))) yl yk
    have hc : L ∪ R = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨k,hk,yk⟩ := cv y
      rcases Finset.mem_insert.mp hk with rfl|ks
      · exact Or.inl yk
      · exact Or.inr (mem_iUnion₂.mpr ⟨k,ks,yk⟩)
    obtain ⟨a,b,hw⟩ := PD06.ct08_two_disjoint_open_H1_sum_via_integral Y L R ol orr hd hc w
    change w = push (ContinuousMap.subtypeVal L) a + push (ContinuousMap.subtypeVal R) b at hw
    rw [hw,map_add,push_comp,push_comp]
    apply M.add_mem
    · let g : C(L,A j) := ⟨fun y => ⟨f y.val,y.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have eq : f.comp (ContinuousMap.subtypeVal L) = (ContinuousMap.subtypeVal (A j)).comp g := rfl
      rw [eq,←push_comp]
      exact single _ _
    · apply ih
      intro y
      obtain ⟨k,hk,yk⟩ := mem_iUnion₂.mp y.property
      exact ⟨k,hk,yk⟩
variable (p : ℕ)
private abbrev N := p+1
private abbrev npos := Nat.zero_lt_succ p
private abbrev U := slitOpenPart x d (N p)
private abbrev V := originalWholeV x d (N p)
private abbrev OV := ↥(U x d p ∩ V x d p)
private abbrev P (j : Fin (N p)) : Set (OV x d p) := Subtype.val ⁻¹' filledSheetPiece x d (N p) (npos p) j
private abbrev orig (j : Fin (N p)) := ↥(filledSheetPiece x d (N p) (npos p) j ∩ V x d p)
private abbrev num := currentNumberedRadialSheet x d (N p) (npos p)
private abbrev cf := CurrentRadialOriginFiber x d (N p) → Fin 2 → ℚ
private def unnest (j : Fin (N p)) : P x d p j ≃ₜ orig x d p j where
  toFun a := ⟨a.val.val,a.property,a.val.property.2⟩
  invFun a := ⟨⟨a.val,(originalPieceToU x d (N p) (npos p) j a).property,a.property.2⟩,a.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
private def boxEq (j : Fin (N p)) : ContinuousMap.HomotopyEquiv (CapSurface x) (P x d p j) :=
  (originalPieceCapEquiv x d (N p) (npos p) j).symm.trans (unnest x d p j).symm.toHomotopyEquiv
private theorem box_eq_section (j : Fin (N p)) : (ContinuousMap.subtypeVal (P x d p j)).comp (boxEq x d p j).toFun =
    physicalOverlapSection x d p j := rfl
def physicalOverlapBandLinear : cf x d p →ₗ[ℚ] H1Object (OV x d p) where
  toFun a := physicalOverlapBandCycle x d p a
  map_add' a b := by
    unfold physicalOverlapBandCycle
    change (∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j))).hom
      ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (num x d p j) + b (num x d p j)))) = _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' c a := by
    unfold physicalOverlapBandCycle
    change (∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j))).hom
      ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (c • a (num x d p j)))) = _
    simp only [map_smul,←Finset.smul_sum]
    rfl
private theorem oneSheetValue (j : Fin (N p)) (z : H1Object (CapSurface x)) :
    ∃ a : cf x d p, physicalOverlapBandCycle x d p a = push (physicalOverlapSection x d p j) z := by
  classical
  let A : cf x d p := fun e => if (num x d p).symm e = j then (currentOriginalOrderedSurfaceBasis x).equivFun z else 0
  refine ⟨A,?_⟩
  unfold physicalOverlapBandCycle
  rw [Finset.sum_eq_single j]
  · change push _ ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (A (num x d p j))) = _
    simp [A]
    rfl
  · intro k _ h
    change push _ ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (A (num x d p k))) = 0
    simp [A,h]
  · simp
theorem physicalOverlapBandCycle_surjective : Function.Surjective (physicalOverlapBandCycle x d p) := by
  intro w
  let M := LinearMap.range (physicalOverlapBandLinear x d p)
  have each (j : Fin (N p)) (z : H1Object (P x d p j)) : push (ContinuousMap.subtypeVal (P x d p j)) z ∈ M := by
    let f := H1Functor.map (TopCat.ofHom (boxEq x d p j).toFun)
    let : IsIso f := DG01.absoluteSupportEquiv (boxEq x d p j) 1
    obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance z
    change push (boxEq x d p j).toFun v = z at hv
    rw [←hv,push_comp,box_eq_section]
    exact oneSheetValue x d p j v
  have h := finiteOpenSum (P x d p)
    (fun j => (wholeFilledSheetOpen x d (N p) _ j).preimage continuous_subtype_val)
    (fun _ _ h => (wholePiecesDisjoint x d (N p) (npos p) h).preimage _) M each Finset.univ
    (ContinuousMap.id (OV x d p)) (fun y => by
      have hy : y.val ∈ slitOpenPart x d (N p) := y.property.1
      rw [←wholePiecesUnion x d (N p) (npos p)] at hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact ⟨j,Finset.mem_univ _,hj⟩) w
  change (H1Functor.map (𝟙 _)).hom w ∈ M at h
  rw [H1Functor.map_id] at h
  exact h
def physicalAllOverlapCoordinates : cf x d p ≃ₗ[ℚ] H1Object (OV x d p) :=
  LinearEquiv.ofBijective (physicalOverlapBandLinear x d p)
    ⟨physicalOverlapBandCycle_injective x d p,physicalOverlapBandCycle_surjective x d p⟩
#print axioms physicalAllOverlapCoordinates
#print axioms finiteOpenSum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
