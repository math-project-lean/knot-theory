import CT05ActualOpenRelativeSmall
noncomputable section
set_option autoImplicit false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05BooleanOpenPushout
open CT05ActualOpenRelativeSmall

def boolSet {X : TopCat.{0}} (U V : Set X) : Bool → Set X
  | false => U
  | true => V

abbrev leftSC {X : TopCat.{0}} (U V : Set X) :=
  TopCat.toSmallSingularSubcomplex (boolSet U V) (i := false) (Set.Subset.rfl : U ⊆ U)
abbrev rightSC {X : TopCat.{0}} (U V : Set X) :=
  TopCat.toSmallSingularSubcomplex (boolSet U V) (i := true) (Set.Subset.rfl : V ⊆ V)
abbrev intoL {X : TopCat.{0}} (U V : Set X) :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
abbrev intoR {X : TopCat.{0}} (U V : Set X) :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))

theorem boolSmallSSetPushout {X : TopCat.{0}} (U V : Set X) :
    IsPushout (intoL U V) (intoR U V) (leftSC U V) (rightSC U V) := by
  let fI := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))
  let fU := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let fV := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D := X.smallSingularSubcomplex (boolSet U V)
  have h_inf : B ⊓ C = A := by
    ext n σ
    change (σ ∈ B.obj n ∧ σ ∈ C.obj n) ↔ σ ∈ A.obj n
    rw [TopCat.mem_range_toSSet_subtypeVal_iff U, TopCat.mem_range_toSSet_subtypeVal_iff V,
      TopCat.mem_range_toSSet_subtypeVal_iff (U ∩ V)]
    exact Set.subset_inter_iff.symm
  have h_sup : B ⊔ C = D := by
    ext n σ
    change (σ ∈ B.obj n ∨ σ ∈ C.obj n) ↔ σ ∈ D.obj n
    rw [TopCat.mem_range_toSSet_subtypeVal_iff U, TopCat.mem_range_toSSet_subtypeVal_iff V,
      TopCat.mem_smallSingularSubcomplex_iff]
    exact ⟨fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),
      fun ⟨b,h⟩ => by cases b; exact Or.inl h; exact Or.inr h⟩
  have sq : SSet.Subcomplex.BicartSq A B C D := ⟨h_sup, h_inf⟩
  have : Mono fI := Functor.map_mono _ _
  have : Mono fU := Functor.map_mono _ _
  have : Mono fV := Functor.map_mono _ _
  refine sq.isPushout.of_iso' (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU)) (asIso (SSet.Subcomplex.toRange fV)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    change fI = intoL U V ≫ fU
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono C.ι]
    change fI = intoR U V ≫ fV
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono D.ι]
    exact (TopCat.toSmallSingularSubcomplex_ι (boolSet U V) (i := false) (Set.Subset.rfl : U ⊆ U)).symm
  · rw [← cancel_mono D.ι]
    exact (TopCat.toSmallSingularSubcomplex_ι (boolSet U V) (i := true) (Set.Subset.rfl : V ⊆ V)).symm

theorem boolSmallChainPushout {X : TopCat.{0}} (U V : Set X) :
    IsPushout (SSet.chainComplexMap (intoL U V) Z) (SSet.chainComplexMap (intoR U V) Z)
      (SSet.chainComplexMap (leftSC U V) Z) (SSet.chainComplexMap (rightSC U V) Z) :=
  (boolSmallSSetPushout U V).map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z)

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

theorem actualCT05RetainedSmallChainPushout :
    let X := TopCat.of (ActualTwoCapAttachment x d G)
    let U : Set X := ambientRetainedOpen x d G
    let V : Set X := ambientCapsOpen x d G
    IsPushout (SSet.chainComplexMap (intoL U V) Z) (SSet.chainComplexMap (intoR U V) Z)
      (SSet.chainComplexMap (leftSC U V) Z) (SSet.chainComplexMap (rightSC U V) Z) :=
  boolSmallChainPushout (X := TopCat.of (ActualTwoCapAttachment x d G))
    (ambientRetainedOpen x d G) (ambientCapsOpen x d G)

#print axioms boolSmallChainPushout
#print axioms actualCT05RetainedSmallChainPushout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05BooleanOpenPushout
