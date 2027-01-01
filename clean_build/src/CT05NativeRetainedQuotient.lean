import CT05BooleanOpenPushout
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05NativeRetainedQuotient
open CT05ActualOpenRelativeSmall CT05BooleanOpenPushout

section Generic
variable {C : Type*} [Category C] [HasZeroMorphisms C]
variable {A B D E Q : C} {a : A ⟶ B} {b : A ⟶ D} {i : B ⟶ E} {j : D ⟶ E}
variable (sq : IsPushout a b i j) [HasCokernel j]
variable (p : B ⟶ Q) (hp : a ≫ p = 0)
variable (colP : IsColimit (CokernelCofork.ofπ p hp))
include sq

private def descP : E ⟶ Q := sq.desc p 0 (by rw [hp, comp_zero])
omit [HasCokernel j] in
private theorem descP_L : i ≫ descP sq p hp = p := sq.inl_desc _ _ _
omit [HasCokernel j] in
private theorem descP_R : j ≫ descP sq p hp = 0 := sq.inr_desc _ _ _

private def forward : cokernel j ⟶ Q := cokernel.desc _ (descP sq p hp) (descP_R sq p hp)
private theorem forward_read : cokernel.π j ≫ forward sq p hp = descP sq p hp := cokernel.π_desc _ _ _

private theorem inverse_condition : a ≫ i ≫ cokernel.π j = 0 := by
  rw [← Category.assoc,sq.w,Category.assoc,cokernel.condition,comp_zero]

private def backward : Q ⟶ cokernel j :=
  colP.desc (CokernelCofork.ofπ (i ≫ cokernel.π j) (inverse_condition sq))

private theorem backward_read : p ≫ backward sq p hp colP = i ≫ cokernel.π j :=
  colP.fac _ WalkingParallelPair.one

def pushoutQuotientIso : cokernel j ≅ Q where
  hom := forward sq p hp
  inv := backward sq p hp colP
  hom_inv_id := by
    apply (cancel_epi (cokernel.π j)).mp
    rw [← Category.assoc, forward_read, Category.comp_id]
    apply sq.hom_ext
    · rw [← Category.assoc, descP_L, backward_read]
    · rw [← Category.assoc, descP_R, zero_comp, cokernel.condition]
  inv_hom_id := by
    have : Epi p := ⟨fun _ _ h => Cofork.IsColimit.hom_ext colP h⟩
    apply (cancel_epi p).mp
    rw [← Category.assoc, backward_read, Category.assoc, forward_read, descP_L, Category.comp_id]

theorem pushoutQuotientIso_inverse_read :
    p ≫ (pushoutQuotientIso sq p hp colP).inv = i ≫ cokernel.π j :=
  backward_read sq p hp colP
end Generic

section Actual
variable {X : TopCat.{0}} (U V : Set X)
private abbrev FZ := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z

def overlapHomeomorph : ↥(U ∩ V) ≃ₜ ↥((Subtype.val : U → X) ⁻¹' V) where
  toFun y := ⟨⟨y.val,y.property.1⟩,y.property.2⟩
  invFun y := ⟨y.val.val,y.val.property,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def overlapIso :
    TopCat.of ↥((Subtype.val : U → X) ⁻¹' V) ≅ TopCat.of ↥(U ∩ V) where
  hom := TopCat.ofHom ⟨(overlapHomeomorph U V).symm,(overlapHomeomorph U V).symm.continuous⟩
  inv := TopCat.ofHom ⟨overlapHomeomorph U V,(overlapHomeomorph U V).continuous⟩
  hom_inv_id := by ext p; rfl
  inv_hom_id := by ext p; rfl

abbrev pL := TopPair.interPair (X := X) U V
abbrev aL := SSet.chainComplexMap (TopPair.toSSetPair.obj (pL U V)).hom Z
abbrev natL := SSet.chainComplexMap (intoL U V) Z
abbrev natR := SSet.chainComplexMap (intoR U V) Z
abbrev iSC := SSet.chainComplexMap (leftSC U V) Z
abbrev jSC := SSet.chainComplexMap (rightSC U V) Z
abbrev qL := (pL U V).singularChainComplexπ Z

private abbrev eL := FZ.mapIso (TopCat.toSSet.mapIso (overlapIso U V))

private theorem eLa : (eL U V).hom ≫ natL U V = aL U V := by
  change FZ.map (TopCat.toSSet.map (overlapIso U V).hom) ≫ FZ.map (intoL U V) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem pSq :
    IsPushout (aL U V) ((eL U V).hom ≫ natR U V) (iSC U V) (jSC U V) := by
  refine (boolSmallChainPushout U V).of_iso' (eL U V) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using eLa U V
  · rw [Iso.refl_hom, Category.comp_id]
  · change iSC U V = iSC U V ≫ 𝟙 _
    exact (Category.comp_id _).symm
  · change jSC U V = jSC U V ≫ 𝟙 _
    exact (Category.comp_id _).symm

def nativeRetainedQuotientIso : cokernel (jSC U V) ≅ (pL U V).singularChainComplex Z :=
  pushoutQuotientIso (pSq U V) (qL U V)
    ((pL U V).cokernelCoforkSingularChainComplex Z).condition
    ((pL U V).isColimitCokernelCoforkSingularChainComplex Z)

theorem nativeRetainedQuotientIso_projection :
    qL U V ≫ (nativeRetainedQuotientIso U V).inv = iSC U V ≫ cokernel.π (jSC U V) :=
  pushoutQuotientIso_inverse_read _ _ _ _

end Actual

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def actualCT05NativeRelativeQuotientIso :=
  nativeRetainedQuotientIso (X := TopCat.of (ActualTwoCapAttachment x d G))
    (ambientRetainedOpen x d G) (ambientCapsOpen x d G)

#print axioms nativeRetainedQuotientIso
#print axioms actualCT05NativeRelativeQuotientIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05NativeRetainedQuotient
