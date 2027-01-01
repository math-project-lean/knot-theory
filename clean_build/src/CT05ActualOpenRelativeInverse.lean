import CT05ActualSmallCochainInverse
import CT05RelativeSupport
import CT05DegreeQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualOpenRelativeInverse
open CT05ActualOpenRelativeSmall CT05ActualSmallCochainInverse

private abbrev Chain := ChainComplex (ModuleCat.{0} ℤ) ℕ

private def evalCokernel {A B Q : Chain} (a : A ⟶ B) (q : B ⟶ Q)
    (z : a ≫ q = 0) (h : IsColimit (CokernelCofork.ofπ q z)) (i : ℕ) :
    IsColimit (CokernelCofork.ofπ (q.f i)
      (show a.f i ≫ q.f i = 0 from congrArg (fun f => f.f i) z)) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) i
  exact (CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ q z) F) (isColimitOfPreserves F h)

section Generic
variable (X : TopCat.{0}) (U : Bool → Set X)
private abbrev pair := TopPair.ofSubset (X := X) (U true)
private abbrev senc := (X.smallSingularSubcomplex U).toSSet
private abbrev ac := (TopCat.toSSet.obj (TopCat.of ↥(U true))).chainComplex Z
private abbrev bc := (TopCat.toSSet.obj X).chainComplex Z
private abbrev sc := (senc X U).chainComplex Z
private abbrev qc := (pair X U).singularChainComplex Z

private def jj : sc X U ⟶ bc X := SSet.chainComplexMap (X.smallSingularSubcomplex U).ι Z
private def aa : ac X U ⟶ sc X U :=
  SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex U (i := true) (fun _ h => h)) Z
private def bb : ac X U ⟶ bc X := SSet.chainComplexMap (TopPair.toSSetPair.obj (pair X U)).hom Z
private def qq : bc X ⟶ qc X U := (pair X U).singularChainComplexπ Z

private theorem aaj : aa X U ≫ jj X U = bb X U := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z).map _ =
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z).map _
  rw [← Functor.map_comp, TopCat.toSmallSingularSubcomplex_ι]
  rfl

private theorem bq : bb X U ≫ qq X U = 0 :=
  ((pair X U).cokernelCoforkSingularChainComplex Z).condition

private abbrev SmallRel := cokernel (aa X U)
private def qS : sc X U ⟶ SmallRel X U := cokernel.π (aa X U)

private def relIn : SmallRel X U ⟶ qc X U :=
  cokernel.desc (aa X U) (jj X U ≫ qq X U) (by rw [← Category.assoc,aaj,bq])

private theorem relIn_read : qS X U ≫ relIn X U = jj X U ≫ qq X U :=
  cokernel.π_desc _ _ _

variable (hu : ∀ b, IsOpen (U b)) (hc : ⋃ b, U b = Set.univ)
private def rr : bc X ⟶ sc X U := TauCeti.smallSingularRetraction Z U hu hc

private theorem jr : jj X U ≫ rr X U hu hc = 𝟙 _ :=
  TauCeti.ι_comp_smallSingularRetraction Z U hu hc

private theorem br : bb X U ≫ rr X U hu hc = aa X U := by
  rw [← aaj, Category.assoc, jr, Category.comp_id]

private def relOut : qc X U ⟶ SmallRel X U :=
  ((pair X U).isColimitCokernelCoforkSingularChainComplex Z).desc
    (CokernelCofork.ofπ (rr X U hu hc ≫ qS X U) (by
      change bb X U ≫ _ = 0
      rw [← Category.assoc, br]; exact cokernel.condition _))

private theorem relOut_read : qq X U ≫ relOut X U hu hc = rr X U hu hc ≫ qS X U :=
  ((pair X U).isColimitCokernelCoforkSingularChainComplex Z).fac _ WalkingParallelPair.one

private theorem read_homInv : relIn X U ≫ relOut X U hu hc = 𝟙 _ := by
  have : Epi (qS X U) := by unfold qS; infer_instance
  apply (cancel_epi (qS X U)).mp
  rw [← Category.assoc, relIn_read, Category.assoc, relOut_read,
    ← Category.assoc, jr, Category.id_comp, Category.comp_id]

private def relIdHomotopy : Homotopy (𝟙 (bc X)) (rr X U hu hc ≫ jj X U) :=
  (TauCeti.singularSmallApproxHomotopy Z U).trans
    (Homotopy.ofEq (TauCeti.smallSingularRetraction_comp_ι Z U hu hc).symm)

private def relChainEquiv : HomotopyEquiv (SmallRel X U) (qc X U) where
  hom := relIn X U
  inv := relOut X U hu hc
  homotopyHomInvId := Homotopy.ofEq (read_homInv X U hu hc)
  homotopyInvHomId := (CT05DegreeQuotient.quotientHomotopy_descends
    (bb X U) (qq X U) (bq X U)
    (evalCokernel (bb X U) (qq X U) (bq X U) ((pair X U).isColimitCokernelCoforkSingularChainComplex Z))
    (relIdHomotopy X U hu hc) (by
      intro i j
      have h := CT05RelativeSupport.smallSubdivisionHomotopy_annihilates_small U i j
      change (jj X U).f i ≫ _ = 0 at h
      have hb : (bb X U).f i = (aa X U).f i ≫ (jj X U).f i :=
        congrArg (fun f => f.f i) (aaj X U).symm
      rw [hb, Category.assoc]
      have h' : (jj X U).f i ≫ (relIdHomotopy X U hu hc).hom i j = 0 := by
        simpa [relIdHomotopy, Homotopy.trans, Homotopy.ofEq, TauCeti.singularSmallApproxHomotopy]
          using h
      rw [h', comp_zero])
    (by simp)
    (by rw [← Category.assoc, relOut_read, Category.assoc, relIn_read, ← Category.assoc])).symm
end Generic

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def actualCT05RelativeCochainInverse (K : CT01Data x d G) :=
  integralCochainDualHomotopyEquiv
    (relChainEquiv (TopCat.of (ActualTwoCapAttachment x d G)) (actualCT05Cover x d G)
      (actualCT05Cover_spec x d G K).1 (actualCT05Cover_spec x d G K).2)

theorem actualCT05_relative_restriction :
    qS (TopCat.of (ActualTwoCapAttachment x d G)) (actualCT05Cover x d G) ≫
      relIn (TopCat.of (ActualTwoCapAttachment x d G)) (actualCT05Cover x d G) =
    jj (TopCat.of (ActualTwoCapAttachment x d G)) (actualCT05Cover x d G) ≫
      (TopPair.ofSubset (X := TopCat.of (ActualTwoCapAttachment x d G)) (ambientCapsOpen x d G)).singularChainComplexπ Z :=
  relIn_read _ _

#print axioms actualCT05RelativeCochainInverse
#print axioms actualCT05_relative_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualOpenRelativeInverse
