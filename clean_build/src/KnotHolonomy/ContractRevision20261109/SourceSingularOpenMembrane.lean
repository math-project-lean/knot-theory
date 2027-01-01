import KnotHolonomy.ContractRevision20261109.SourceSingularStripRestriction

/-! Literal lower and upper chains in the indicated subspaces, and their
images in the same ambient space. Range hypotheses are local geometric
obligations; this file never promotes them to original SOURCE assumptions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Convexity
open scoped Simplicial Topology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceSingularOpenMembrane
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SourceSingularSquareSubdivision
open SourceSingularMembraneSplit SourceSingularStripRestriction
variable {X : Type u} [TopologicalSpace X]

def restrictedSquare (H : C(unitInterval × unitInterval,X)) (a b : unitInterval)
    (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) :
    C(unitInterval × unitInterval,U) :=
  ⟨fun q => ⟨H (squareTimeAffine a b q),h q⟩,
    (H.continuous.comp (squareTimeAffine a b).continuous).subtype_mk _⟩

theorem restrictedSquare_subtype (H : C(unitInterval × unitInterval,X))
    (a b : unitInterval) (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) :
    (ContinuousMap.subtypeVal U).comp (restrictedSquare H a b U h)=
      H.comp (squareTimeAffine a b) := rfl

theorem restrictedSquare_side (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a b : unitInterval)
    (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) (t : unitInterval) :
    restrictedSquare H a b U h (t,0)=restrictedSquare H a b U h (t,1) :=
  Subtype.ext (hside (affineTime a b t))

def restrictedStrip (H : C(unitInterval × unitInterval,X)) (a b : unitInterval)
    (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) :
    rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2 :=
  vertexStrip (restrictedSquare H a b U h) 0 1

theorem restrictedStrip_map (H : C(unitInterval × unitInterval,X))
    (a b : unitInterval) (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) :
    restrictedStrip H a b U h ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2=
      vertexStrip H a b := by
  rw [restrictedStrip,vertexStrip_map,restrictedSquare_subtype,vertexStrip_affineTime]

theorem restrictedStrip_boundary (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a b : unitInterval)
    (U : Set X) (h : ∀ q,H (squareTimeAffine a b q)∈U) :
    restrictedStrip H a b U h ≫ (chainComplexQ U).d 2 1=
      pathChain (squareLevelLoop (restrictedSquare H a b U h)
        (restrictedSquare_side H hside a b U h) 1)-
      pathChain (squareLevelLoop (restrictedSquare H a b U h)
        (restrictedSquare_side H hside a b U h) 0) :=
  vertexStrip_boundary _ _ 0 1

def lowerMembrane (H : C(unitInterval × unitInterval,X)) (e : X)
    (a : unitInterval) (U : Set X) (he : e∈U)
    (h : ∀ q,H (squareTimeAffine 0 a q)∈U) :
    rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2 :=
  restrictedStrip H 0 a U h+(singularSet U).ιChainComplex (constantSimplex 2 ⟨e,he⟩)

theorem lowerMembrane_map (H : C(unitInterval × unitInterval,X)) (e : X)
    (a : unitInterval) (U : Set X) (he : e∈U)
    (h : ∀ q,H (squareTimeAffine 0 a q)∈U) :
    lowerMembrane H e a U he h ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2=
      vertexStrip H 0 a+(singularSet X).ιChainComplex (constantSimplex 2 e) := by
  rw [lowerMembrane,Preadditive.add_comp,restrictedStrip_map]
  simp only [chainMap,SSet.ι_chainComplexMap_f,constantSimplex_map,ContinuousMap.subtypeVal_apply]

theorem lowerMembrane_boundary (H : C(unitInterval × unitInterval,X)) (e : X)
    (hzero : ∀ t,H (0,t)=e) (hside : ∀ t,H (t,0)=H (t,1))
    (a : unitInterval) (U : Set X) (he : e∈U)
    (h : ∀ q,H (squareTimeAffine 0 a q)∈U) :
    lowerMembrane H e a U he h ≫ (chainComplexQ U).d 2 1=
      pathChain (squareLevelLoop (restrictedSquare H 0 a U h)
        (restrictedSquare_side H hside 0 a U h) 1) := by
  have h0 : ∀ t,restrictedSquare H 0 a U h (0,t)=(⟨e,he⟩ : U) := by
    intro t
    apply Subtype.ext
    change H (affineTime 0 a 0,t)=e
    rw [affineTime_zero]
    exact hzero t
  have h1 : ∀ t,restrictedSquare H 0 a U h (1,t)=
      squareLevelLoop (restrictedSquare H 0 a U h)
        (restrictedSquare_side H hside 0 a U h) 1 t := fun _ => rfl
  have hm : lowerMembrane H e a U he h=
      freeLoopMembrane (restrictedSquare H 0 a U h) ⟨e,he⟩ := by
    rw [lowerMembrane,restrictedStrip,vertexStrip_full]
    rfl
  rw [hm]
  exact freeLoopMembrane_boundary _ _ _ h0 h1 (restrictedSquare_side H hside 0 a U h)

theorem splitMembrane_from_subspaces (H : C(unitInterval × unitInterval,X)) (e : X)
    (a : unitInterval) (U V : Set X) (he : e∈U)
    (hU : ∀ q,H (squareTimeAffine 0 a q)∈U)
    (hV : ∀ q,H (squareTimeAffine a 1 q)∈V) :
    lowerMembrane H e a U he hU ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2+
      restrictedStrip H a 1 V hV ≫ (chainMap (ContinuousMap.subtypeVal V)).f 2=
      splitMembrane H e a := by
  rw [lowerMembrane_map,restrictedStrip_map]
  unfold splitMembrane
  abel

#print axioms lowerMembrane_boundary
#print axioms splitMembrane_from_subspaces
end KnotHolonomy.ContractRevision20261109.SourceSingularOpenMembrane
