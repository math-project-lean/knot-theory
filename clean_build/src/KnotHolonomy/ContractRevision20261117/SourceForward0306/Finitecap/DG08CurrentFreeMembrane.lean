import KnotHolonomy.Topology.SingularLoopNaturality

/-!
Literal singular membranes from an actual free loop contraction.  The two
endpoint paths of the square coincide but are allowed to MOVE.  A constant
triangle at the sheet centre removes the remaining constant edge.  Thus
each membrane has exactly the original loop as boundary, and differences
of membranes with that same boundary are actual singular two-cycles.
The actual filled cap caller must supply its SAME radial maps; no H2 basis
or intersection calculation is assumed or claimed in this module.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Convexity
open scoped Simplicial Topology
universe u
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentFreeMembrane
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass

variable {X : Type u} [TopologicalSpace X]

def freeSquareA (H : C(unitInterval × unitInterval, X)) : (singularSet X) _⦋2⦌ :=
  singularSimplex (H.comp triangleSquareA)

def freeSquareB (H : C(unitInterval × unitInterval, X)) : (singularSet X) _⦋2⦌ :=
  singularSimplex (H.comp triangleSquareB)

theorem freeSquare_shared_diagonal (H : C(unitInterval × unitInterval, X)) :
    (singularSet X).δ 1 (freeSquareA H)=(singularSet X).δ 1 (freeSquareB H) := by
  rw [freeSquareA,freeSquareB,singularSimplex_face,singularSimplex_face]
  congr 1
  ext p
  change H (triangleSquareA (faceMap 1 p))=H (triangleSquareB (faceMap 1 p))
  rw [triangleSquareA_face_one,triangleSquareB_face_one]

theorem freeSquare_shared_side (H : C(unitInterval × unitInterval, X))
    (hside : ∀ t, H (t,0)=H (t,1)) :
    (singularSet X).δ 0 (freeSquareA H)=(singularSet X).δ 2 (freeSquareB H) := by
  rw [freeSquareA,freeSquareB,singularSimplex_face,singularSimplex_face]
  congr 1
  ext p
  change H (triangleSquareA (faceMap 0 p))=H (triangleSquareB (faceMap 2 p))
  rw [triangleSquareA_face_zero,triangleSquareB_face_two]
  exact (hside _).symm

theorem freeSquare_initial (H : C(unitInterval × unitInterval, X)) (e : X)
    (hzero : ∀ t, H (0,t)=e) :
    (singularSet X).δ 2 (freeSquareA H)=constantSimplex 1 e := by
  rw [freeSquareA,singularSimplex_face,constantSimplex]
  congr 1
  ext p
  change H (triangleSquareA (faceMap 2 p))=e
  rw [triangleSquareA_face_two]
  exact hzero _

theorem freeSquare_final (H : C(unitInterval × unitInterval, X))
    {b : X} (γ : Path b b) (hone : ∀ t, H (1,t)=γ t) :
    (singularSet X).δ 0 (freeSquareB H)=pathSimplex γ := by
  rw [freeSquareB,singularSimplex_face,pathSimplex]
  congr 1
  ext p
  change H (triangleSquareB (faceMap 0 p))=γ (oneSimplexHomeomorph p)
  rw [triangleSquareB_face_zero]
  exact hone _

def freeLoopMembrane (H : C(unitInterval × unitInterval, X)) (e : X) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  (singularSet X).ιChainComplex (freeSquareB H) -
    (singularSet X).ιChainComplex (freeSquareA H) +
      (singularSet X).ιChainComplex (constantSimplex 2 e)

theorem freeLoopMembrane_boundary (H : C(unitInterval × unitInterval, X)) (e : X)
    {b : X} (γ : Path b b) (hzero : ∀ t, H (0,t)=e)
    (hone : ∀ t, H (1,t)=γ t) (hside : ∀ t, H (t,0)=H (t,1)) :
    freeLoopMembrane H e ≫ (chainComplexQ X).d 2 1=pathChain γ := by
  rw [freeLoopMembrane,Preadditive.add_comp,Preadditive.sub_comp,
    constantSimplex_boundary,SSet.ιChainComplex_d,SSet.ιChainComplex_d]
  simp [Fin.sum_univ_three,freeSquare_final H γ hone,freeSquare_initial H e hzero,
    freeSquare_shared_diagonal,freeSquare_shared_side H hside,pathChain]
  abel

def freeMembraneDifference (H K : C(unitInterval × unitInterval, X)) (e f : X) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  freeLoopMembrane K f-freeLoopMembrane H e

theorem freeMembraneDifference_cycle
    (H K : C(unitInterval × unitInterval, X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=f) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    freeMembraneDifference H K e f ≫ (chainComplexQ X).d 2 1=0 := by
  rw [freeMembraneDifference,Preadditive.sub_comp,
    freeLoopMembrane_boundary K f γ kzero kone kside,
    freeLoopMembrane_boundary H e γ hzero hone hside,sub_self]

def freeMembraneDifferenceCycle
    (H K : C(unitInterval × unitInterval, X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=f) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).cycles 2 :=
  (chainComplexQ X).liftCycles (freeMembraneDifference H K e f) 1 (by simp)
    (freeMembraneDifference_cycle H K e f γ hzero hone hside kzero kone kside)

theorem freeMembraneDifferenceCycle_iCycles
    (H K : C(unitInterval × unitInterval, X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=f) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    freeMembraneDifferenceCycle H K e f γ hzero hone hside kzero kone kside ≫
      (chainComplexQ X).iCycles 2=freeMembraneDifference H K e f := by
  simp [freeMembraneDifferenceCycle]

def freeMembraneDifferenceClassMap
    (H K : C(unitInterval × unitInterval, X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=f) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).homology 2 :=
  freeMembraneDifferenceCycle H K e f γ hzero hone hside kzero kone kside ≫
    (chainComplexQ X).homologyπ 2

theorem freeMembraneDifference_self (H : C(unitInterval × unitInterval, X)) (e : X) :
    freeMembraneDifference H H e e=0 := sub_self _

theorem freeMembraneDifference_add (H K L : C(unitInterval × unitInterval, X))
    (e f g : X) :
    freeMembraneDifference H K e f+freeMembraneDifference K L f g=
      freeMembraneDifference H L e g := by
  unfold freeMembraneDifference
  abel

#print axioms freeLoopMembrane_boundary
#print axioms freeMembraneDifference_cycle
#print axioms freeMembraneDifferenceClassMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentFreeMembrane

/-! Naturality of the SAME literal three-simplex membrane, its adjacent
two-cycle and actual degree-two singular homology class.  This will apply
to the actual positive deck after the original radial endpoint is supplied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentFreeMembraneMap
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality CurrentFreeMembrane

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem freeSquareA_map (f : C(X,Y)) (H : C(unitInterval × unitInterval,X)) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (freeSquareA H)=freeSquareA (f.comp H) := rfl

theorem freeSquareB_map (f : C(X,Y)) (H : C(unitInterval × unitInterval,X)) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (freeSquareB H)=freeSquareB (f.comp H) := rfl

theorem constantSimplex_map (f : C(X,Y)) (n : ℕ) (e : X) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (constantSimplex n e)=
      constantSimplex n (f e) := rfl

theorem freeLoopMembrane_map (f : C(X,Y)) (H : C(unitInterval × unitInterval,X)) (e : X) :
    freeLoopMembrane H e ≫ (chainMap f).f 2=freeLoopMembrane (f.comp H) (f e) := by
  rw [freeLoopMembrane,Preadditive.add_comp,Preadditive.sub_comp]
  simp only [chainMap,SSet.ι_chainComplexMap_f,freeSquareA_map,freeSquareB_map,
    constantSimplex_map,freeLoopMembrane]

theorem freeMembraneDifference_map (f : C(X,Y))
    (H K : C(unitInterval × unitInterval,X)) (e g : X) :
    freeMembraneDifference H K e g ≫ (chainMap f).f 2=
      freeMembraneDifference (f.comp H) (f.comp K) (f e) (f g) := by
  rw [freeMembraneDifference,Preadditive.sub_comp,freeLoopMembrane_map,freeLoopMembrane_map]
  rfl

theorem freeMembraneDifferenceCycle_map (f : C(X,Y))
    (H K : C(unitInterval × unitInterval,X)) (e g : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=g) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    freeMembraneDifferenceCycle H K e g γ hzero hone hside kzero kone kside ≫
      HomologicalComplex.cyclesMap (chainMap f) 2=
      freeMembraneDifferenceCycle (f.comp H) (f.comp K) (f e) (f g)
        (γ.map f.continuous)
        (fun t => congrArg f (hzero t)) (fun t => congrArg f (hone t))
        (fun t => congrArg f (hside t))
        (fun t => congrArg f (kzero t)) (fun t => congrArg f (kone t))
        (fun t => congrArg f (kside t)) := by
  apply (cancel_mono ((chainComplexQ Y).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    freeMembraneDifferenceCycle_iCycles,freeMembraneDifferenceCycle_iCycles,
    freeMembraneDifference_map]

theorem freeMembraneDifferenceClassMap_map (f : C(X,Y))
    (H K : C(unitInterval × unitInterval,X)) (e g : X) {b : X} (γ : Path b b)
    (hzero : ∀ t, H (0,t)=e) (hone : ∀ t, H (1,t)=γ t)
    (hside : ∀ t, H (t,0)=H (t,1))
    (kzero : ∀ t, K (0,t)=g) (kone : ∀ t, K (1,t)=γ t)
    (kside : ∀ t, K (t,0)=K (t,1)) :
    freeMembraneDifferenceClassMap H K e g γ hzero hone hside kzero kone kside ≫
      HomologicalComplex.homologyMap (chainMap f) 2=
      freeMembraneDifferenceClassMap (f.comp H) (f.comp K) (f e) (f g)
        (γ.map f.continuous)
        (fun t => congrArg f (hzero t)) (fun t => congrArg f (hone t))
        (fun t => congrArg f (hside t))
        (fun t => congrArg f (kzero t)) (fun t => congrArg f (kone t))
        (fun t => congrArg f (kside t)) := by
  unfold freeMembraneDifferenceClassMap
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    freeMembraneDifferenceCycle_map]

#print axioms freeLoopMembrane_map
#print axioms freeMembraneDifferenceCycle_map
#print axioms freeMembraneDifferenceClassMap_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentFreeMembraneMap
