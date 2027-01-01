import KnotHolonomy.ContractRevision20261109.SourceFreeLoopMembrane
import KnotHolonomy.Topology.SingularLoopNaturality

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
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceFreeLoopMembraneMap
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality SourceFreeLoopMembrane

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
end KnotHolonomy.ContractRevision20261109.SourceFreeLoopMembraneMap
