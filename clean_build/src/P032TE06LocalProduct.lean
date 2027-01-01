import P032TE06RelativeClass
import P032TE06Kronecker

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

structure OriginalRelativeRepresentative (X : TopCat.{0}) (x : X) (r : ℕ)
    (w : (originalPunctureRelative X x).homology (r+1)) where
  chain : (chainComplexQ X).X (r+1)
  cycle : originalPunctureRelativeCycle X x r chain
  class_eq : originalPunctureClass X x r chain cycle = w

theorem originalRelativeRepresentative_exists (X : TopCat.{0}) (x : X) (r : ℕ)
    (w : (originalPunctureRelative X x).homology (r+1)) :
    Nonempty (OriginalRelativeRepresentative X x r w) := by
  let Q := originalPunctureRelative X x
  let A := Q.sc (r+1)
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ (r+1))).mp inferInstance w
  let zk := A.moduleCatCyclesIso.hom z
  obtain ⟨a,ha⟩ := originalPunctureProjection_surjective X x (r+1) zk.val
  have hk : Q.d (r+1) r zk.val = 0 := by
    have he : zk.val = Q.iCycles (r+1) z :=
      ConcreteCategory.congr_hom A.moduleCatCyclesIso_hom_i z
    rw [he]
    exact ConcreteCategory.congr_hom (Q.iCycles_d (r+1) r) z
  have hc : originalPunctureRelativeCycle X x r a := by
    apply (originalPunctureRelativeCycle_iff X x r a).mpr
    rw [ha]
    exact hk
  refine ⟨⟨a,hc,?_⟩⟩
  have hchain : originalPunctureClosedChain X x r a hc = zk := Subtype.ext ha
  change P032CycleAlgebra.closedClass A _ = w
  rw [hchain]
  have hcycle : A.moduleCatCyclesIso.inv zk = z :=
    ConcreteCategory.congr_hom A.moduleCatCyclesIso.hom_inv_id z
  change A.homologyπ (A.moduleCatCyclesIso.inv zk) = w
  rw [hcycle]
  exact hz

def originalRelativeRepresentative (X : TopCat.{0}) (x : X) (r : ℕ)
    (w : (originalPunctureRelative X x).homology (r+1)) :
    OriginalRelativeRepresentative X x r w :=
  Classical.choice (originalRelativeRepresentative_exists X x r w)

/-- A genuine local cross product in the point-complement relative homology. -/
def originalLocalProduct (X Y : TopCat.{0}) (x : X) (y : Y)
    (a : (originalPunctureRelative X x).homology 2)
    (b : (originalPunctureRelative Y y).homology 2) :
    (originalPunctureRelative (actualProduct X Y) (x,y)).homology 4 :=
  let A := originalRelativeRepresentative X x 1 a
  let B := originalRelativeRepresentative Y y 1 b
  originalPunctureClass (actualProduct X Y) (x,y) 3
    (original22ShuffleCycleChain X Y A.chain B.chain)
    (originalShuffle22_puncture_relativeCycle X Y x y A.chain B.chain A.cycle B.cycle)

/-- All representative choices give exactly the same class, by explicit
degree-five boundaries and actual puncture-supported chains. -/
theorem originalLocalProduct_representatives (X Y : TopCat.{0}) (x : X) (y : Y)
    (a : (chainComplexQ X).X 2) (b : (chainComplexQ Y).X 2)
    (ha : originalPunctureRelativeCycle X x 1 a)
    (hb : originalPunctureRelativeCycle Y y 1 b) :
    originalLocalProduct X Y x y (originalPunctureClass X x 1 a ha)
      (originalPunctureClass Y y 1 b hb) =
      originalPunctureClass (actualProduct X Y) (x,y) 3
        (original22ShuffleCycleChain X Y a b)
        (originalShuffle22_puncture_relativeCycle X Y x y a b ha hb) := by
  let A := originalRelativeRepresentative X x 1 (originalPunctureClass X x 1 a ha)
  let B := originalRelativeRepresentative Y y 1 (originalPunctureClass Y y 1 b hb)
  apply (originalPunctureClass_eq_iff (actualProduct X Y) (x,y) 3 _ _ _ _).mpr
  exact originalShuffle22_puncture_relativeCongruent X Y x y A.chain a B.chain b
    ((originalPunctureClass_eq_iff X x 1 _ _ _ _).mp A.class_eq)
    ((originalPunctureClass_eq_iff Y y 1 _ _ _ _).mp B.class_eq) ha B.cycle

theorem originalAbsoluteCycle_relative (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : (chainComplexQ X).cycles (r+1)) :
    originalPunctureRelativeCycle X x r ((chainComplexQ X).iCycles (r+1) z) := by
  change (chainComplexQ X).d (r+1) r ((chainComplexQ X).iCycles (r+1) z) ∈ _
  rw [originalCycle_boundary_zero]
  exact (originalPunctureSupports X x r).zero_mem

theorem originalAbsoluteCycle_point_class (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : (chainComplexQ X).cycles (r+1)) :
    originalPunctureClass X x r ((chainComplexQ X).iCycles (r+1) z)
      (originalAbsoluteCycle_relative X x r z) =
      HomologicalComplex.homologyMap (originalPunctureProjection X x) (r+1)
        ((chainComplexQ X).homologyπ (r+1) z) := by
  let C := chainComplexQ X
  let Q := originalPunctureRelative X x
  let π := originalPunctureProjection X x
  let A := C.sc (r+1)
  let ak := A.moduleCatCyclesIso.hom z
  let bk := originalPunctureClosedChain X x r (C.iCycles (r+1) z)
    (originalAbsoluteCycle_relative X x r z)
  have hchain : ak.val = C.iCycles (r+1) z :=
    ConcreteCategory.congr_hom A.moduleCatCyclesIso_hom_i z
  have hcycle : A.moduleCatCyclesIso.inv ak = z :=
    ConcreteCategory.congr_hom A.moduleCatCyclesIso.hom_inv_id z
  have hclass : P032CycleAlgebra.closedClass A ak = C.homologyπ (r+1) z := by
    change A.homologyπ (A.moduleCatCyclesIso.inv ak) = _
    rw [hcycle]
    rfl
  have h := P032CycleAlgebra.closedClass_map A
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) (r+1)).map π)
    ak bk (by change π.f (r+1) (C.iCycles (r+1) z) = π.f (r+1) ak.val; rw [hchain])
  change originalPunctureClass X x r _ _ =
    HomologicalComplex.homologyMap π (r+1) (P032CycleAlgebra.closedClass A ak) at h
  exact h.trans (congrArg (HomologicalComplex.homologyMap π (r+1)) hclass)

#print axioms originalLocalProduct
#print axioms originalLocalProduct_representatives
#print axioms originalAbsoluteCycle_point_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
