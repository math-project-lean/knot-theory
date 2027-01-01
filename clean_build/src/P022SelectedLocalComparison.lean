import P013LocalLaws
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

open Set Function CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedLocal

open SC20Actual P013Actual P013Local P013SmoothPrism P013Admissible
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

def absoluteFunctor : SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  SSetPair.forget ⋙ Arrow.rightFunc ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff

def boundaryFunctor : SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  SSetPair.forget ⋙ Arrow.leftFunc ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoeff

/-- Lift a pair map into the original restriction when its actual total map
lands in that species. Both boundary and total components retain the original
underlying simplices. -/
def liftPair {P Q : SSetPair.{0}} (f : P ⟶ Q) (K : Q.right.Subcomplex)
    (hf : SSet.Subcomplex.range f.right ≤ K) : P ⟶ Q.restrict K :=
  SSetPair.homMk
    (SSet.Subcomplex.lift f.left (by
      intro a s hs
      obtain ⟨t,rfl⟩ := hs
      change Q.hom.app a (f.left.app a t) ∈ K.obj a
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun g : P.left ⟶ Q.right => g.app a) f.w) t
      change Q.hom.app a (f.left.app a t) = f.right.app a (P.hom.app a t) at hw
      rw [hw]
      exact hf a ⟨P.hom.app a t,rfl⟩))
    (SSet.Subcomplex.lift f.right hf) (by
      ext a s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom
        (congrArg (fun g : P.left ⟶ Q.right => g.app a) f.w) s)

@[reassoc]
theorem liftPair_ι {P Q : SSetPair.{0}} (f : P ⟶ Q) (K : Q.right.Subcomplex)
    (hf : SSet.Subcomplex.range f.right ≤ K) :
    liftPair f K hf ≫ Q.restrictι K = f := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

/-- If a restriction contains every original simplex, its literal inclusion
is an isomorphism. This is used only for genuinely empty local carriers. -/
def fullRestrictionIso (P : SSetPair.{0}) (K : P.right.Subcomplex)
    (hK : SSet.Subcomplex.range (𝟙 P.right) ≤ K) : P.restrict K ≅ P where
  hom := P.restrictι K
  inv := liftPair (𝟙 P) K hK
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  inv_hom_id := liftPair_ι (𝟙 P) K hK

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  {X : Type} [TopologicalSpace X] (E : Set X) (ι : C(X,Filled x d n)) (b : X)
  (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
  (hE : ∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E)

def emptyPairIso [IsEmpty X] : localSmoothPair x d n hn E ι ≅ ordinarySSetPair E :=
  fullRestrictionIso (ordinarySSetPair E) (localSmooth x d n hn ι) (by
    intro a s _
    exact isEmptyElim ((TopCat.toSSetObjEquiv (TopCat.of X) a) s
      (Classical.choice (inferInstance : Nonempty (Convexity.StdSimplex ℝ (Fin (a.unop.len+1)))))))

def emptyAbsoluteEquiv [IsEmpty X] :
    HomotopyEquiv (admissibleChains x d n hn ι) (ordinaryChains (X:=X)) :=
  HomotopyEquiv.ofIso (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    ((SSetPair.forget ⋙ Arrow.rightFunc).mapIso (emptyPairIso x d n hn E ι)))

def emptyBoundaryEquiv [IsEmpty X] :
    HomotopyEquiv ((localSmoothPair x d n hn E ι).left.chainComplex rationalCoeff)
      ((ordinarySSetPair E).left.chainComplex rationalCoeff) :=
  HomotopyEquiv.ofIso (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    ((SSetPair.forget ⋙ Arrow.leftFunc).mapIso (emptyPairIso x d n hn E ι)))

def emptyRelativeEquiv [IsEmpty X] :
    HomotopyEquiv (admissibleRelativeChains x d n hn E ι) (ordinaryRelativeChains E) :=
  HomotopyEquiv.ofIso (((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    (emptyPairIso x d n hn E ι))

/-- The literal constant endpoint sends every ordinary simplex to the
fixed SC20 admissible species. This uses the original constantSmooth proof. -/
theorem constantRange :
    SSet.Subcomplex.range (ordinaryEnd E b H hE).right ≤ localSmooth x d n hn ι := by
  intro a s hs
  obtain ⟨t,rfl⟩ := hs
  change (TopCat.toSSet.map (TopCat.ofHom ι)).app a
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))).app a t) ∈
    (filledSmoothSingular x d n hn).obj a
  have hc : (TopCat.toSSet.map (TopCat.ofHom ι)).app a
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X b))).app a t) =
      (TopCat.toSSetObjEquiv (TopCat.of (Filled x d n)) a).symm
        (ContinuousMap.const _ (ι b)) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (Filled x d n)) a).injective
    ext w
    rfl
  rw [hc]
  exact constantSmooth x d n hn (ι b) a.unop.len

/-- A genuine ordinary-to-admissible pair map obtained from the same local
constant endpoint; it is not a degreewise inverse of the inclusion. -/
def constantLift : ordinarySSetPair E ⟶ localSmoothPair x d n hn E ι :=
  liftPair (ordinaryEnd E b H hE) (localSmooth x d n hn ι)
    (constantRange x d n hn E ι b H hE)

theorem constantLift_inclusion :
    constantLift x d n hn E ι b H hE ≫
      (ordinarySSetPair E).restrictι (localSmooth x d n hn ι) =
    ordinaryEnd E b H hE :=
  liftPair_ι _ _ _

theorem inclusion_constantLift :
    (ordinarySSetPair E).restrictι (localSmooth x d n hn ι) ≫
      constantLift x d n hn E ι b H hE =
    admissibleEnd x d n hn E ι b H hE := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

variable (cert : Certificate x d n hn E ι b H hE)

/-- The original local absolute inclusion is a chain homotopy equivalence.
Both homotopies are the already-proved P013 prisms on the same H. -/
def absoluteEquiv : HomotopyEquiv (admissibleChains x d n hn ι) (ordinaryChains (X:=X)) where
  hom := absoluteInclusion x d n hn ι
  inv := SSet.chainComplexMap (constantLift x d n hn E ι b H hE).right rationalCoeff
  homotopyHomInvId := by
    apply retargetHomotopy (admissibleAbsoluteNormalized x d n hn E ι b H hE cert.extension).symm _ rfl
    change absoluteFunctor.map (admissibleEnd x d n hn E ι b H hE) =
      absoluteFunctor.map ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)) ≫
        absoluteFunctor.map (constantLift x d n hn E ι b H hE)
    rw [← Functor.map_comp, inclusion_constantLift]
  homotopyInvHomId := by
    apply retargetHomotopy (ordinaryAbsoluteNormalized E b H hE).symm _ rfl
    change absoluteFunctor.map (ordinaryEnd E b H hE) =
      absoluteFunctor.map (constantLift x d n hn E ι b H hE) ≫
        absoluteFunctor.map ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι))
    rw [← Functor.map_comp, constantLift_inclusion]

/-- The original relative quotient inclusion is a chain homotopy equivalence,
using the pair map above and the original quotient prisms. -/
def relativeEquiv : HomotopyEquiv (admissibleRelativeChains x d n hn E ι)
    (ordinaryRelativeChains E) where
  hom := relativeInclusion x d n hn E ι
  inv := SSetPair.chainComplexMap (constantLift x d n hn E ι b H hE) rationalCoeff
  homotopyHomInvId := by
    apply retargetHomotopy (admissibleRelativeNormalized x d n hn E ι b H hE cert.extension).symm _ rfl
    change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
        ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
    rw [← Functor.map_comp, inclusion_constantLift]
  homotopyInvHomId := by
    apply retargetHomotopy (ordinaryRelativeNormalized E b H hE).symm _ rfl
    change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
        ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
    rw [← Functor.map_comp, constantLift_inclusion]

/-- The absolute chain inclusion on the same local boundary is also a
homotopy equivalence, with the boundary restriction of the same prisms. -/
def boundaryEquiv :
    HomotopyEquiv ((localSmoothPair x d n hn E ι).left.chainComplex rationalCoeff)
      ((ordinarySSetPair E).left.chainComplex rationalCoeff) where
  hom := SSet.chainComplexMap
    ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)).left rationalCoeff
  inv := SSet.chainComplexMap (constantLift x d n hn E ι b H hE).left rationalCoeff
  homotopyHomInvId := by
    apply retargetHomotopy
      ((admissiblePairHomotopy x d n hn E ι b H hE cert.extension).boundary.sSetChainComplexMap rationalCoeff).symm
    · change boundaryFunctor.map (admissibleEnd x d n hn E ι b H hE) =
        boundaryFunctor.map ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)) ≫
          boundaryFunctor.map (constantLift x d n hn E ι b H hE)
      rw [← Functor.map_comp, inclusion_constantLift]
    · rw [admissibleStart_eq_id]
      exact ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map_id _
  homotopyInvHomId := by
    apply retargetHomotopy
      ((ordinaryCombinatorial E b H hE).boundary.sSetChainComplexMap rationalCoeff).symm
    · change boundaryFunctor.map (ordinaryEnd E b H hE) =
        boundaryFunctor.map (constantLift x d n hn E ι b H hE) ≫
          boundaryFunctor.map ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι))
      rw [← Functor.map_comp, constantLift_inclusion]
    · rw [ordinaryStart_eq_id]
      exact ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map_id _

include cert in
theorem absolute_quasiIso : QuasiIso (absoluteInclusion x d n hn ι) :=
  (absoluteEquiv x d n hn E ι b H hE cert).quasiIso_hom

include cert in
theorem relative_quasiIso : QuasiIso (relativeInclusion x d n hn E ι) :=
  (relativeEquiv x d n hn E ι b H hE cert).quasiIso_hom

include cert in
theorem boundary_quasiIso : QuasiIso
    (SSet.chainComplexMap ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι)).left rationalCoeff) :=
  (boundaryEquiv x d n hn E ι b H hE cert).quasiIso_hom

/-- The inverse on quotients is the chain map induced by the same pair map. -/
theorem inverse_quotient :
    SSet.chainComplexMap (constantLift x d n hn E ι b H hE).right rationalCoeff ≫
      (localSmoothPair x d n hn E ι).chainComplexπ rationalCoeff =
    (ordinarySSetPair E).chainComplexπ rationalCoeff ≫
      SSetPair.chainComplexMap (constantLift x d n hn E ι b H hE) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedLocal
