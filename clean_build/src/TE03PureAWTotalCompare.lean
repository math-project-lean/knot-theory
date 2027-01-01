import TE03PureAWTotalBoundaryMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The same ordinal selectors, with only the codomain degree reindexed. -/
def awFrontInGrade (p q : ℕ) {n : ℕ} (h : p + q = n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨j.val, by
      have hj : j.val < p + 1 := j.isLt
      omega⟩, fun _ _ hj => hj⟩

def awBackInGrade (p q : ℕ) {n : ℕ} (h : p + q = n) : ⦋q⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨p + j.val, by
      have hj : j.val < q + 1 := j.isLt
      omega⟩, fun _ _ hj => Nat.add_le_add_left hj p⟩

/-- Transport of the literal source grade is exactly transport of the
codomain sizes of the ordinal selectors, not a new singular chain map. -/
theorem awBidegreeFrom_eqToHom_grade (X Y : TopCat.{0}) (p q : ℕ)
    {n : ℕ} (h : p + q = n) :
    eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X h.symm) ≫
        actualAWBidegree X Y p q =
      awBidegreeFrom X Y (awFrontInGrade p q h) (awBackInGrade p q h) := by
  subst n
  have same : actualAWBidegree X Y p q =
      awBidegreeFrom X Y (awFrontInGrade p q rfl) (awBackInGrade p q rfl) := rfl
  simpa only [eqToHom_refl, Category.id_comp] using same

/-- On the bidegree entering the left boundary, the transported ordinal
maps have vertices j and p+1+j, exactly the original raised maps. -/
theorem awBidegreeAtGrade_left (X Y : TopCat.{0}) (p q : ℕ) :
    awBidegreeAtGrade X Y (p + q + 1)
        (leftSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q))) =
      awBidegreeFrom X Y (raisedFront p q) (raisedBack p q) := by
  let b := leftSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q))
  exact awBidegreeFrom_eqToHom_grade X Y (p + 1) q b.property

/-- On the bidegree entering the right boundary the selectors are
unchanged front/back maps with left degree p and right degree q+1. -/
theorem awBidegreeAtGrade_right (X Y : TopCat.{0}) (p q : ℕ) :
    awBidegreeAtGrade X Y (p + q + 1)
        (rightSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q))) =
      awBidegreeFrom X Y (awFront p (q + 1)) (awBack p (q + 1)) := by
  let b := rightSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q))
  exact awBidegreeFrom_eqToHom_grade X Y p (q + 1) b.property

/-- The literal AW map intertwines the actual singular input differential
and the actual total tensor differential in each adjacent degree. -/
theorem awTotalMap_commutes (X Y : TopCat.{0}) (n : ℕ) :
    (chainComplexQ (actualProduct X Y)).d (n + 1) n ≫ awTotalMap X Y n =
      awTotalMap X Y (n + 1) ≫ awTotalBoundary X Y n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b
      (awTotalMap X Y n ((chainComplexQ (actualProduct X Y)).d (n + 1) n z)) =
    awTotalComponent X Y n b (awTotalBoundary X Y n (awTotalMap X Y (n + 1) z))
  rcases b with ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  subst n
  rw [awTotalMap_component_canonical, awTotalBoundary_component]
  change
    actualAWBidegree X Y p q
        ((chainComplexQ (actualProduct X Y)).d (p + q + 1) (p + q) z) =
      leftTensorBoundary X Y p q
          (awTotalComponent X Y (p + q + 1)
            (leftSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q)))
            (awTotalMap X Y (p + q + 1) z)) +
        ((-1 : ℤ) ^ p) •
          rightTensorBoundary X Y p q
            (awTotalComponent X Y (p + q + 1)
              (rightSourceIndex (⟨(p, q), rfl⟩ : Bidegree (p + q)))
              (awTotalMap X Y (p + q + 1) z))
  let b : Bidegree (p + q) := ⟨(p, q), rfl⟩
  have lproj :
      awTotalComponent X Y (p + q + 1) (leftSourceIndex b)
          (awTotalMap X Y (p + q + 1) z) =
        awBidegreeFrom X Y (raisedFront p q) (raisedBack p q) z := by
    refine (awTotalMap_component X Y (p + q + 1) (leftSourceIndex b) z).trans ?_
    exact congrArg
      (fun f : (chainComplexQ (actualProduct X Y)).X (p + q + 1) ⟶
        awTarget X Y (p + 1) q => f z) (awBidegreeAtGrade_left X Y p q)
  have rproj :
      awTotalComponent X Y (p + q + 1) (rightSourceIndex b)
          (awTotalMap X Y (p + q + 1) z) =
        awBidegreeFrom X Y (awFront p (q + 1)) (awBack p (q + 1)) z := by
    refine (awTotalMap_component X Y (p + q + 1) (rightSourceIndex b) z).trans ?_
    exact congrArg
      (fun f : (chainComplexQ (actualProduct X Y)).X (p + q + 1) ⟶
        awTarget X Y p (q + 1) => f z) (awBidegreeAtGrade_right X Y p q)
  refine (congrArg
    (fun f : (chainComplexQ (actualProduct X Y)).X (p + q + 1) ⟶ awTarget X Y p q =>
      f z) (awBidegreeBoundary X Y p q)).trans ?_
  exact congrArg₂ (fun l r => leftTensorBoundary X Y p q l +
      ((-1 : ℤ) ^ p) • rightTensorBoundary X Y p q r) lproj.symm rproj.symm

#print axioms awBidegreeFrom_eqToHom_grade
#print axioms awBidegreeAtGrade_left
#print axioms awBidegreeAtGrade_right
#print axioms awTotalMap_commutes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
