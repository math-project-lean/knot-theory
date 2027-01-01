import TE03PureAWBidegreeBoundary
import Mathlib.Algebra.DirectSum.Module

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped BigOperators DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- A bidegree with exactly the given total degree. -/
abbrev Bidegree (n : ℕ) := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

/-- The left degree determines the right degree uniquely. This is used
to sum once over every summand, including both endpoints. -/
def awIndexEquiv (n : ℕ) : Fin (n + 1) ≃ Bidegree n where
  toFun i := ⟨(i.val, n - i.val), by
    have hi := i.isLt
    omega⟩
  invFun b := ⟨b.1.1, by
    have hb := b.property
    omega⟩
  left_inv i := Fin.ext rfl
  right_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change n - b.1.1 = b.1.2
      have hb := b.property
      omega

instance instFintypeBidegree (n : ℕ) : Fintype (Bidegree n) :=
  Fintype.ofEquiv (Fin (n + 1)) (awIndexEquiv n)

abbrev awSummand (X Y : TopCat.{0}) {n : ℕ} (b : Bidegree n) : Type :=
  awTarget X Y b.1.1 b.1.2

/-- The actual graded direct sum of rational tensor factors. -/
abbrev awTotal (X Y : TopCat.{0}) (n : ℕ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (⨁ b : Bidegree n, awSummand X Y b)

abbrev awTotalInclusion (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    awSummand X Y b →ₗ[ℚ] awTotal X Y n :=
  DirectSum.lof ℚ (Bidegree n) (fun a : Bidegree n => awSummand X Y a) b

abbrev awTotalComponent (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    awTotal X Y n →ₗ[ℚ] awSummand X Y b :=
  DirectSum.component ℚ (Bidegree n) (fun a : Bidegree n => awSummand X Y a) b

/-- Rewrite only the source grade, via the equation of the bidegree. -/
def awBidegreeAtGrade (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    (chainComplexQ (actualProduct X Y)).X n ⟶ awTarget X Y b.1.1 b.1.2 :=
  eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X b.property.symm) ≫
    actualAWBidegree X Y b.1.1 b.1.2

/-- The actual AW linear map in total degree n, as a finite sum of original
bidegree AW maps followed by genuine direct-sum inclusions. -/
def awTotalMap (X Y : TopCat.{0}) (n : ℕ) :
    (chainComplexQ (actualProduct X Y)).X n ⟶ awTotal X Y n :=
  ModuleCat.ofHom
    (∑ a : Bidegree n,
      (awTotalInclusion X Y n a).comp (awBidegreeAtGrade X Y n a).hom)

theorem awTotalMap_component (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n)
    (z : (chainComplexQ (actualProduct X Y)).X n) :
    awTotalComponent X Y n b (awTotalMap X Y n z) = awBidegreeAtGrade X Y n b z := by
  change awTotalComponent X Y n b
      ((∑ a : Bidegree n,
        (awTotalInclusion X Y n a).comp (awBidegreeAtGrade X Y n a).hom) z) = _
  rw [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single b]
  · change (DFinsupp.single b ((awBidegreeAtGrade X Y n b).hom z) : awTotal X Y n) b = _
    simp
  · intro a _ hab
    change (DFinsupp.single a ((awBidegreeAtGrade X Y n a).hom z) : awTotal X Y n) b = 0
    simp [hab]
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

/-- In the literal degree p+q, the coordinate is the original map with
no remaining source-grade transport. -/
theorem awTotalMap_component_canonical (X Y : TopCat.{0}) (p q : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X (p + q)) :
    awTotalComponent X Y (p + q) ⟨(p, q), rfl⟩ (awTotalMap X Y (p + q) z) =
      actualAWBidegree X Y p q z := by
  rw [awTotalMap_component]
  simp [awBidegreeAtGrade]

#print axioms awTotalMap_component
#print axioms awTotalMap_component_canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
