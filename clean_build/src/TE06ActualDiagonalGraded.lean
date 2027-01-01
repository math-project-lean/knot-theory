import TE06OriginalFlipCohomological

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalRationalPull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (a : RationalFunctional Z n) :
    originalRationalPull f n (originalRationalPull g n a) = originalRationalPull (f ≫ g) n a := by
  apply LinearMap.ext
  intro z
  change a ((originalChainPush g).f n ((originalChainPush f).f n z)) =
    a ((originalChainPush (f ≫ g)).f n z)
  exact congrArg (fun F : (chainComplexQ X).X n ⟶ (chainComplexQ Z).X n => a (F z))
    (originalChainPush_comp_f f g n).symm

def originalCupAt (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :=
  originalRationalPull (originalDiagonal X) r (originalCrossAt X X r c a b)

theorem originalCupAt_rev_difference (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    originalCupAt X r (originalReversedTag c) b a -
        ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt X r c a b =
      originalRationalPull (originalDiagonal X) r (originalCrossFlipDifference X X r c a b) := by
  have h := originalRationalPull_comp (originalDiagonal X) (originalFactorFlip X X) r
    (originalCrossAt X X r (originalReversedTag c) b a)
  rw [originalDiagonal_comp_flip] at h
  apply LinearMap.ext
  intro z
  change originalRationalPull (originalDiagonal X) r (originalCrossAt X X r (originalReversedTag c) b a) z -
      ((-1 : ℤ)^(c.1.1*c.1.2)) • originalRationalPull (originalDiagonal X) r (originalCrossAt X X r c a b) z =
    originalRationalPull (originalDiagonal X) r
      (originalRationalPull (originalFactorFlip X X) r (originalCrossAt X X r (originalReversedTag c) b a)) z -
      ((-1 : ℤ)^(c.1.1*c.1.2)) • originalRationalPull (originalDiagonal X) r (originalCrossAt X X r c a b) z
  rw [h]

theorem originalCupAt_reversed_positive_degree (X : TopCat.{0}) (m : ℕ) (c : Bidegree (m+1))
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle X c.1.2 b) :
    originalCupAt X (m+1) (originalReversedTag c) b a -
        ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt X (m+1) c a b =
      originalRationalDelta X m (originalRationalPull (originalDiagonal X) m
        ((originalCrossFlipDifference X X (m+1) c a b).comp ((originalProductHomotopy X X).hom m (m+1)).hom)) := by
  rw [originalCupAt_rev_difference, ← originalRationalPull_delta]
  exact congrArg (fun w : RationalFunctional (actualProduct X X) (m+1) =>
    originalRationalPull (originalDiagonal X) (m+1) w)
    (originalCrossFlipDifference_boundary_exact X X m c a b ha hb)

theorem originalCupAt_reversed_zero_degree (X : TopCat.{0}) (c : Bidegree 0)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    originalCupAt X 0 (originalReversedTag c) b a -
        ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt X 0 c a b = 0 := by
  rw [originalCupAt_rev_difference]
  have h : originalCrossFlipDifference X X 0 c a b = 0 := by
    apply LinearMap.ext
    intro z
    change originalCrossFlipDifference X X 0 c a b z = 0
    have hz := congrArg (fun f : (chainComplexQ (actualProduct X X)).X 0 ⟶
      (chainComplexQ (actualProduct X X)).X 0 => f z) (originalShAW_degreeZero X X)
    change ((actualShuffleChainMap X X).f 0 ((actualAWChainMap X X).f 0 z)) = z at hz
    rw [← hz]
    exact originalCrossFlipDifference_zero_on_shuffle X X 0 c a b _
  rw [h]
  simp only [originalRationalPull, LinearMap.zero_comp]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_diagonal_graded_commutativity (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) (m : ℕ) (c : Bidegree (m+1))
    (a : RationalFunctional Σ₀ c.1.1) (b : RationalFunctional Σ₀ c.1.2)
    (ha : OriginalRationalCocycle Σ₀ c.1.1 a) (hb : OriginalRationalCocycle Σ₀ c.1.2 b) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    originalCupAt Σ₀ (m+1) (originalReversedTag c) b a -
        ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCupAt Σ₀ (m+1) c a b =
      originalRationalDelta Σ₀ m (originalRationalPull (originalDiagonal Σ₀) m
        ((originalCrossFlipDifference Σ₀ Σ₀ (m+1) c a b).comp
          (K.chainData.productHomotopy.hom m (m+1)).hom)) :=
  originalCupAt_reversed_positive_degree Σ₀ m c a b ha hb

#print axioms originalRationalPull_comp
#print axioms originalCupAt_rev_difference
#print axioms originalCupAt_reversed_positive_degree
#print axioms originalCupAt_reversed_zero_degree
#print axioms actual_original_diagonal_graded_commutativity

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
