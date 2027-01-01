import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualDoublePairGeometry
import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
The actual quotient-relative cochains of (double F,F₂) and (F,B),
restriction along first copy, and naturality of forgetting the boundary.
There is no new collar, manifold, or orientation assumption.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev actualCapPair : TopPair.{0} :=
  TopPair.ofSubset (X := capTop x d n) (actualBoundary x d n hn)

abbrev actualDoublePair : TopPair.{0} :=
  TopPair.ofSubset (X := doubleTop x d n hn) actualSecondCopy

/-- Map of literal geometric pairs, with left component landing in the second copy. -/
def actualFirstCopyPair : actualCapPair x d n hn ⟶ actualDoublePair x d n hn :=
  TopPair.ofSubsetMap (firstCopyTop x d n hn)
    (fun z hz => (inclusion_true_mem_actualSecondCopy_iff (hn := hn) z).mpr hz)

abbrev capRel := TopPair.toSSetPair.obj (actualCapPair x d n hn)
abbrev doubleRel := TopPair.toSSetPair.obj (actualDoublePair x d n hn)
abbrev firstCopyRel := TopPair.toSSetPair.map (actualFirstCopyPair x d n hn)

abbrev firstCopyRelativeChain := SSetPair.chainComplexMap (firstCopyRel x d n hn) coeff

abbrev CapRelativeCochain (k : ℕ) := ((capRel x d n hn).chainComplex coeff).X k ⟶ values
abbrev DoubleRelativeCochain (k : ℕ) := ((doubleRel x d n hn).chainComplex coeff).X k ⟶ values

def relativePullback (k : ℕ) (a : DoubleRelativeCochain x d n hn k) :
    CapRelativeCochain x d n hn k :=
  (firstCopyRelativeChain x d n hn).f k ≫ a

def forgetCapRelative (k : ℕ) (a : CapRelativeCochain x d n hn k) :
    CapCochain x d n k :=
  ((capRel x d n hn).chainComplexπ coeff).f k ≫ a

def forgetDoubleRelative (k : ℕ) (a : DoubleRelativeCochain x d n hn k) :
    DoubleCochain x d n hn k :=
  ((doubleRel x d n hn).chainComplexπ coeff).f k ≫ a

theorem relativePullback_d (k : ℕ) (a : DoubleRelativeCochain x d n hn k) :
    relativePullback x d n hn (k + 1)
        (((doubleRel x d n hn).chainComplex coeff).d (k + 1) k ≫ a) =
      ((capRel x d n hn).chainComplex coeff).d (k + 1) k ≫
        relativePullback x d n hn k a := by
  unfold relativePullback
  rw [← Category.assoc, ← Category.assoc, (firstCopyRelativeChain x d n hn).comm]

theorem relative_forgetting_square (k : ℕ) (a : DoubleRelativeCochain x d n hn k) :
    firstCopyPullback x d n hn k (forgetDoubleRelative x d n hn k a) =
      forgetCapRelative x d n hn k (relativePullback x d n hn k a) := by
  change (SSet.chainComplexMap (firstCopyRel x d n hn).right coeff).f k ≫
      ((doubleRel x d n hn).chainComplexπ coeff).f k ≫ a =
    ((capRel x d n hn).chainComplexπ coeff).f k ≫
      (firstCopyRelativeChain x d n hn).f k ≫ a
  simpa only [HomologicalComplex.comp_f, Category.assoc] using
    congrArg (fun f : (capRel x d n hn).right.chainComplex coeff ⟶
        (doubleRel x d n hn).chainComplex coeff => f.f k ≫ a)
      (SSetPair.chainComplexπ_naturality coeff (firstCopyRel x d n hn))

abbrev capRelativeH2 := (actualCapPair x d n hn).singularCohomology coeff ℚ values 2
abbrev doubleRelativeH2 := (actualDoublePair x d n hn).singularCohomology coeff ℚ values 2

/-- The restriction arrow whose inverse, if established, would be needed for DG01. -/
def restrictionRelativeH2 : doubleRelativeH2 x d n hn ⟶ capRelativeH2 x d n hn :=
  TopPair.singularCohomologyMap (actualFirstCopyPair x d n hn) 2

#print axioms relativePullback_d
#print axioms relative_forgetting_square
#print axioms restrictionRelativeH2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
