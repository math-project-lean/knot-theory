import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
DG01's literal singular restriction and relative forgetful operator.
The copy-map is the positive first copy of the actual filled cap; the
complexes use the retained rational coefficient object. These chain-level
operations do not establish excision or a fundamental-class cap identity.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceEndpointContracts
open GC01
open KnotHolonomy.Geometry.SurfaceHomology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev capTop : TopCat.{0} := TopCat.of (CapFilledCarrier x d n)
abbrev doubleTop : TopCat.{0} := TopCat.of (ActualAuxiliaryDouble x d n hn)

def firstCopyTop : capTop x d n ⟶ doubleTop x d n hn :=
  TopCat.ofHom ⟨inclusion (actualBoundary x d n hn) true,
    inclusion_continuous (actualBoundary x d n hn) true⟩

def foldTop : doubleTop x d n hn ⟶ capTop x d n :=
  TopCat.ofHom ⟨projection (actualBoundary x d n hn),
    projection_continuous (actualBoundary x d n hn)⟩

theorem firstCopy_fold : firstCopyTop x d n hn ≫ foldTop x d n hn = 𝟙 _ := by
  rfl

abbrev capSingular : SSet.{0} := TopCat.toSSet.obj (capTop x d n)
abbrev doubleSingular : SSet.{0} := TopCat.toSSet.obj (doubleTop x d n hn)

abbrev coeff : ModuleCat.{0} ℚ := rationalCoefficient.{0}
abbrev values : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℂ

abbrev firstCopyChain :=
  SSet.chainComplexMap (TopCat.toSSet.map (firstCopyTop x d n hn)) coeff

abbrev foldChain :=
  SSet.chainComplexMap (TopCat.toSSet.map (foldTop x d n hn)) coeff

abbrev CapCochain (k : ℕ) := ((capSingular x d n).chainComplex coeff).X k ⟶ values
abbrev DoubleCochain (k : ℕ) := ((doubleSingular x d n hn).chainComplex coeff).X k ⟶ values

/-- Chain-level precursor of DG01's actual first-copy restriction i*. -/
def firstCopyPullback (k : ℕ) (a : DoubleCochain x d n hn k) : CapCochain x d n k :=
  (firstCopyChain x d n hn).f k ≫ a

theorem firstCopyPullback_d (k : ℕ) (a : DoubleCochain x d n hn k) :
    firstCopyPullback x d n hn (k + 1)
        (((doubleSingular x d n hn).chainComplex coeff).d (k + 1) k ≫ a) =
      ((capSingular x d n).chainComplex coeff).d (k + 1) k ≫
        firstCopyPullback x d n hn k a := by
  unfold firstCopyPullback
  rw [← Category.assoc, ← Category.assoc, (firstCopyChain x d n hn).comm]

#print axioms firstCopyPullback_d
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
