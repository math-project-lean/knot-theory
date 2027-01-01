import DG07CapKronecker

universe uRaw36

/-! The designated SC24 call on actual H2 classes, their actual supported
PD inverse cocycles and their actual external cup. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def originalClassCrossCup (A B : OriginalH2 x d n hn) :
    Cochain (productSSet (originalDoubleSSet x d n hn)) 4 :=
  actualCrossCup (originalDoubleSSet x d n hn) 2 2
    (originalInverseValue x d n hn A) (originalInverseValue x d n hn B)

theorem originalClassCrossCup_closed (A B : OriginalH2 x d n hn) :
    cochainD (productSSet (originalDoubleSSet x d n hn)) 4
      (originalClassCrossCup x d n hn A B) = 0 :=
  actualCrossCup_closed _ _ _ (originalInverseValue_closed x d n hn A)
    (originalInverseValue_closed x d n hn B)

/-- Literal canonical diagonal evaluation for every actual H2 class.
The external cup and both cohomological arguments are constructed, and the
fundamental cycle is the fixed section of the original normalized class. -/
theorem originalClassCrossCup_diagonal (A B : OriginalH2 x d n hn) :
    (originalClassCrossCup x d n hn A B).hom
      ((diagonalOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) = originalIntersectionPairing x d n hn A B :=
  (actualCrossCup_diagonal_evaluation _ _ _ _).trans
    (originalIntersectionPairing_cup x d n hn A B).symm

include raw in
/-- The actual SC24 constructor is consumed at the above concrete cross
cochain. Neither its cocycle property nor the desired scalar equality is
supplied as a new premise. -/
theorem consumeActualSC24OnAllH2 (A B : OriginalH2 x d n hn) :
    (originalClassCrossCup x d n hn A B).hom
      ((shuffleOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn)) = originalIntersectionPairing x d n hn A B := by
  have h := consumeActualSC24 x d n hn raw
    (originalClassCrossCup x d n hn A B) (originalClassCrossCup_closed x d n hn A B)
  exact h.symm.trans (originalClassCrossCup_diagonal x d n hn A B)

def originalRelativeInverseValue (A : OriginalH2 x d n hn) :
    RelativeCochain (TopPair.toSSetPair.obj (originalSupportPair x d n hn A)) 2 :=
  originalRelativeInverseCochain x d n hn A ≫ PD12.originalRationalValueCast

theorem originalInverseValue_forget (A : OriginalH2 x d n hn) :
    originalInverseValue x d n hn A =
      relativeForget (TopPair.toSSetPair.obj (originalSupportPair x d n hn A)) 2
        (originalRelativeInverseValue x d n hn A) := rfl

/-- Each actual inverse cocycle vanishes on the original complement of
its retained compact support, by the original relative quotient. -/
theorem originalInverseValue_outside_support (A : OriginalH2 x d n hn)
    (s : (TopPair.toSSetPair.obj (originalSupportPair x d n hn A)).left _⦋2⦌) :
    simplexValue (originalDoubleSSet x d n hn) 2 (originalInverseValue x d n hn A)
      ((TopPair.toSSetPair.obj (originalSupportPair x d n hn A)).hom.app _ s) = 0 := by
  rw [originalInverseValue_forget]
  exact relativeValue_boundary_zero _ 2 (originalRelativeInverseValue x d n hn A) s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
