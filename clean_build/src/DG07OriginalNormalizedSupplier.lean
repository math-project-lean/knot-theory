import DG07OriginalDiagonalOutput
import DG07OriginalProductNormalization
import DG07OriginalThomNormalization

/-! The actual bounded DG03/DG06 supplier consumed by the P035 receiver.
Both operands of the computed cap are independently pinned: the normal
Thom pullback is the retained AD08 class, and the product class has literal
mu8 readback in products of the very same original positive PD11 charts.
The scalar comparison is absent from the input and is proved downstream. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap
attribute [local irreducible] originalPositiveChart

universe u v

/-- A generic dependent bundle keeps the concrete normalized carrier out
of recursor elaboration. Specialization below fixes all three operands. -/
structure NormalizedSupplierBundle (C : Type u) (T : C → Type v) (P : C → Prop) where
  core : C
  thom_normalization : T core
  product_normalization : P core

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Independently normalized incoming data from the original DG03 and
DG06 packages. No replacement scalar pairing or rescaled Thom/product
pair can satisfy these two separate original normalizations. -/
abbrev OriginalNormalizedDG06Output :=
  NormalizedSupplierBundle (OriginalDG06DiagonalOutput x d n hn)
    (fun core => OriginalDG03ThomNormalization x d n hn (T := core.tube) core.thom)
    (fun core => OriginalPositiveProductClass x d n hn core.tube
      (((relQ (tubeDiagonalPair core.tube)).homologyπ 8).hom core.product_support_cycle))

theorem originalNormalizedThom_cube (D6 : OriginalNormalizedDG06Output x d n hn)
    (p : doubleTop x d n hn) :
    (originalNormalThomPullback x d n hn D6.thom_normalization.geometry D6.core.thom p).hom
        AD08.OriginalCube.chain = ULift.up (1 : ℚ) :=
  originalThom_positive_cube x d n hn (T := D6.core.tube) D6.core.thom D6.thom_normalization p

theorem originalNormalizedProduct_nonzero (D6 : OriginalNormalizedDG06Output x d n hn)
    (p : doubleTop x d n hn) :
    ((relQ (tubeDiagonalPair D6.core.tube)).homologyπ 8).hom D6.core.product_support_cycle ≠ 0 :=
  OriginalPositiveProductClass.nonzero x d n hn D6.product_normalization p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
