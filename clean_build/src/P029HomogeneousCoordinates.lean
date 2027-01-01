import P029OrderedDiagonalEquiv
import P029HomogeneousSupported
import Mathlib.LinearAlgebra.Pi

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

universe v

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
open AD05H1051 AD05T1059 P022SelectedOrdered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension
open DR02OriginalRelativeZeroActualConsumer
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)
attribute [local instance] Classical.propDecidable

variable (C : ℕ → Finset (P023DR04Labels.Label x d n hn raw) → Type v)
  [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]

abbrev OrderedDiagonalModule (N : ℕ) :=
  (a : actualDiagonal N) →
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) →
      C a.val.2 (indexSet x d n hn raw l)

/-- The supported-array equivalence is proved once for arbitrary cell
modules, then specialized to the original fixed label type. -/
abbrev totalSupportedEquiv (N : ℕ) :
    P029Homogeneous.Total Label C N ≃ₗ[ℂ]
      ((b : OriginalPositiveCell x d n hn raw N) → C b.val.1 b.val.2) :=
  P029Homogeneous.totalSupportedEquiv Label C N

/-- Exact coefficient-linear coordinates from the original positive pure
array module to the unchanged AD05 ordered diagonal. -/
def coordinateEquiv (N : ℕ) :
    P029Homogeneous.Total Label C N ≃ₗ[ℂ]
      OrderedDiagonalModule x d n hn raw C N :=
  (totalSupportedEquiv x d n hn raw C N).trans
    ((LinearEquiv.piCongrLeft ℂ
      (fun b : OriginalPositiveCell x d n hn raw N => C b.val.1 b.val.2)
      (orderedDiagonalIndexEquiv x d n hn raw N)).symm.trans
      (LinearEquiv.piCurry ℂ (fun (a : actualDiagonal N)
        (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) =>
          C a.val.2 (indexSet x d n hn raw l))))

@[simp] theorem coordinateEquiv_apply (N : ℕ)
    (f : P029Homogeneous.Total Label C N) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    coordinateEquiv x d n hn raw C N f a l =
      f.val.val a.val.2 (indexSet x d n hn raw l) := rfl

theorem coordinateEquiv_symm_apply (N : ℕ)
    (r : OrderedDiagonalModule x d n hn raw C N) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    ((coordinateEquiv x d n hn raw C N).symm r).val.val
      a.val.2 (indexSet x d n hn raw l) = r a l :=
  congrFun (congrFun ((coordinateEquiv x d n hn raw C N).apply_symm_apply r) a) l

theorem coordinateEquiv_symm_empty (N : ℕ)
    (r : OrderedDiagonalModule x d n hn raw C N) (q : ℕ) :
    ((coordinateEquiv x d n hn raw C N).symm r).val.val q ∅ = 0 :=
  ((coordinateEquiv x d n hn raw C N).symm r).val.property q

theorem coordinateEquiv_symm_offgrade (N : ℕ)
    (r : OrderedDiagonalModule x d n hn raw C N) (q : ℕ) (s : Finset Label)
    (h : q+s.card ≠ N+1) :
    ((coordinateEquiv x d n hn raw C N).symm r).val.val q s = 0 :=
  ((coordinateEquiv x d n hn raw C N).symm r).property q s h

theorem coordinate_ext (N : ℕ) (f g : P029Homogeneous.Total Label C N)
    (h : ∀ (a : actualDiagonal N)
      (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)),
      f.val.val a.val.2 (indexSet x d n hn raw l) =
        g.val.val a.val.2 (indexSet x d n hn raw l)) : f = g := by
  apply (coordinateEquiv x d n hn raw C N).injective
  exact funext (fun a => funext (h a))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
