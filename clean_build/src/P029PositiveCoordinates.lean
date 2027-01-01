import P029HomogeneousCoordinates
import P029HomogeneousProduct

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

universe v

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
open AD05H1051 AD05T1059 P022SelectedOrdered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension DR02OriginalRelativeZeroActualConsumer
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)

variable (C : ℕ → Finset (P023DR04Labels.Label x d n hn raw) → Type v)
  [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]

/-- All original positive cells, in all homogeneous degrees, are exactly
the product of the unchanged ordered AD05 diagonals. -/
def positiveCoordinateEquiv :
    P029Homogeneous.Pos Label C ≃ₗ[ℂ]
      (∀ N, OrderedDiagonalModule x d n hn raw C N) :=
  (P029Homogeneous.homogeneousProductEquiv Label C).trans
    (LinearEquiv.piCongrRight (fun N => coordinateEquiv x d n hn raw C N))

@[simp] theorem positiveCoordinateEquiv_apply
    (f : P029Homogeneous.Pos Label C) (N : ℕ) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    positiveCoordinateEquiv x d n hn raw C f N a l =
      f.val a.val.2 (indexSet x d n hn raw l) := by
  change (if a.val.2+(indexSet x d n hn raw l).card=N+1 then
    f.val a.val.2 (indexSet x d n hn raw l) else 0) = _
  have h := a.property
  rw [if_pos (by rw [indexSet_card]; omega)]

theorem positiveCoordinateEquiv_symm_apply
    (r : ∀ N, OrderedDiagonalModule x d n hn raw C N)
    (N : ℕ) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    ((positiveCoordinateEquiv x d n hn raw C).symm r).val
      a.val.2 (indexSet x d n hn raw l) = r N a l := by
  rw [← positiveCoordinateEquiv_apply]
  exact congrFun (congrFun (congrFun
    ((positiveCoordinateEquiv x d n hn raw C).apply_symm_apply r) N) a) l

theorem positiveCoordinateEquiv_symm_empty
    (r : ∀ N, OrderedDiagonalModule x d n hn raw C N) (q : ℕ) :
    ((positiveCoordinateEquiv x d n hn raw C).symm r).val q ∅ = 0 :=
  ((positiveCoordinateEquiv x d n hn raw C).symm r).property q

theorem positive_coordinate_ext (f g : P029Homogeneous.Pos Label C)
    (h : ∀ (N : ℕ) (a : actualDiagonal N)
      (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)),
      f.val a.val.2 (indexSet x d n hn raw l) =
        g.val a.val.2 (indexSet x d n hn raw l)) : f = g := by
  apply (positiveCoordinateEquiv x d n hn raw C).injective
  funext N a l
  rw [positiveCoordinateEquiv_apply, positiveCoordinateEquiv_apply]
  exact h N a l

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
