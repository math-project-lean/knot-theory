import P029CochainTotal
import P029AbsoluteAugmentation
import P029RelativeCoordinates
import P029LocalComplex
import P029FiniteConeComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029TotalIntegration
open SC01 DR01 SC20Actual SC22 P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

/-- Literal integration on each original finite-cover cell. -/
def absoluteProductMap : P029Absolute.Pos x d n hn raw →ₗ[ℂ]
    P029CochainTotal.AbsPos x d n hn raw :=
  P029Homogeneous.cellMap L (P029Absolute.Cells x d n hn raw)
    (P029CochainTotal.AbsCells x d n hn raw)
    (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q)

def relativeProductMap : P029RelativeCoordinates.Positive x d n hn raw →ₗ[ℂ]
    P029CochainTotal.RelPos x d n hn raw :=
  P029Homogeneous.cellMap L (P029RelativeCoordinates.Cells x d n hn raw)
    (P029CochainTotal.RelCells x d n hn raw)
    (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q)

def absolute (N : ℕ) : P029Absolute.Total x d n hn raw N →ₗ[ℂ]
    P029CochainTotal.AbsTotal x d n hn raw N where
  toFun a := ⟨absoluteProductMap x d n hn raw a.val,by
    intro q s hs
    change P029LocalComplex.absolute x d n hn (W x d n hn raw s) q (a.val.val q s) = 0
    rw [a.property q s hs,map_zero]⟩
  map_add' a b := Subtype.ext (map_add (absoluteProductMap x d n hn raw) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (absoluteProductMap x d n hn raw) c a.val)

def relative (N : ℕ) : P029RelativeCoordinates.Total x d n hn raw N →ₗ[ℂ]
    P029CochainTotal.RelTotal x d n hn raw N where
  toFun a := ⟨relativeProductMap x d n hn raw a.val,by
    intro q s hs
    change P029LocalComplex.relative x d n hn (W x d n hn raw s) q (a.val.val q s) = 0
    rw [a.property q s hs,map_zero]⟩
  map_add' a b := Subtype.ext (map_add (relativeProductMap x d n hn raw) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (relativeProductMap x d n hn raw) c a.val)

/-- These are cochains on the original AD05 totals, assembled through the
exact ordered-cell equivalences and the actual native relative quotient. -/
def absoluteIntegral (N : ℕ) : P029Absolute.Total x d n hn raw N →ₗ[ℂ]
    ((P029AD05Dual.absoluteTotal x d n hn raw).X N ⟶ complexCoeff) :=
  (P029CochainTotal.absoluteEquiv x d n hn raw N).toLinearMap.comp
    (absolute x d n hn raw N)

def relativeIntegral (N : ℕ) : P029RelativeCoordinates.Total x d n hn raw N →ₗ[ℂ]
    ((P029AD05Dual.relativeTotal x d n hn raw).X N ⟶ complexCoeff) :=
  (P029CochainTotal.relativeEquiv x d n hn raw N).toLinearMap.comp
    (relative x d n hn raw N)

theorem absolute_readback (N : ℕ) (a : P029Absolute.Total x d n hn raw N) :
    P029CochainTotal.absoluteOriginalRows x d n hn raw N (absoluteIntegral x d n hn raw N a) =
      fun (b : AD05T1059.actualDiagonal N)
        (l : AD05H1051.actualOrderedLabels (ι:=Fin (P022SelectedOrdered.count x d n hn raw)) (b.val.1+1)) => P029LocalComplex.absolute x d n hn
        (W x d n hn raw (P022SelectedOrdered.indexSet x d n hn raw l)) b.val.2
        (a.val.val b.val.2 (P022SelectedOrdered.indexSet x d n hn raw l)) := by
  change P029CochainTotal.absoluteOriginalRows x d n hn raw N
    (P029CochainTotal.absoluteEquiv x d n hn raw N (absolute x d n hn raw N a)) = _
  rw [P029CochainTotal.absoluteEquiv_readback]
  rfl

theorem relative_readback (N : ℕ) (a : P029RelativeCoordinates.Total x d n hn raw N) :
    P029AD05Dual.relativeTotalRowCochainEquiv x d n hn raw N (relativeIntegral x d n hn raw N a) =
      fun (b : AD05T1059.actualDiagonal N)
        (l : AD05H1051.actualOrderedLabels (ι:=Fin (P022SelectedOrdered.count x d n hn raw)) (b.val.1+1)) => P029LocalComplex.relative x d n hn
        (W x d n hn raw (P022SelectedOrdered.indexSet x d n hn raw l)) b.val.2
        (a.val.val b.val.2 (P022SelectedOrdered.indexSet x d n hn raw l)) := by
  change P029AD05Dual.relativeTotalRowCochainEquiv x d n hn raw N
    (P029CochainTotal.relativeEquiv x d n hn raw N (relative x d n hn raw N a)) = _
  rw [P029CochainTotal.relativeEquiv_readback]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029TotalIntegration
