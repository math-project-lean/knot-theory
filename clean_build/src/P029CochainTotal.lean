import P029AD05RelativeRows
import P029PositiveCoordinates
import P029AugmentationComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
open SC20Actual SC22 P022Homological P029AD05Dual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn

abbrev AbsCells (q : ℕ) (s : Finset L) :=
  Cochain (P023OriginalLocalIntegration.species x d n hn (W x d n hn raw s)) q
abbrev RelCells (q : ℕ) (s : Finset L) :=
  RelativeCochain (P023OriginalLocalIntegration.pair x d n hn (W x d n hn raw s)) q

abbrev AbsTotal (N : ℕ) : Type := P029Homogeneous.Total L (AbsCells x d n hn raw) N
abbrev RelTotal (N : ℕ) : Type := P029Homogeneous.Total L (RelCells x d n hn raw) N
abbrev AbsPos : Type := P029Homogeneous.Pos L (AbsCells x d n hn raw)
abbrev RelPos : Type := P029Homogeneous.Pos L (RelCells x d n hn raw)

/-- Absolute local coordinates use the same original supported simplices. -/
def absoluteOriginalRows (N : ℕ) :
    ((absoluteTotal x d n hn raw).X N ⟶ complexCoeff) ≃ₗ[ℂ]
      P029Ordered.OrderedDiagonalModule x d n hn raw (AbsCells x d n hn raw) N :=
  (totalRowCochainEquiv K U ℂ complexCoeff N).trans
    (LinearEquiv.piCongrRight (fun a => LinearEquiv.piCongrRight
      (fun l => originalCellCochainEquiv x d n hn raw l a.val.2)))

/-- Positive homogeneous original absolute cells are the literal AD05 total. -/
def absoluteEquiv (N : ℕ) : AbsTotal x d n hn raw N ≃ₗ[ℂ]
    ((absoluteTotal x d n hn raw).X N ⟶ complexCoeff) :=
  (P029Ordered.coordinateEquiv x d n hn raw (AbsCells x d n hn raw) N).trans
    (absoluteOriginalRows x d n hn raw N).symm

/-- Relative coordinates descend through the unchanged native total quotient. -/
def relativeEquiv (N : ℕ) : RelTotal x d n hn raw N ≃ₗ[ℂ]
    ((relativeTotal x d n hn raw).X N ⟶ complexCoeff) :=
  (P029Ordered.coordinateEquiv x d n hn raw (RelCells x d n hn raw) N).trans
    (relativeTotalRowCochainEquiv x d n hn raw N).symm

@[simp] theorem absoluteEquiv_readback (N : ℕ) (a : AbsTotal x d n hn raw N) :
    absoluteOriginalRows x d n hn raw N (absoluteEquiv x d n hn raw N a) =
      P029Ordered.coordinateEquiv x d n hn raw (AbsCells x d n hn raw) N a :=
  (absoluteOriginalRows x d n hn raw N).apply_symm_apply _

@[simp] theorem relativeEquiv_readback (N : ℕ) (a : RelTotal x d n hn raw N) :
    relativeTotalRowCochainEquiv x d n hn raw N (relativeEquiv x d n hn raw N a) =
      P029Ordered.coordinateEquiv x d n hn raw (RelCells x d n hn raw) N a :=
  (relativeTotalRowCochainEquiv x d n hn raw N).apply_symm_apply _

def absoluteD (N : ℕ) : AbsTotal x d n hn raw N →ₗ[ℂ] AbsTotal x d n hn raw (N+1) :=
  (absoluteEquiv x d n hn raw (N+1)).symm.toLinearMap.comp
    ((P029Augmentation.differential (absoluteTotal x d n hn raw) N).comp
      (absoluteEquiv x d n hn raw N).toLinearMap)

def relativeD (N : ℕ) : RelTotal x d n hn raw N →ₗ[ℂ] RelTotal x d n hn raw (N+1) :=
  (relativeEquiv x d n hn raw (N+1)).symm.toLinearMap.comp
    ((P029Augmentation.differential (relativeTotal x d n hn raw) N).comp
      (relativeEquiv x d n hn raw N).toLinearMap)

@[simp] theorem absoluteD_readback (N : ℕ) (a : AbsTotal x d n hn raw N) :
    absoluteEquiv x d n hn raw (N+1) (absoluteD x d n hn raw N a) =
      (absoluteTotal x d n hn raw).d (N+1) N ≫ absoluteEquiv x d n hn raw N a :=
  (absoluteEquiv x d n hn raw (N+1)).apply_symm_apply _

@[simp] theorem relativeD_readback (N : ℕ) (a : RelTotal x d n hn raw N) :
    relativeEquiv x d n hn raw (N+1) (relativeD x d n hn raw N a) =
      (relativeTotal x d n hn raw).d (N+1) N ≫ relativeEquiv x d n hn raw N a :=
  (relativeEquiv x d n hn raw (N+1)).apply_symm_apply _

theorem absoluteD_square (N : ℕ) :
    (absoluteD x d n hn raw (N+1)).comp (absoluteD x d n hn raw N) = 0 := by
  apply LinearMap.ext
  intro a
  apply (absoluteEquiv x d n hn raw ((N+1)+1)).injective
  change absoluteEquiv x d n hn raw ((N+1)+1)
    (absoluteD x d n hn raw (N+1) (absoluteD x d n hn raw N a)) = _
  rw [absoluteD_readback, absoluteD_readback, LinearMap.zero_apply, LinearEquiv.map_zero,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]

theorem relativeD_square (N : ℕ) :
    (relativeD x d n hn raw (N+1)).comp (relativeD x d n hn raw N) = 0 := by
  apply LinearMap.ext
  intro a
  apply (relativeEquiv x d n hn raw ((N+1)+1)).injective
  change relativeEquiv x d n hn raw ((N+1)+1)
    (relativeD x d n hn raw (N+1) (relativeD x d n hn raw N a)) = _
  rw [relativeD_readback, relativeD_readback, LinearMap.zero_apply, LinearEquiv.map_zero,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]

/-- Full positive product differentials are transported from the actual
AD05 total differential in every degree, retaining its certified square. -/
def absoluteProductD : Module.End ℂ (AbsPos x d n hn raw) :=
  P029Homogeneous.differentialFromGraded L (AbsCells x d n hn raw)
    (absoluteD x d n hn raw)

def relativeProductD : Module.End ℂ (RelPos x d n hn raw) :=
  P029Homogeneous.differentialFromGraded L (RelCells x d n hn raw)
    (relativeD x d n hn raw)

theorem absoluteProductD_square (a : AbsPos x d n hn raw) :
    absoluteProductD x d n hn raw (absoluteProductD x d n hn raw a) = 0 :=
  P029Homogeneous.differentialFromGraded_square L (AbsCells x d n hn raw)
    (absoluteD x d n hn raw) (absoluteD_square x d n hn raw) a

theorem relativeProductD_square (a : RelPos x d n hn raw) :
    relativeProductD x d n hn raw (relativeProductD x d n hn raw a) = 0 :=
  P029Homogeneous.differentialFromGraded_square L (RelCells x d n hn raw)
    (relativeD x d n hn raw) (relativeD_square x d n hn raw) a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
