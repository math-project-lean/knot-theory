import P029AD05RelativeCells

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual SC22 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)
local notation "Labels" => Fin (P022SelectedOrdered.count x d n hn raw)

/-- The exact finite diagonal, with the original P023 relative cochain
object on each original W(indexSet), retains every ordered label. -/
abbrev OriginalRelativeTotalRowCochains (N : ℕ) :=
  (a : actualDiagonal N) →
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) →
      OriginalRelativeCellCochains x d n hn raw l a.val.2

def relativeTotalRowsAsAbsolute (N : ℕ) :
    OriginalRelativeTotalRowCochains x d n hn raw N →ₗ[ℂ]
      TotalRowCochains K U complexCoeff N where
  toFun r a l := relativeCellAsAbsolute x d n hn raw l a.val.2 (r a l)
  map_add' r s := by
    funext a l
    exact (relativeCellAsAbsolute x d n hn raw l a.val.2).map_add (r a l) (s a l)
  map_smul' c r := by
    funext a l
    exact (relativeCellAsAbsolute x d n hn raw l a.val.2).map_smul c (r a l)

theorem relativeTotalRowsAsAbsolute_injective (N : ℕ) :
    Function.Injective (relativeTotalRowsAsAbsolute x d n hn raw N) := by
  intro r s h
  funext a l
  exact relativeCellAsAbsolute_injective x d n hn raw l a.val.2
    (congrFun (congrFun h a) l)

def relativeRowsFromAnnihilator (N : ℕ)
    (f : totalBoundaryAnnihilator U (boundaryLE β K) ℂ complexCoeff N) :
    OriginalRelativeTotalRowCochains x d n hn raw N :=
  fun a l => relativeCellFromAbsolute x d n hn raw l a.val.2
    (totalRowCochainEquiv K U ℂ complexCoeff N f.val a l)
    ((totalBoundary_vanish_iff_cells U (boundaryLE β K) ℂ complexCoeff N f.val).mp
      f.property a l)

theorem relativeRowsFromAnnihilator_asAbsolute (N : ℕ)
    (f : totalBoundaryAnnihilator U (boundaryLE β K) ℂ complexCoeff N) :
    relativeTotalRowsAsAbsolute x d n hn raw N (relativeRowsFromAnnihilator x d n hn raw N f) =
      totalRowCochainEquiv K U ℂ complexCoeff N f.val := by
  funext a l
  exact relativeCellAsAbsolute_fromAbsolute x d n hn raw l a.val.2 _ _

def relativeRowsToAnnihilator (N : ℕ)
    (r : OriginalRelativeTotalRowCochains x d n hn raw N) :
    totalBoundaryAnnihilator U (boundaryLE β K) ℂ complexCoeff N :=
  ⟨(totalRowCochainEquiv K U ℂ complexCoeff N).symm
      (relativeTotalRowsAsAbsolute x d n hn raw N r), by
    apply (totalBoundary_vanish_iff_cells U (boundaryLE β K) ℂ complexCoeff N _).mpr
    intro a l
    rw [(totalRowCochainEquiv K U ℂ complexCoeff N).apply_symm_apply]
    exact relativeCellAsAbsolute_vanish x d n hn raw l a.val.2 (r a l)⟩

theorem relativeRowsToAnnihilator_readback (N : ℕ)
    (r : OriginalRelativeTotalRowCochains x d n hn raw N) :
    totalRowCochainEquiv K U ℂ complexCoeff N
      (relativeRowsToAnnihilator x d n hn raw N r).val =
      relativeTotalRowsAsAbsolute x d n hn raw N r :=
  (totalRowCochainEquiv K U ℂ complexCoeff N).apply_symm_apply _

/-- The annihilator condition on the actual AD05 total is equivalent to
having an original relative cochain at every original local cell. -/
def relativeRowsAnnihilatorEquiv (N : ℕ) :
    totalBoundaryAnnihilator U (boundaryLE β K) ℂ complexCoeff N ≃ₗ[ℂ]
      OriginalRelativeTotalRowCochains x d n hn raw N where
  toFun := relativeRowsFromAnnihilator x d n hn raw N
  invFun := relativeRowsToAnnihilator x d n hn raw N
  left_inv f := by
    apply Subtype.ext
    apply (totalRowCochainEquiv K U ℂ complexCoeff N).injective
    rw [relativeRowsToAnnihilator_readback, relativeRowsFromAnnihilator_asAbsolute]
  right_inv r := by
    apply relativeTotalRowsAsAbsolute_injective x d n hn raw N
    rw [relativeRowsFromAnnihilator_asAbsolute, relativeRowsToAnnihilator_readback]
  map_add' f g := by
    apply relativeTotalRowsAsAbsolute_injective x d n hn raw N
    rw [map_add, relativeRowsFromAnnihilator_asAbsolute,
      relativeRowsFromAnnihilator_asAbsolute, relativeRowsFromAnnihilator_asAbsolute]
    exact (totalRowCochainEquiv K U ℂ complexCoeff N).map_add f.val g.val
  map_smul' c f := by
    apply relativeTotalRowsAsAbsolute_injective x d n hn raw N
    rw [map_smul, relativeRowsFromAnnihilator_asAbsolute,
      relativeRowsFromAnnihilator_asAbsolute]
    exact (totalRowCochainEquiv K U ℂ complexCoeff N).map_smul c f.val

/-- Literal relative-total cochains in the original relative local row
coordinates. The inverse is descent through the same AD05 cokernel. -/
def relativeTotalRowCochainEquiv (N : ℕ) :
    ((nativeRelativeTotal β K U).X N ⟶ complexCoeff) ≃ₗ[ℂ]
      OriginalRelativeTotalRowCochains x d n hn raw N :=
  (relativeTotalCochainEquiv U (boundaryLE β K) ℂ complexCoeff N).trans
    (relativeRowsAnnihilatorEquiv x d n hn raw N)

theorem relativeTotalRowCochainEquiv_readback (N : ℕ)
    (f : (nativeRelativeTotal β K U).X N ⟶ complexCoeff) :
    relativeTotalRowsAsAbsolute x d n hn raw N
      (relativeTotalRowCochainEquiv x d n hn raw N f) =
    totalRowCochainEquiv K U ℂ complexCoeff N
      ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫ f) :=
  relativeRowsFromAnnihilator_asAbsolute x d n hn raw N _

theorem relativeTotalRowCochainEquiv_symm_π (N : ℕ)
    (r : OriginalRelativeTotalRowCochains x d n hn raw N) :
    (P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫
      (relativeTotalRowCochainEquiv x d n hn raw N).symm r =
    (totalRowCochainEquiv K U ℂ complexCoeff N).symm
      (relativeTotalRowsAsAbsolute x d n hn raw N r) :=
  relativeTotalCochainDesc_π U (boundaryLE β K) complexCoeff N _ _

/-- Evaluating the relative coboundary after local quotient injection gives
exactly the unchanged absolute signed AD05 total coboundary. -/
theorem relativeTotalRowCochainEquiv_d_readback (N : ℕ)
    (f : (nativeRelativeTotal β K U).X N ⟶ complexCoeff) :
    relativeTotalRowsAsAbsolute x d n hn raw (N+1)
      (relativeTotalRowCochainEquiv x d n hn raw (N+1)
        ((nativeRelativeTotal β K U).d (N+1) N ≫ f)) =
    totalRowCochainEquiv K U ℂ complexCoeff (N+1)
      ((actualTotalChain K U).d (N+1) N ≫
        ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫ f)) := by
  rw [relativeTotalRowCochainEquiv_readback, ← Category.assoc,
    (P009Relative.relativeTotalπ U (boundaryLE β K)).comm, Category.assoc]

/-- The relative dual differential has the actual horizontal plus
(-1)^p vertical rule, tested on every absolute chain before the exact
relative quotient. -/
theorem relative_total_coboundary_formula (N : ℕ)
    (r : OriginalRelativeTotalRowCochains x d n hn raw N)
    (c : actualTotal K U (N+1)) :
    ((P009Relative.relativeTotalπ U (boundaryLE β K)).f (N+1) ≫
      (nativeRelativeTotal β K U).d (N+1) N ≫
        (relativeTotalRowCochainEquiv x d n hn raw N).symm r).hom c =
    (∑ a : actualDiagonal N,
      (Sigma.desc (relativeTotalRowsAsAbsolute x d n hn raw N r a)).hom
        ((actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom (c (actualDiagonalH a)))) +
    (∑ a : actualDiagonal N, ((-1 : ℤ)^a.val.1) •
      (Sigma.desc (relativeTotalRowsAsAbsolute x d n hn raw N r a)).hom
        ((actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom (c (actualDiagonalV a)))) := by
  rw [← Category.assoc,
    (P009Relative.relativeTotalπ U (boundaryLE β K)).comm, Category.assoc,
    relativeTotalRowCochainEquiv_symm_π]
  exact total_coboundary_formula K U ℂ complexCoeff N _ c

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
