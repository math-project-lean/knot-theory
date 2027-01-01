import P029CochainTotal
import P029AD05LeadingColumn
import P029HomogeneousProductLaws
import P029OrderedLeading

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
open SC20Actual SC22 AD05H1051 AD05T1059 P022Homological P029AD05Dual
open P022SelectedOrdered P029Ordered P009Relative P009Applications
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)
local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)

theorem absoluteEquiv_original_row (N : ℕ) (f : AbsTotal x d n hn raw N)
    (a : actualDiagonal N) (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    originalCellCochainEquiv x d n hn raw l a.val.2
      (totalRowCochainEquiv K U ℂ complexCoeff N
        (absoluteEquiv x d n hn raw N f) a l) =
      f.val.val a.val.2 (indexSet x d n hn raw l) :=
  congrFun (congrFun (absoluteEquiv_readback x d n hn raw N f) a) l

theorem absoluteD_original_row (N : ℕ) (f : AbsTotal x d n hn raw N)
    (b : actualDiagonal (N+1)) (l : actualOrderedLabels (ι:=Labels) (b.val.1+1)) :
    originalCellCochainEquiv x d n hn raw l b.val.2
      (totalRowCochainEquiv K U ℂ complexCoeff (N+1)
        ((absoluteTotal x d n hn raw).d (N+1) N ≫
          absoluteEquiv x d n hn raw N f) b l) =
      (absoluteD x d n hn raw N f).val.val b.val.2 (indexSet x d n hn raw l) := by
  have h := absoluteEquiv_original_row x d n hn raw (N+1)
    (absoluteD x d n hn raw N f) b l
  rw [absoluteD_readback] at h
  exact h

theorem relativeEquiv_absolute_row (N : ℕ) (f : RelTotal x d n hn raw N)
    (a : actualDiagonal N) (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    totalRowCochainEquiv K U ℂ complexCoeff N
      ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫
        relativeEquiv x d n hn raw N f) a l =
    relativeCellAsAbsolute x d n hn raw l a.val.2
      (f.val.val a.val.2 (indexSet x d n hn raw l)) := by
  have h := congrFun (congrFun
    (relativeTotalRowCochainEquiv_readback x d n hn raw N
      (relativeEquiv x d n hn raw N f)) a) l
  change relativeCellAsAbsolute x d n hn raw l a.val.2
    (relativeTotalRowCochainEquiv x d n hn raw N
      (relativeEquiv x d n hn raw N f) a l) = _ at h
  rw [relativeEquiv_readback, coordinateEquiv_apply] at h
  exact h.symm

theorem relativeD_absolute_row (N : ℕ) (f : RelTotal x d n hn raw N)
    (b : actualDiagonal (N+1)) (l : actualOrderedLabels (ι:=Labels) (b.val.1+1)) :
    relativeCellAsAbsolute x d n hn raw l b.val.2
      ((relativeD x d n hn raw N f).val.val b.val.2 (indexSet x d n hn raw l)) =
    totalRowCochainEquiv K U ℂ complexCoeff (N+1)
      ((absoluteTotal x d n hn raw).d (N+1) N ≫
        ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫
          relativeEquiv x d n hn raw N f)) b l := by
  have h := relativeEquiv_absolute_row x d n hn raw (N+1)
    (relativeD x d n hn raw N f) b l
  rw [relativeD_readback, ← Category.assoc,
    (P009Relative.relativeTotalπ U (boundaryLE β K)).comm, Category.assoc] at h
  exact h.symm

theorem absoluteD_leading_vertical (N : ℕ) (f : AbsTotal x d n hn raw N)
    (a : actualDiagonal N)
    (hlow : ∀ q s, s.card<a.val.1+1 → f.val.val q s=0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    (absoluteD x d n hn raw N f).val.val (a.val.2+1) (indexSet x d n hn raw l) =
    ((-1 : ℤ)^a.val.1) •
      (((P023OriginalLocalIntegration.species x d n hn (orderedOpen x d n hn raw l)).chainComplex
        rationalCoeff).d (a.val.2+1) a.val.2 ≫
          f.val.val a.val.2 (indexSet x d n hn raw l)) := by
  have hh : ∀ b : actualDiagonal N, b.val.1<a.val.1 →
      totalRowCochainEquiv K U ℂ complexCoeff N (absoluteEquiv x d n hn raw N f) b=0 := by
    intro b hb
    funext m
    apply (originalCellCochainEquiv x d n hn raw m b.val.2).injective
    simp only [Pi.zero_apply, LinearEquiv.map_zero]
    rw [absoluteEquiv_original_row]
    exact hlow b.val.2 (indexSet x d n hn raw m) (by rw [indexSet_card]; omega)
  have h := native_leading_vertical K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N (absoluteEquiv x d n hn raw N f)) a hh l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  erw [← absoluteD_original_row x d n hn raw N f (actualDiagonalV a) l, h,
    map_zsmul, originalCellCochainEquiv_d, absoluteEquiv_original_row]
  rfl

theorem absoluteD_leading_zero (N : ℕ) (f : AbsTotal x d n hn raw N)
    (b : actualDiagonal (N+1)) (hq : b.val.2=0)
    (hlow : ∀ q s, s.card<b.val.1+1 → f.val.val q s=0)
    (l : actualOrderedLabels (ι:=Labels) (b.val.1+1)) :
    (absoluteD x d n hn raw N f).val.val b.val.2 (indexSet x d n hn raw l) = 0 := by
  have hh : ∀ a : actualDiagonal N, a.val.1<b.val.1 →
      totalRowCochainEquiv K U ℂ complexCoeff N (absoluteEquiv x d n hn raw N f) a=0 := by
    intro a ha
    funext m
    apply (originalCellCochainEquiv x d n hn raw m a.val.2).injective
    simp only [Pi.zero_apply, LinearEquiv.map_zero]
    rw [absoluteEquiv_original_row]
    exact hlow a.val.2 (indexSet x d n hn raw m) (by rw [indexSet_card]; omega)
  have h := native_leading_zero K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N (absoluteEquiv x d n hn raw N f)) b hq hh l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  rw [← absoluteD_original_row x d n hn raw N f b l, h, map_zero]

theorem relativeD_leading_vertical (N : ℕ) (f : RelTotal x d n hn raw N)
    (a : actualDiagonal N)
    (hlow : ∀ q s, s.card<a.val.1+1 → f.val.val q s=0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    (relativeD x d n hn raw N f).val.val (a.val.2+1) (indexSet x d n hn raw l) =
    ((-1 : ℤ)^a.val.1) •
      (((P023OriginalLocalIntegration.pair x d n hn (orderedOpen x d n hn raw l)).chainComplex
        rationalCoeff).d (a.val.2+1) a.val.2 ≫
          f.val.val a.val.2 (indexSet x d n hn raw l)) := by
  let g := (P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫ relativeEquiv x d n hn raw N f
  have hh : ∀ b : actualDiagonal N, b.val.1<a.val.1 →
      totalRowCochainEquiv K U ℂ complexCoeff N g b=0 := by
    intro b hb
    funext m
    change totalRowCochainEquiv K U ℂ complexCoeff N
      ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫
        relativeEquiv x d n hn raw N f) b m=0
    rw [relativeEquiv_absolute_row,
      hlow b.val.2 (indexSet x d n hn raw m) (by rw [indexSet_card]; omega), map_zero]
  have h := native_leading_vertical K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N g) a hh l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  apply relativeCellAsAbsolute_injective x d n hn raw l (a.val.2+1)
  erw [relativeD_absolute_row x d n hn raw N f (actualDiagonalV a) l,
    map_zsmul, relativeCellAsAbsolute_d,
    ← relativeEquiv_absolute_row]
  exact h

theorem relativeD_leading_zero (N : ℕ) (f : RelTotal x d n hn raw N)
    (b : actualDiagonal (N+1)) (hq : b.val.2=0)
    (hlow : ∀ q s, s.card<b.val.1+1 → f.val.val q s=0)
    (l : actualOrderedLabels (ι:=Labels) (b.val.1+1)) :
    (relativeD x d n hn raw N f).val.val b.val.2 (indexSet x d n hn raw l) = 0 := by
  let g := (P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫ relativeEquiv x d n hn raw N f
  have hh : ∀ a : actualDiagonal N, a.val.1<b.val.1 →
      totalRowCochainEquiv K U ℂ complexCoeff N g a=0 := by
    intro a ha
    funext m
    change totalRowCochainEquiv K U ℂ complexCoeff N
      ((P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫
        relativeEquiv x d n hn raw N f) a m=0
    rw [relativeEquiv_absolute_row,
      hlow a.val.2 (indexSet x d n hn raw m) (by rw [indexSet_card]; omega), map_zero]
  have h := native_leading_zero K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N g) b hq hh l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  apply relativeCellAsAbsolute_injective x d n hn raw l b.val.2
  rw [relativeD_absolute_row, map_zero]
  exact h

/-- The original DR02 signed vertical coefficient, expressed in the same
original cell cardinality convention. -/
def absoluteCellDifferential (s : Finset L) (q : ℕ) :
    AbsCells x d n hn raw q s →ₗ[ℂ] AbsCells x d n hn raw (q+1) s :=
  (-(-1 : ℂ)^s.card) • coefficientPrecompose ℂ complexCoeff
    (((P023OriginalLocalIntegration.species x d n hn (W x d n hn raw s)).chainComplex
      rationalCoeff).d (q+1) q)

def relativeCellDifferential (s : Finset L) (q : ℕ) :
    RelCells x d n hn raw q s →ₗ[ℂ] RelCells x d n hn raw (q+1) s :=
  (-(-1 : ℂ)^s.card) • coefficientPrecompose ℂ complexCoeff
    (((P023OriginalLocalIntegration.pair x d n hn (W x d n hn raw s)).chainComplex
      rationalCoeff).d (q+1) q)

theorem verticalSign_indexSet {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    -(-1 : ℂ)^(indexSet x d n hn raw l).card = ((-1 : ℤ)^p : ℂ) := by
  rw [indexSet_card, pow_succ]
  push_cast
  ring

/-- The full actual absolute target differential has the original literal
leading-column rule; all horizontal contributions and boundary degrees
have been verified on the fixed AD05 total. -/
theorem absoluteProductD_leading :
    P029Homogeneous.Leading L (AbsCells x d n hn raw)
      (absoluteCellDifferential x d n hn raw) (absoluteProductD x d n hn raw) := by
  apply leadingFromDiagonal x d n hn raw (AbsCells x d n hn raw)
    (absoluteCellDifferential x d n hn raw) (absoluteD x d n hn raw)
  · intro N f a hlow l
    rw [absoluteD_leading_vertical x d n hn raw N f a hlow l]
    dsimp only [absoluteCellDifferential]
    rw [LinearMap.smul_apply, verticalSign_indexSet, ← Int.cast_pow,
      Int.cast_smul_eq_zsmul ℂ]
    rfl
  · exact absoluteD_leading_zero x d n hn raw

/-- The same leading-column rule for the unchanged native relative
quotient, transported through the actual original local quotient maps. -/
theorem relativeProductD_leading :
    P029Homogeneous.Leading L (RelCells x d n hn raw)
      (relativeCellDifferential x d n hn raw) (relativeProductD x d n hn raw) := by
  apply leadingFromDiagonal x d n hn raw (RelCells x d n hn raw)
    (relativeCellDifferential x d n hn raw) (relativeD x d n hn raw)
  · intro N f a hlow l
    rw [relativeD_leading_vertical x d n hn raw N f a hlow l]
    dsimp only [relativeCellDifferential]
    rw [LinearMap.smul_apply, verticalSign_indexSet, ← Int.cast_pow,
      Int.cast_smul_eq_zsmul ℂ]
    rfl
  · exact relativeD_leading_zero x d n hn raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
