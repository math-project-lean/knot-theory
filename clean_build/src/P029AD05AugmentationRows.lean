import P029AD05Augmentation
import P029AD05RelativeRows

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
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual SC22 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological P022SelectedOrdered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local instance] Classical.propDecidable

section Native
variable {Y : Type} [TopologicalSpace Y]
  (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y)

/-- The literal chain inclusion of one AD05 intersection in its full species. -/
def intersectionFullChainInclusion {p : ℕ}
    (l : actualOrderedLabels (ι:=Fin m) p) :
    chains (actualIntersectionSpecies K U l) ⟶ chains K :=
  SSet.chainComplexMap (actualIntersectionToSmall K U l) rationalCoeff ≫
    smallChainForget K U

theorem singleton_total_augmentation (N : ℕ)
    (l : actualOrderedLabels (ι:=Fin m) 1) :
    Sigma.ι (fun e : actualOrderedLabels (ι:=Fin m) 1 =>
      (chains (actualIntersectionSpecies K U e)).X N) l ≫
        actualTotalAugmentation K U N =
    (SSet.chainComplexMap (actualIntersectionToSmall K U l) rationalCoeff).f N := by
  unfold actualTotalAugmentation actualHorizontalBoundary
  rw [← Category.assoc, Sigma.ι_comp_desc]
  erw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Category.assoc,
    actualRowAugmentationReadback, Sigma.ι_comp_desc]
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change (F.map _).f N ≫ (F.map _).f N = (F.map _).f N
  rw [← HomologicalComplex.comp_f, ← F.map_comp]
  rfl

theorem diagonal_augmentation_zero (N : ℕ) :
    diagonalι K U N (actualDiagonalZero N) ≫ (speciesFullAugmentation K U).f N =
    actualTotalAugmentation K U N ≫ (smallChainForget K U).f N := by
  apply ModuleCat.hom_ext
  ext c
  change ((smallChainForget K U).f N).hom
    ((actualTotalAugmentation K U N).hom
      ((Pi.single (actualDiagonalZero N) c : actualTotal K U N) (actualDiagonalZero N))) = _
  rw [Pi.single_eq_same]
  rfl

theorem diagonal_augmentation_positive (N : ℕ) (a : actualDiagonal N)
    (hp : a.val.1 ≠ 0) :
    diagonalι K U N a ≫ (speciesFullAugmentation K U).f N = 0 := by
  have he : actualDiagonalZero N ≠ a := by
    intro h
    apply hp
    exact (congrArg (fun b : actualDiagonal N => b.val.1) h).symm
  apply ModuleCat.hom_ext
  ext c
  change ((smallChainForget K U).f N).hom
    ((actualTotalAugmentation K U N).hom
      ((Pi.single a c : actualTotal K U N) (actualDiagonalZero N))) = 0
  rw [Pi.single_eq_of_ne he, map_zero, map_zero]

theorem native_augmentation_row_zero (N : ℕ)
    (g : (chains K).X N ⟶ complexCoeff)
    (l : actualOrderedLabels (ι:=Fin m) 1) :
    totalRowCochainEquiv K U ℂ complexCoeff N
      ((speciesFullAugmentation K U).f N ≫ g) (actualDiagonalZero N) l =
    (intersectionFullChainInclusion K U l).f N ≫ g := by
  rw [totalRowCochainEquiv_apply]
  rw [← Category.assoc (diagonalι K U N (actualDiagonalZero N))
    ((speciesFullAugmentation K U).f N) g]
  rw [diagonal_augmentation_zero]
  rw [← Category.assoc, ← Category.assoc]
  erw [singleton_total_augmentation]
  rfl

theorem native_augmentation_row_positive (N : ℕ)
    (g : (chains K).X N ⟶ complexCoeff) (a : actualDiagonal N)
    (hp : a.val.1 ≠ 0)
    (l : actualOrderedLabels (ι:=Fin m) (a.val.1+1)) :
    totalRowCochainEquiv K U ℂ complexCoeff N
      ((speciesFullAugmentation K U).f N ≫ g) a l = 0 := by
  rw [totalRowCochainEquiv_apply]
  rw [← Category.assoc (diagonalι K U N a) ((speciesFullAugmentation K U).f N) g]
  rw [diagonal_augmentation_positive K U N a hp, zero_comp, comp_zero]
end Native

attribute [local irreducible] rawSelected
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "Labels" => Fin (count x d n hn raw)

/-- The original cell-to-cap map is the exact same supported-simplex
inclusion consumed by the AD05 augmentation. -/
theorem originalCellChainIso_intoCap {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    (originalCellChainIso x d n hn raw l).hom ≫ intersectionFullChainInclusion K U l =
    SSet.chainComplexMap
      (P023OriginalLocalIntegration.intoCapPair x d n hn (orderedOpen x d n hn raw l)).right
      rationalCoeff := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map _ ≫ (F.map _ ≫ F.map _) = F.map _
  rw [← F.map_comp, ← F.map_comp]
  congr 1

theorem absoluteAugmentation_original_row_zero (N : ℕ)
    (g : (absoluteGlobal x d n hn).X N ⟶ complexCoeff)
    (l : actualOrderedLabels (ι:=Labels) 1) :
    originalCellCochainEquiv x d n hn raw l N
      (totalRowCochainEquiv K U ℂ complexCoeff N
        ((absoluteAugmentation x d n hn raw).f N ≫ g) (actualDiagonalZero N) l) =
    (SSet.chainComplexMap
      (P023OriginalLocalIntegration.intoCapPair x d n hn (orderedOpen x d n hn raw l)).right
      rationalCoeff).f N ≫ g := by
  erw [native_augmentation_row_zero]
  have h := congrArg (fun f => f.f N) (originalCellChainIso_intoCap x d n hn raw l)
  simp only [HomologicalComplex.comp_f] at h
  change (originalCellChainIso x d n hn raw l).hom.f N ≫
    ((intersectionFullChainInclusion K U l).f N ≫ g) = _
  rw [← Category.assoc, h]

theorem absoluteAugmentation_original_row_positive (N : ℕ)
    (g : (absoluteGlobal x d n hn).X N ⟶ complexCoeff)
    (a : actualDiagonal N) (hp : a.val.1 ≠ 0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    originalCellCochainEquiv x d n hn raw l a.val.2
      (totalRowCochainEquiv K U ℂ complexCoeff N
        ((absoluteAugmentation x d n hn raw).f N ≫ g) a l) = 0 := by
  erw [native_augmentation_row_positive K U N g a hp l, LinearEquiv.map_zero]

theorem relativeAugmentation_original_row_zero (N : ℕ)
    (g : (relativeGlobal x d n hn).X N ⟶ complexCoeff)
    (l : actualOrderedLabels (ι:=Labels) 1) :
    relativeTotalRowCochainEquiv x d n hn raw N
      ((relativeAugmentation x d n hn raw).f N ≫ g) (actualDiagonalZero N) l =
    (SSetPair.chainComplexMap
      (P023OriginalLocalIntegration.intoCapPair x d n hn (orderedOpen x d n hn raw l))
      rationalCoeff).f N ≫ g := by
  have h := congrFun (congrFun (relativeTotalRowCochainEquiv_readback x d n hn raw N
    ((relativeAugmentation x d n hn raw).f N ≫ g)) (actualDiagonalZero N)) l
  change relativeCellAsAbsolute x d n hn raw l N
    (relativeTotalRowCochainEquiv x d n hn raw N
      ((relativeAugmentation x d n hn raw).f N ≫ g) (actualDiagonalZero N) l) = _ at h
  have h' := congrArg (originalCellCochainEquiv x d n hn raw l N) h
  rw [relativeCellAsAbsolute_readback, augmentation_quotient_precompose,
    absoluteAugmentation_original_row_zero] at h'
  apply (cancel_epi (((P023LocalIntegration.originalPair x d n hn
    (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).f N)).mp
  have hπ := congrArg (fun f => f.f N)
    (P023OriginalLocalIntegration.intoCap_quotient x d n hn (orderedOpen x d n hn raw l))
  simp only [HomologicalComplex.comp_f] at hπ
  rw [← Category.assoc, ← hπ, Category.assoc]
  exact h'

theorem relativeAugmentation_original_row_positive (N : ℕ)
    (g : (relativeGlobal x d n hn).X N ⟶ complexCoeff)
    (a : actualDiagonal N) (hp : a.val.1 ≠ 0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    relativeTotalRowCochainEquiv x d n hn raw N
      ((relativeAugmentation x d n hn raw).f N ≫ g) a l = 0 := by
  apply relativeCellAsAbsolute_injective x d n hn raw l a.val.2
  rw [LinearMap.map_zero]
  have h := congrFun (congrFun (relativeTotalRowCochainEquiv_readback x d n hn raw N
    ((relativeAugmentation x d n hn raw).f N ≫ g)) a) l
  change relativeCellAsAbsolute x d n hn raw l a.val.2
    (relativeTotalRowCochainEquiv x d n hn raw N
      ((relativeAugmentation x d n hn raw).f N ≫ g) a l) = _ at h
  rw [augmentation_quotient_precompose] at h
  erw [native_augmentation_row_positive K U N _ a hp l] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
