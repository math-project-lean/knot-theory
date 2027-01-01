import P029AD05BoundaryCells

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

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
local notation "B" => filledBoundary x d n hn
local notation "β" => subsetSingularInclusion B
local notation "Labels" => Fin (P022SelectedOrdered.count x d n hn raw)

abbrev OriginalRelativeCellCochains {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ) :=
  RelativeCochain (P023LocalIntegration.originalPair x d n hn
    (orderedOpen x d n hn raw l)) q

theorem originalCellCochainEquiv_boundary_vanish {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (f : (chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff)
    (hf : (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff).f q ≫ f = 0) :
    (SSet.chainComplexMap
      (P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).hom
      rationalCoeff).f q ≫ originalCellCochainEquiv x d n hn raw l q f = 0 := by
  have hs := congrArg (fun z => z.f q) (originalBoundaryCellChain_square x d n hn raw l)
  simp only [HomologicalComplex.comp_f] at hs
  change _ ≫ ((originalCellChainIso x d n hn raw l).hom.f q ≫ f) = 0
  rw [← Category.assoc, ← hs, Category.assoc, hf, comp_zero]

/-- The inverse cell coordinate map uses the original relative cokernel
universal property, with its boundary equation proved on the same simplex. -/
def relativeCellFromAbsolute {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (f : (chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff)
    (hf : (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff).f q ≫ f = 0) :
    OriginalRelativeCellCochains x d n hn raw l q :=
  SC22.relativeDesc _ q (originalCellCochainEquiv x d n hn raw l q f)
    (originalCellCochainEquiv_boundary_vanish x d n hn raw l q f hf)

theorem relativeCellFromAbsolute_readback {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (f : (chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff)
    (hf : (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff).f q ≫ f = 0) :
    ((P023LocalIntegration.originalPair x d n hn
      (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).f q ≫
        relativeCellFromAbsolute x d n hn raw l q f hf =
      originalCellCochainEquiv x d n hn raw l q f :=
  SC22.relativeDesc_forget _ q _ _

theorem relativeCellAsAbsolute_injective {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ) :
    Function.Injective (relativeCellAsAbsolute x d n hn raw l q) := by
  intro r s h
  apply (cancel_epi (((P023LocalIntegration.originalPair x d n hn
    (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).f q)).mp
  rw [← relativeCellAsAbsolute_readback x d n hn raw l q r,
    ← relativeCellAsAbsolute_readback x d n hn raw l q s, h]

theorem relativeCellAsAbsolute_fromAbsolute {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (f : (chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff)
    (hf : (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (intersectionLE U (boundaryLE β K) l)) rationalCoeff).f q ≫ f = 0) :
    relativeCellAsAbsolute x d n hn raw l q
      (relativeCellFromAbsolute x d n hn raw l q f hf) = f := by
  apply (originalCellCochainEquiv x d n hn raw l q).injective
  rw [relativeCellAsAbsolute_readback, relativeCellFromAbsolute_readback]

theorem relativeCellFromAbsolute_asAbsolute {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ)
    (r : OriginalRelativeCellCochains x d n hn raw l q) :
    relativeCellFromAbsolute x d n hn raw l q
      (relativeCellAsAbsolute x d n hn raw l q r)
      (relativeCellAsAbsolute_vanish x d n hn raw l q r) = r := by
  apply relativeCellAsAbsolute_injective x d n hn raw l q
  rw [relativeCellAsAbsolute_fromAbsolute]

/-- Vertical compatibility for the original relative local chain differential. -/
theorem relativeCellAsAbsolute_d {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q r : ℕ)
    (f : OriginalRelativeCellCochains x d n hn raw l r) :
    relativeCellAsAbsolute x d n hn raw l q
      (((P023LocalIntegration.originalPair x d n hn
        (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).d q r ≫ f) =
    (chains (actualIntersectionSpecies K U l)).d q r ≫
      relativeCellAsAbsolute x d n hn raw l r f := by
  apply (originalCellCochainEquiv x d n hn raw l q).injective
  rw [relativeCellAsAbsolute_readback, originalCellCochainEquiv_d,
    relativeCellAsAbsolute_readback, ← Category.assoc,
    ((P023LocalIntegration.originalPair x d n hn
      (orderedOpen x d n hn raw l)).chainComplexπ rationalCoeff).comm,
    Category.assoc]
  rfl

/-- Horizontal compatibility uses the original pair restriction induced by
deleting exactly one ordered label. -/
theorem relativeCellAsAbsolute_face {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+2)) (j : Fin (p+2)) (q : ℕ)
    (f : OriginalRelativeCellCochains x d n hn raw (actualDeleteLabel l j) q) :
    relativeCellAsAbsolute x d n hn raw l q
      ((SSetPair.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j))
          (orderedOpen x d n hn raw l)
          (P022SelectedOrdered.face_open_readback x d n hn raw l j)) rationalCoeff).f q ≫ f) =
    (SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q ≫
      relativeCellAsAbsolute x d n hn raw (actualDeleteLabel l j) q f := by
  apply (originalCellCochainEquiv x d n hn raw l q).injective
  rw [relativeCellAsAbsolute_readback, originalCellCochainEquiv_face,
    relativeCellAsAbsolute_readback]
  have hs := congrArg (fun z => z.f q)
    (P023LocalIntegration.originalRestriction_quotient x d n hn
      (orderedOpen x d n hn raw (actualDeleteLabel l j))
      (orderedOpen x d n hn raw l)
      (P022SelectedOrdered.face_open_readback x d n hn raw l j))
  simp only [HomologicalComplex.comp_f] at hs
  rw [← Category.assoc, ← hs, Category.assoc]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
