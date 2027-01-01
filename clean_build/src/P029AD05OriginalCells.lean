import P029AD05DualRows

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
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension

def precomposeIso {X Y E : ModuleCat ℚ} (A : Type) [CommRing A]
    [Module A E] [SMulCommClass ℚ A E] (e : X ≅ Y) : (Y ⟶ E) ≃ₗ[A] (X ⟶ E) where
  toFun f := e.hom ≫ f
  invFun f := e.inv ≫ f
  left_inv f := by
    change e.inv ≫ (e.hom ≫ f) = f
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  right_inv f := by
    change e.hom ≫ (e.inv ≫ f) = f
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  map_add' f g := by
    apply ModuleCat.hom_ext
    ext z
    rfl
  map_smul' r f := by
    apply ModuleCat.hom_ext
    ext z
    rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "Labels" => Fin (P022SelectedOrdered.count x d n hn raw)

/-- The actual open and original admissible species for one ordered row. -/
abbrev orderedOpen {p : ℕ} (l : actualOrderedLabels (ι:=Labels) p) :=
  W x d n hn raw (P022SelectedOrdered.indexSet x d n hn raw l)

/-- The original P023 simplex of W is sent to the same ambient supported
simplex used by AD05. No new cover or local chain complex is introduced. -/
def originalCellIso {p : ℕ} (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    P023LocalIntegration.originalSpecies x d n hn (orderedOpen x d n hn raw l) ≅
      (actualIntersectionSpecies K U l).toSSet :=
  P022SelectedSupport.supportIso K (orderedOpen x d n hn raw l) ≪≫
    SSet.Subcomplex.eqToIso (by
      rw [actual_intersection_positive, P022SelectedOrdered.intersection_readback])

def originalCellChainIso {p : ℕ} (l : actualOrderedLabels (ι:=Labels) (p+1)) :
    (P023LocalIntegration.originalSpecies x d n hn (orderedOpen x d n hn raw l)).chainComplex rationalCoeff ≅
      chains (actualIntersectionSpecies K U l) :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    (originalCellIso x d n hn raw l)

def originalCellCochainEquiv {p : ℕ} (l : actualOrderedLabels (ι:=Labels) (p+1)) (q : ℕ) :
    ((chains (actualIntersectionSpecies K U l)).X q ⟶ complexCoeff) ≃ₗ[ℂ]
      ((P023LocalIntegration.originalSpecies x d n hn
        (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).X q ⟶ complexCoeff :=
  precomposeIso ℂ (HomologicalComplex.Hom.isoApp (originalCellChainIso x d n hn raw l) q)

/-- The cell coordinate change commutes with the original vertical differential. -/
theorem originalCellCochainEquiv_d {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+1)) (q r : ℕ)
    (f : (chains (actualIntersectionSpecies K U l)).X r ⟶ complexCoeff) :
    originalCellCochainEquiv x d n hn raw l q
      ((chains (actualIntersectionSpecies K U l)).d q r ≫ f) =
    ((P023LocalIntegration.originalSpecies x d n hn
      (orderedOpen x d n hn raw l)).chainComplex rationalCoeff).d q r ≫
      originalCellCochainEquiv x d n hn raw l r f := by
  change (originalCellChainIso x d n hn raw l).hom.f q ≫
    ((chains (actualIntersectionSpecies K U l)).d q r ≫ f) = _
  rw [← Category.assoc, (originalCellChainIso x d n hn raw l).hom.comm q r,
    Category.assoc]
  rfl

/-- Deleting an ordered label gives the original P023 open restriction on
the exact same W(indexSet); the square is at the level of simplicial maps. -/
theorem originalCellIso_face {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+2)) (j : Fin (p+2)) :
    (originalCellIso x d n hn raw l).hom ≫ actualFaceInclusion K U l j =
      (P023LocalIntegration.originalRestriction x d n hn
        (orderedOpen x d n hn raw (actualDeleteLabel l j))
        (orderedOpen x d n hn raw l)
        (P022SelectedOrdered.face_open_readback x d n hn raw l j)).right ≫
      (originalCellIso x d n hn raw (actualDeleteLabel l j)).hom := by
  ext k s
  rfl

theorem originalCellChainIso_face {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+2)) (j : Fin (p+2)) :
    (originalCellChainIso x d n hn raw l).hom ≫
      SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff =
      SSet.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j))
          (orderedOpen x d n hn raw l)
          (P022SelectedOrdered.face_open_readback x d n hn raw l j)).right rationalCoeff ≫
      (originalCellChainIso x d n hn raw (actualDeleteLabel l j)).hom := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, originalCellIso_face]

theorem originalCellCochainEquiv_face {p : ℕ}
    (l : actualOrderedLabels (ι:=Labels) (p+2)) (j : Fin (p+2)) (q : ℕ)
    (f : (chains (actualIntersectionSpecies K U (actualDeleteLabel l j))).X q ⟶ complexCoeff) :
    originalCellCochainEquiv x d n hn raw l q
      ((SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q ≫ f) =
      (SSet.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j))
          (orderedOpen x d n hn raw l)
          (P022SelectedOrdered.face_open_readback x d n hn raw l j)).right rationalCoeff).f q ≫
        originalCellCochainEquiv x d n hn raw (actualDeleteLabel l j) q f := by
  have h := congrArg (fun z => z.f q) (originalCellChainIso_face x d n hn raw l j)
  simp only [HomologicalComplex.comp_f] at h
  change (originalCellChainIso x d n hn raw l).hom.f q ≫ (_ ≫ f) =
    _ ≫ ((originalCellChainIso x d n hn raw (actualDeleteLabel l j)).hom.f q ≫ f)
  rw [← Category.assoc, h, Category.assoc]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
