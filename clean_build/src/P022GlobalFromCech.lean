import P022RowsComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD05

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Global
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Relative P009Applications

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {m : ℕ} (U : Fin m → Set Y)

/-- Descend the same cell comparison along the two actual full augmentations. -/
theorem fullComparison_of_cells (h : K ≤ L)
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U h l))
    [QuasiIso (speciesFullAugmentation K U)]
    [QuasiIso (speciesFullAugmentation L U)] : QuasiIso (fullInclusion h) := by
  letI := P022Rows.totalInclusion_quasiIso_of_cells U h cells
  apply (quasiIso_iff_comp_left (speciesFullAugmentation K U) (fullInclusion h)).mp
  rw [← full_augmentation_natural U h]
  infer_instance

/-- The map of the original short exact chain sequences induced by a literal
map of simplicial pairs. No quotient or comparison is redefined. -/
def pairShortComplexMap {P Q : SSetPair} (f : P ⟶ Q) :
    P.chainComplexShortComplex rationalCoeff ⟶ Q.chainComplexShortComplex rationalCoeff where
  τ₁ := SSet.chainComplexMap f.left rationalCoeff
  τ₂ := SSet.chainComplexMap f.right rationalCoeff
  τ₃ := SSetPair.chainComplexMap f rationalCoeff
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun g => F.map g) f.w
  comm₂₃ := SSetPair.chainComplexπ_naturality rationalCoeff f

theorem relativeComparison_of_absolute_boundary {P Q : SSetPair} (f : P ⟶ Q)
    (hboundary : QuasiIso (SSet.chainComplexMap f.left rationalCoeff))
    (habsolute : QuasiIso (SSet.chainComplexMap f.right rationalCoeff)) :
    QuasiIso (SSetPair.chainComplexMap f rationalCoeff) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (pairShortComplexMap f) (P.shortExact_chainComplexShortComplex rationalCoeff)
    (Q.shortExact_chainComplexShortComplex rationalCoeff) hboundary habsolute

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Global
