import P022GlobalFromCech

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022RelativeCech
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Relative P009Applications

variable {Y : Type} [TopologicalSpace Y] {A : SSet}
variable (f : A ⟶ Singular (Y:=Y)) [Mono f]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {m : ℕ} (U : Fin m → Set Y)

def boundaryMono (h : K ≤ L) : boundarySpecies f K ≤ boundarySpecies f L := by
  intro q s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨t, h q ht, rfl⟩

theorem totalInclusion_comp {M : (Singular (Y:=Y)).Subcomplex}
    (h : K ≤ L) (h' : L ≤ M) :
    totalInclusion U h ≫ totalInclusion U h' = totalInclusion U (h.trans h') := by
  ext q c
  exact totalInclusionLinear_comp U h h' q c

theorem boundary_total_square (h : K ≤ L) :
    totalInclusion U (boundaryLE f K) ≫ totalInclusion U h =
      totalInclusion U (boundaryMono f h) ≫ totalInclusion U (boundaryLE f L) := by
  rw [totalInclusion_comp, totalInclusion_comp]

/-- The map of the original two cokernels, induced by the same species maps. -/
def relativeTotalInclusion (h : K ≤ L) :
    nativeRelativeTotal f K U ⟶ nativeRelativeTotal f L U :=
  cokernel.map (totalInclusion U (boundaryLE f K)) (totalInclusion U (boundaryLE f L))
    (totalInclusion U (boundaryMono f h)) (totalInclusion U h) (boundary_total_square f U h)

theorem relativeTotalInclusion_π (h : K ≤ L) :
    relativeTotalπ U (boundaryLE f K) ≫ relativeTotalInclusion f U h =
      totalInclusion U h ≫ relativeTotalπ U (boundaryLE f L) :=
  cokernel.π_desc _ _ _

def totalShortComplexMap (h : K ≤ L) :
    totalShortComplex U (boundaryLE f K) ⟶ totalShortComplex U (boundaryLE f L) where
  τ₁ := totalInclusion U (boundaryMono f h)
  τ₂ := totalInclusion U h
  τ₃ := relativeTotalInclusion f U h
  comm₁₂ := (boundary_total_square f U h).symm
  comm₂₃ := (relativeTotalInclusion_π f U h).symm

theorem relativeTotalInclusion_quasiIso (h : K ≤ L)
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U h l))
    (boundaryCells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U (boundaryMono f h) l)) :
    QuasiIso (relativeTotalInclusion f U h) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (totalShortComplexMap f U h) (totalShortExact U (boundaryLE f K))
    (totalShortExact U (boundaryLE f L))
    (P022Rows.totalInclusion_quasiIso_of_cells U (boundaryMono f h) boundaryCells)
    (P022Rows.totalInclusion_quasiIso_of_cells U h cells)

def relativePairInclusion (h : K ≤ L) :
    (SSetPair.of f).restrict K ⟶ (SSetPair.of f).restrict L :=
  SSetPair.restrictMap (𝟙 (SSetPair.of f)) h

theorem relative_augmentation_natural (h : K ≤ L) :
    relativeTotalInclusion f U h ≫ nativeRelativeAugmentation f L U =
      nativeRelativeAugmentation f K U ≫
        SSetPair.chainComplexMap (relativePairInclusion f h) rationalCoeff := by
  letI : Epi (relativeTotalπ U (boundaryLE f K)) :=
    (totalShortExact U (boundaryLE f K)).epi_g
  apply (cancel_epi (relativeTotalπ U (boundaryLE f K))).mp
  calc
    _ = totalInclusion U h ≫ speciesFullAugmentation L U ≫
        ((SSetPair.of f).restrict L).chainComplexπ rationalCoeff := by
      rw [← Category.assoc, relativeTotalInclusion_π, Category.assoc,
        nativeRelativeAugmentation_π]
    _ = speciesFullAugmentation K U ≫ fullInclusion h ≫
        ((SSetPair.of f).restrict L).chainComplexπ rationalCoeff := by
      rw [← Category.assoc, full_augmentation_natural, Category.assoc]
    _ = speciesFullAugmentation K U ≫
        ((SSetPair.of f).restrict K).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (relativePairInclusion f h) rationalCoeff :=
      congrArg (fun g => speciesFullAugmentation K U ≫ g)
        (SSetPair.chainComplexπ_naturality rationalCoeff (relativePairInclusion f h))
    _ = _ := by
      rw [← Category.assoc, ← nativeRelativeAugmentation_π, Category.assoc]

/-- This is the relative finite Čech argument using the same two native
relative augmentations supplied by AD05. -/
theorem relativeComparison_of_cells (h : K ≤ L)
    (cells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U h l))
    (boundaryCells : ∀ (p : ℕ) (l : actualOrderedLabels (ι:=Fin m) (p+1)),
      QuasiIso (P022Rows.cellInclusion U (boundaryMono f h) l))
    [QuasiIso (nativeRelativeAugmentation f K U)]
    [QuasiIso (nativeRelativeAugmentation f L U)] :
    QuasiIso (SSetPair.chainComplexMap (relativePairInclusion f h) rationalCoeff) := by
  letI := relativeTotalInclusion_quasiIso f U h cells boundaryCells
  apply (quasiIso_iff_comp_left (nativeRelativeAugmentation f K U)
    (SSetPair.chainComplexMap (relativePairInclusion f h) rationalCoeff)).mp
  rw [←relative_augmentation_natural f U h]
  infer_instance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022RelativeCech
