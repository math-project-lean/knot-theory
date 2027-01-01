import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalPositiveCutWord

/-! Exact source-only CP014: present an actual idempotent chain-map image
with its inherited differential, not a new arbitrary normal form. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev RationalChains := ChainComplex (ModuleCat.{0} ℚ) ℕ

def splitRange (C : RationalChains) (P : C ⟶ C) (n : ℕ) :
    Submodule ℚ (C.X n) :=
  LinearMap.range (P.f n).hom

private theorem splitRange_d (C : RationalChains) (P : C ⟶ C) (i j : ℕ)
    (z : splitRange C P i) : C.d i j z.val ∈ splitRange C P j := by
  rcases z.property with ⟨a, ha⟩
  refine ⟨C.d i j a, ?_⟩
  change P.f j (C.d i j a) = C.d i j z.val
  change P.f i a = z.val at ha
  rw [← ha]
  exact (congrArg (fun L : C.X i ⟶ C.X j => L a) (P.comm i j)).symm

/-- The actual degreewise image of the original chain map P. -/
def splitComplex (C : RationalChains) (P : C ⟶ C) : RationalChains where
  X n := ModuleCat.of ℚ (splitRange C P n)
  d i j := ModuleCat.ofHom (((C.d i j).hom.comp (splitRange C P i).subtype).codRestrict
    (splitRange C P j) (splitRange_d C P i j))
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change C.d i j z.val = 0
    rw [C.shape i j hij]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change C.d j k (C.d i j z.val) = 0
    exact congrArg (fun L : C.X i ⟶ C.X k => L z.val) (C.d_comp_d i j k)

def splitInclusion (C : RationalChains) (P : C ⟶ C) : splitComplex C P ⟶ C where
  f i := ModuleCat.ofHom (splitRange C P i).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl

def splitProjection (C : RationalChains) (P : C ⟶ C) : C ⟶ splitComplex C P where
  f i := ModuleCat.ofHom ((P.f i).hom.codRestrict _ (fun a => ⟨a, rfl⟩))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun L : C.X i ⟶ C.X j => L z) (P.comm i j)

theorem splitProjection_inclusion (C : RationalChains) (P : C ⟶ C) :
    splitProjection C P ≫ splitInclusion C P = P := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

theorem splitInclusion_projection (C : RationalChains) (P : C ⟶ C) (hP : P ≫ P = P) :
    splitInclusion C P ≫ splitProjection C P = 𝟙 (splitComplex C P) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change P.f i z.val = z.val
  rcases z.property with ⟨a, ha⟩
  change P.f i a = z.val at ha
  have h := congrArg (fun M : C ⟶ C => M.f i a) hP
  change P.f i (P.f i a) = P.f i a at h
  rw [← ha]
  exact h

abbrev originalAD07P (X : TopCat.{0}) : chainComplexQ X ⟶ chainComplexQ X :=
  AD07.actual.p (TopCat.toSSet.obj X)

/-- The same original AD07 image now has its unchanged explicit
normalizedPart description, not an arbitrary splitting. -/
theorem originalAD07_range_is_normalizedPart (X : TopCat.{0}) (i : ℕ) :
    splitRange (chainComplexQ X) (originalAD07P X) i =
      AD07.Normalization.normalizedPart (TopCat.toSSet.obj X) i := by
  apply le_antisymm
  · rintro z ⟨w, rfl⟩
    exact AD07.actual.p_normalized (TopCat.toSSet.obj X) i w
  · intro z hz
    exact ⟨z, AD07.actual.p_fixes_normalized (TopCat.toSSet.obj X) i z hz⟩

#print axioms splitProjection_inclusion
#print axioms splitInclusion_projection
#print axioms originalAD07_range_is_normalizedPart

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
