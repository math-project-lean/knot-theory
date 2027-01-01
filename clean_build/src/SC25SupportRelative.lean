import SC25SupportEvaluation

/-! The quotient kills the sum of the original boundary-chain image and
the original off-support chain image.  The physical union is not used as a
replacement for this chain denominator. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC20Actual SC22 SC22R1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def supportRelativeSpecies (O : Set (SC01.Filled x d n)) :
    (filledSmoothBoundaryPair x d n hn).right.Subcomplex :=
  SSet.Subcomplex.range (filledSmoothBoundaryPair x d n hn).hom ⊔
    SSet.Subcomplex.range (supportInclusion x d n hn O)

abbrev supportRelativePair (O : Set (SC01.Filled x d n)) : SSetPair.{0} :=
  SSetPair.of (supportRelativeSpecies x d n hn O).ι

def supportRelativePairMap (O : Set (SC01.Filled x d n)) :
    filledSmoothBoundaryPair x d n hn ⟶ supportRelativePair x d n hn O :=
  SSetPair.homMk
    (SSet.Subcomplex.lift (filledSmoothBoundaryPair x d n hn).hom
      (show SSet.Subcomplex.range (filledSmoothBoundaryPair x d n hn).hom ≤
        supportRelativeSpecies x d n hn O from le_sup_left))
    (𝟙 _) (by exact (SSet.Subcomplex.lift_ι _ _).trans (Category.comp_id _).symm)

theorem absoluteIntegration_relativeSupport_zero (O : Set (SC01.Filled x d n))
    (k : ℕ) (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    (SSet.chainComplexMap (supportRelativePair x d n hn O).hom rationalCoeff).f k ≫
      absoluteIntegration x d n hn k a.val = 0 := by
  apply cochainOfValues_boundary_zero (supportRelativePair x d n hn O)
  rintro ⟨s,hmem⟩
  change s ∈ (SSet.Subcomplex.range (filledSmoothBoundaryPair x d n hn).hom).obj _ ∨
    s ∈ (SSet.Subcomplex.range (supportInclusion x d n hn O)).obj _ at hmem
  rcases hmem with ⟨t,ht⟩ | ⟨t,ht⟩
  · change simplexIntegral x d n hn k s.val s.property a.val = 0
    subst s
    exact SC22Deck.relative_simplexIntegral_zero x d n hn k _ _ a
      (boundary_generator_mem x d n hn k t)
  · change simplexIntegral x d n hn k s.val s.property a.val = 0
    subst s
    apply simplexIntegral_zero_on_image x d n hn k
    intro w
    exact hzero _ (t.property.2 w)

def supportRelativeIntegral (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    RelativeCochain (supportRelativePair x d n hn O) k :=
  relativeDesc (supportRelativePair x d n hn O) k (absoluteIntegration x d n hn k a.val)
    (absoluteIntegration_relativeSupport_zero x d n hn O k a hzero)

theorem supportRelativeIntegral_forget (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    relativeForget (supportRelativePair x d n hn O) k
      (supportRelativeIntegral x d n hn O k a hzero) =
        absoluteIntegration x d n hn k a.val :=
  relativeDesc_forget _ _ _ _

theorem supportRelativePairMap_quotient (O : Set (SC01.Filled x d n)) (k : ℕ) :
    ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k ≫
      (SSetPair.chainComplexMap (supportRelativePairMap x d n hn O) rationalCoeff).f k =
        ((supportRelativePair x d n hn O).chainComplexπ rationalCoeff).f k := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff
    (supportRelativePairMap x d n hn O)
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _) ≫ _ = _ at h
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact congrArg (fun f => f.f k) h.symm

theorem supportRelativeIntegral_from_relative (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : Erel x d n hn k) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    (SSetPair.chainComplexMap (supportRelativePairMap x d n hn O) rationalCoeff).f k ≫
      supportRelativeIntegral x d n hn O k a hzero = relativeIntegration x d n hn k a := by
  apply (cancel_epi (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f k)).mp
  rw [← Category.assoc, supportRelativePairMap_quotient]
  exact (supportRelativeIntegral_forget x d n hn O k a hzero).trans
    (relativeIntegration_forget x d n hn k a).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
