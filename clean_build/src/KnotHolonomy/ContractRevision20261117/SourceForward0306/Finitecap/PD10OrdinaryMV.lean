import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10FiveTerm
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Additive

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open PD08Reentry1057 DG01 DG01.RationalCap

theorem exactAt_of_moduleCat_exact (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : S.Exact) : ExactAt S.f.hom S.g.hom := by
  intro y
  constructor
  · exact (ShortComplex.moduleCat_exact_iff S).mp hS y
  · rintro ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom S.zero x

theorem ordinary_raw_exact_left (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    ExactAt ((actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom :=
  exactAt_of_moduleCat_exact _
    ((actual_ordinary_small_exact Y U V).homology_exact₁ (q+1) q (by simp))

theorem ordinary_raw_exact_middle (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    ExactAt (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q).hom :=
  exactAt_of_moduleCat_exact _
    ((actual_ordinary_small_exact Y U V).homology_exact₂ q)

theorem ordinary_raw_exact_right (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    ExactAt (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g (q+1)).hom
      ((actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom :=
  exactAt_of_moduleCat_exact _
    ((actual_ordinary_small_exact Y U V).homology_exact₃ (q+1) q (by simp))

abbrev ordinaryOpenH (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :=
  (awQChains (PD03Reentry1024.subsetPair Y U).left).homology q

/-- Homology of the literal middle chain biproduct, on the actual two open
subspaces. -/
def ordinaryMiddleIso (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    (actualOrdinarySmallRow Y U V).X₂.homology q ≅
      ModuleCat.of ℚ (ordinaryOpenH Y U q × ordinaryOpenH Y V q) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q
  letI : PreservesBinaryBiproduct
      (awQChains (PD03Reentry1024.subsetPair Y U).left)
      (awQChains (PD03Reentry1024.subsetPair Y V).left) F :=
    preservesBinaryBiproduct_of_preservesBinaryProduct F
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).mapBiprod
      (awQChains (PD03Reentry1024.subsetPair Y U).left)
      (awQChains (PD03Reentry1024.subsetPair Y V).left) ≪≫
    ModuleCat.biprodIsoProd _ _

def negateSecond (A B : ModuleCat.{0} ℚ) : (A × B) ≃ₗ[ℚ] (A × B) where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_comm]
  map_smul' c z := by simp

/-- Product coordinates with the original signed middle convention
`inl u - inr v`. -/
def ordinarySignedMiddleEquiv (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    (actualOrdinarySmallRow Y U V).X₂.homology q ≃ₗ[ℚ]
      (ordinaryOpenH Y U q × ordinaryOpenH Y V q) :=
  (ordinaryMiddleIso Y U V q).toLinearEquiv.trans
    (negateSecond (ordinaryOpenH Y U q) (ordinaryOpenH Y V q))

def ordinaryMiddleEquiv (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  (ordinaryMiddleIso Y U V q).toLinearEquiv

def ordinaryIntersectionMap (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    ordinaryOpenH Y (U ∩ V) q →ₗ[ℚ]
      (ordinaryOpenH Y U q × ordinaryOpenH Y V q) :=
  (ordinaryMiddleEquiv Y U V q).toLinearMap.comp
    (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom

def ordinaryUnionMap (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    (ordinaryOpenH Y U q × ordinaryOpenH Y V q) →ₗ[ℚ]
      ordinaryOpenH Y (U ∪ V) q :=
  (actualAmbientSmallUnionHomologyIso Y U V hU hV q).hom.hom.comp
    ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q).hom.comp
      (ordinaryMiddleEquiv Y U V q).symm.toLinearMap)

theorem ordinaryBoundary_transport (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    (actualOpenOrdinaryBoundary Y U V hU hV q).hom =
      ((actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom.comp
        (actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).inv.hom := by
  change _ = ((actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).inv ≫
    (actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom
  congr 1
  rw [← actual_ordinary_union_alignment Y U V hU hV q]
  simp

section Transport
variable {A B C A' B' C' : Type}
variable [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup A'] [Module ℚ A']
  [AddCommGroup B'] [Module ℚ B'] [AddCommGroup C'] [Module ℚ C']

theorem exactAt_transport (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (eA : A ≃ₗ[ℚ] A') (eB : B ≃ₗ[ℚ] B') (eC : C ≃ₗ[ℚ] C')
    (h : ExactAt f g) :
    ExactAt (eB.toLinearMap.comp (f.comp eA.symm.toLinearMap))
      (eC.toLinearMap.comp (g.comp eB.symm.toLinearMap)) := by
  intro y
  change eC (g (eB.symm y)) = 0 ↔ ∃ x, eB (f (eA.symm x)) = y
  constructor
  · intro hz
    have hz' : g (eB.symm y) = 0 := eC.injective (hz.trans eC.map_zero.symm)
    obtain ⟨x,hx⟩ := (h (eB.symm y)).mp hz'
    exact ⟨eA x, by simp only [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨x,hx⟩
    have hx' : f (eA.symm x) = eB.symm y := by
      have t := congrArg eB.symm hx
      simpa only [LinearEquiv.symm_apply_apply] using t
    rw [(h (eB.symm y)).mpr ⟨_,hx'⟩,map_zero]
end Transport

theorem ordinary_open_exact_intersection (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    ExactAt (actualOpenOrdinaryBoundary Y U V hU hV q).hom
      (ordinaryIntersectionMap Y U V q) := by
  rw [ordinaryBoundary_transport]
  simpa only [ordinaryIntersectionMap, LinearEquiv.refl_toLinearMap,
    LinearEquiv.refl_symm, LinearMap.id_comp, LinearMap.comp_id,
    Iso.toLinearEquiv_symm, Iso.toLinearMap_toLinearEquiv, Iso.symm_hom] using
    exactAt_transport
      ((actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom
      (actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).toLinearEquiv
      (LinearEquiv.refl ℚ _) (ordinaryMiddleEquiv Y U V q)
      (ordinary_raw_exact_left Y U V q)

theorem ordinary_open_exact_middle (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    ExactAt (ordinaryIntersectionMap Y U V q) (ordinaryUnionMap Y U V hU hV q) := by
  simpa only [ordinaryIntersectionMap, ordinaryUnionMap, LinearEquiv.refl_toLinearMap,
    LinearEquiv.refl_symm, LinearMap.id_comp, LinearMap.comp_id,
    Iso.toLinearEquiv_symm, Iso.toLinearMap_toLinearEquiv, Iso.symm_hom] using
    exactAt_transport
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q).hom
      (LinearEquiv.refl ℚ _) (ordinaryMiddleEquiv Y U V q)
      (actualAmbientSmallUnionHomologyIso Y U V hU hV q).toLinearEquiv
      (ordinary_raw_exact_middle Y U V q)

theorem ordinary_open_exact_union (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    ExactAt (ordinaryUnionMap Y U V hU hV (q+1))
      (actualOpenOrdinaryBoundary Y U V hU hV q).hom := by
  rw [ordinaryBoundary_transport]
  simpa only [ordinaryUnionMap, LinearEquiv.refl_toLinearMap,
    LinearEquiv.refl_symm, LinearMap.id_comp, LinearMap.comp_id,
    Iso.toLinearEquiv_symm, Iso.toLinearMap_toLinearEquiv, Iso.symm_hom] using
    exactAt_transport
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g (q+1)).hom
      ((actual_ordinary_small_exact Y U V).δ (q+1) q (by simp)).hom
      (ordinaryMiddleEquiv Y U V (q+1))
      (actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).toLinearEquiv
      (LinearEquiv.refl ℚ _) (ordinary_raw_exact_right Y U V q)


/-- The original open-union map onto degree-zero ordinary homology is
surjective; this is the terminal map of the actual nonnegative chain LES. -/
theorem ordinary_open_H0_surjective (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) :
    Function.Surjective (ordinaryUnionMap Y U V hU hV 0) := by
  haveI := (actual_ordinary_small_exact Y U V).epi_g
  haveI := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    (actualOrdinarySmallRow Y U V).g 0 (by intro j; simp)
  have hraw : Function.Surjective
      (HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact (actualAmbientSmallUnionHomologyIso Y U V hU hV 0).toLinearEquiv.surjective.comp
    (hraw.comp (ordinaryMiddleEquiv Y U V 0).symm.surjective)

#print axioms ordinary_open_H0_surjective
#print axioms ordinary_open_exact_intersection
#print axioms ordinary_open_exact_middle
#print axioms ordinary_open_exact_union

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
