import P029GlobalMaps
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Categorical
open SC01 P022Homological
variable (K : CochainComplex (ModuleCat ℂ) ℕ)

def differential (q : ℕ) : K.X q →ₗ[ℂ] K.X (q+1) := (K.d q (q+1)).hom

theorem differential_sq (q : ℕ) :
    (differential K (q+1)).comp (differential K q) = 0 :=
  ModuleCat.hom_ext_iff.mp (K.d_comp_d q (q+1) (q+2))

/-- The original SC01 kernel/range quotient is identified with the exact
categorical homology object used by AD06, without changing representatives. -/
def cohomologyEquiv (q : ℕ) :
    Cohomology (differential K) (differential_sq K) q ≃ₗ[ℂ] K.homology q := by
  cases q with
  | zero =>
    have hz : (K.sc' 0 0 1).moduleCatToCycles = 0 := by
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      change (K.d 0 0).hom a = 0
      rw [K.shape 0 0 (by simp)]
      rfl
    have he : (Boundaries (differential K) (differential_sq K) 0) =
        (K.sc' 0 0 1).moduleCatToCycles.range := by
      change ⊥ = _
      rw [hz, LinearMap.range_zero]
    exact (Submodule.quotEquivOfEq _ _ he).trans
      ((K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv.symm.trans
        (K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)).toLinearEquiv.symm)
  | succ q =>
    exact ((K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv.symm.trans
      (K.homologyIsoSc' q (q+1) ((q+1)+1) (CochainComplex.prev_nat_succ q)
        (CochainComplex.next ℕ (q+1))).toLinearEquiv.symm)


/-- The coordinate bridge preserves the actual representative, including the
native categorical class used by the AD06 inverse. -/
theorem class_short_iso (i q : ℕ) (hi : (ComplexShape.up ℕ).prev q = i)
    (a : K.X q) (ha : (K.d q (q+1)).hom a = 0) :
    ((K.sc' i q (q+1)).moduleCatHomologyIso.hom).hom
      (((K.homologyIsoSc' i q (q+1) hi (CochainComplex.next ℕ q)).hom).hom
        (cochainClass K q a ha)) =
      Submodule.Quotient.mk (⟨a,ha⟩ : LinearMap.ker (K.d q (q+1)).hom) := by
  let S := K.sc' i q (q+1)
  have hc : cochainCyclesToCategorical K q ≫
      (K.cyclesIsoSc' i q (q+1) hi (CochainComplex.next ℕ q)).hom ≫
      S.moduleCatCyclesIso.hom = 𝟙 _ := by
    rw [← cancel_mono S.moduleCatLeftHomologyData.i]
    rw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
      HomologicalComplex.cyclesIsoSc'_hom_iCycles,
      cochainCyclesToCategorical_i, Category.id_comp]
    rfl
  have he : (cochainCyclesToCategorical K q ≫ K.homologyπ q) ≫
      (K.homologyIsoSc' i q (q+1) hi (CochainComplex.next ℕ q)).hom ≫
      S.moduleCatHomologyIso.hom = S.moduleCatLeftHomologyData.π := by
    simp only [Category.assoc]
    rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc]
    change cochainCyclesToCategorical K q ≫
      (K.cyclesIsoSc' i q (q+1) hi (CochainComplex.next ℕ q)).hom ≫
      S.homologyπ ≫ S.moduleCatHomologyIso.hom = _
    rw [ShortComplex.π_moduleCatCyclesIso_hom]
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (fun z => z ≫ S.moduleCatLeftHomologyData.π) hc
  exact ConcreteCategory.congr_hom he ⟨a,ha⟩

theorem cohomologyEquiv_mk (q : ℕ) (a : K.X q)
    (ha : (K.d q (q+1)).hom a = 0) :
    cohomologyEquiv K q (Submodule.Quotient.mk
      (⟨a,ha⟩ : Cycles (differential K) q)) = cochainClass K q a ha := by
  cases q with
  | zero =>
    apply ((K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0)).toLinearEquiv.trans
      (K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv).injective
    simp only [LinearEquiv.trans_apply]
    have hr : (K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv
        ((K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
          (CochainComplex.next ℕ 0)).toLinearEquiv (cochainClass K 0 a ha)) =
          Submodule.Quotient.mk (⟨a,ha⟩ : LinearMap.ker (K.d 0 1).hom) :=
      class_short_iso K 0 0 CochainComplex.prev_nat_zero a ha
    rw [hr]
    change (K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv
      ((K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
        (CochainComplex.next ℕ 0)).toLinearEquiv
        ((K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
          (CochainComplex.next ℕ 0)).toLinearEquiv.symm
          ((K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv.symm
            (Submodule.Quotient.mk ⟨a,ha⟩)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact (K.sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv.apply_symm_apply _
  | succ q =>
    apply ((K.homologyIsoSc' q (q+1) ((q+1)+1) (CochainComplex.prev_nat_succ q)
      (CochainComplex.next ℕ (q+1))).toLinearEquiv.trans
      (K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv).injective
    simp only [LinearEquiv.trans_apply]
    have hr : (K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv
        ((K.homologyIsoSc' q (q+1) ((q+1)+1) (CochainComplex.prev_nat_succ q)
          (CochainComplex.next ℕ (q+1))).toLinearEquiv (cochainClass K (q+1) a ha)) =
          Submodule.Quotient.mk (⟨a,ha⟩ : LinearMap.ker (K.d (q+1) ((q+1)+1)).hom) :=
      class_short_iso K q (q+1) (CochainComplex.prev_nat_succ q) a ha
    rw [hr]
    change (K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv
      ((K.homologyIsoSc' q (q+1) ((q+1)+1) (CochainComplex.prev_nat_succ q)
        (CochainComplex.next ℕ (q+1))).toLinearEquiv
        ((K.homologyIsoSc' q (q+1) ((q+1)+1) (CochainComplex.prev_nat_succ q)
          (CochainComplex.next ℕ (q+1))).toLinearEquiv.symm
          ((K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv.symm
            (Submodule.Quotient.mk ⟨a,ha⟩)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact (K.sc' q (q+1) ((q+1)+1)).moduleCatHomologyIso.toLinearEquiv.apply_symm_apply _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Categorical
