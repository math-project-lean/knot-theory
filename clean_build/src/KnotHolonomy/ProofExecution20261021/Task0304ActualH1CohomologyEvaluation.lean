import KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation

private theorem linear_functional_factors_of_kernel_le
    {A B : Type u} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (d : A →ₗ[ℚ] B) (alpha : A →ₗ[ℚ] ℚ)
    (hker : LinearMap.ker d ≤ LinearMap.ker alpha) :
    ∃ beta : B →ₗ[ℚ] ℚ, beta.comp d = alpha := by
  classical
  let k : LinearMap.range d →ₗ[ℚ] ℚ :=
    (d.ker.liftQ alpha hker).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨beta,hbeta⟩ := k.exists_extend
  refine ⟨beta,?_⟩
  ext x
  let dx : LinearMap.range d := d.rangeRestrict x
  have hq : d.quotKerEquivRange.symm dx = d.ker.mkQ x :=
    d.quotKerEquivRange_symm_apply_image x dx.property
  calc
    beta (d x) = k dx := LinearMap.congr_fun hbeta dx
    _ = d.ker.liftQ alpha hker (d.quotKerEquivRange.symm dx) := rfl
    _ = d.ker.liftQ alpha hker (d.ker.mkQ x) := congrArg (d.ker.liftQ alpha hker) hq
    _ = alpha x := rfl

/-- The literal degree-one cochain space is `C.X 1 →ₗ[ℚ] ℚ`. Annihilating the
actual cycles is equivalent to factoring through the actual differential to C0. -/
theorem actual_one_cochain_coboundary_iff_zero_on_cycles
    (X : Type u) [TopologicalSpace X] :
    let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).obj (TopCat.of X))
    ∀ alpha : C.X 1 →ₗ[ℚ] ℚ,
      (∃ beta : C.X 0 →ₗ[ℚ] ℚ, beta.comp (C.d 1 0).hom = alpha) ↔
        alpha.comp (C.iCycles 1).hom = 0 := by
  classical
  let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    rationalCoefficient.{u}).obj (TopCat.of X))
  dsimp only
  intro alpha
  have hdi : (C.d 1 0).hom.comp (C.iCycles 1).hom = 0 := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_zero] using
      congrArg (fun f : C.cycles 1 ⟶ C.X 0 => f.hom) (C.iCycles_d 1 0)
  constructor
  · rintro ⟨beta,hbeta⟩
    rw [← hbeta,LinearMap.comp_assoc,hdi,LinearMap.comp_zero]
  · intro hzero
    apply linear_functional_factors_of_kernel_le (C.d 1 0).hom alpha
    intro x hx
    change alpha x = 0
    change (C.d 1 0).hom x = 0 at hx
    have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
      (ComplexShape.down ℕ).next_eq' (by rfl)
    let z : (C.sc 1).moduleCatLeftHomologyData.K := ⟨x,by
      change (C.d 1 ((ComplexShape.down ℕ).next 1)).hom x = 0
      rw [hnext]
      exact hx⟩
    let y : C.cycles 1 := (C.sc 1).moduleCatCyclesIso.inv.hom z
    have hy : (C.iCycles 1).hom y = x := by
      have he := congrArg
        (fun f : (C.sc 1).moduleCatLeftHomologyData.K ⟶ C.X 1 => f.hom z)
        ((C.sc 1).moduleCatCyclesIso_inv_iCycles)
      change (C.iCycles 1).hom y = x at he
      exact he
    have h := LinearMap.congr_fun hzero y
    change alpha ((C.iCycles 1).hom y) = 0 at h
    rw [hy] at h
    exact h

/-- For an actual representative of an actual H1 functional, zero evaluation
is equivalent to being an actual coboundary, with the literal C0 differential. -/
theorem actual_h1_evaluation_zero_iff_coboundary
    (X : Type u) [TopologicalSpace X] (ell : H1Q X →ₗ[ℚ] ℚ) :
    let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).obj (TopCat.of X))
    ∀ alpha : C.X 1 →ₗ[ℚ] ℚ,
      alpha.comp (C.iCycles 1).hom = ell.comp (C.homologyπ 1).hom →
      (ell = 0 ↔ ∃ beta : C.X 0 →ₗ[ℚ] ℚ, beta.comp (C.d 1 0).hom = alpha) := by
  let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    rationalCoefficient.{u}).obj (TopCat.of X))
  dsimp only
  intro alpha hrep
  let pi : C.cycles 1 →ₗ[ℚ] H1Q X := (C.homologyπ 1).hom
  have hpi : Function.Surjective pi := by
    exact (ModuleCat.epi_iff_surjective (C.homologyπ 1)).1 inferInstance
  constructor
  · intro hell
    apply (actual_one_cochain_coboundary_iff_zero_on_cycles X alpha).2
    ext z
    change alpha ((C.iCycles 1).hom z) = 0
    have h := LinearMap.congr_fun hrep z
    change alpha ((C.iCycles 1).hom z) = ell (pi z) at h
    exact h.trans (by rw [hell,LinearMap.zero_apply])
  · intro hboundary
    have hzero := (actual_one_cochain_coboundary_iff_zero_on_cycles X alpha).1 hboundary
    ext x
    change ell x = 0
    obtain ⟨z,hz⟩ := hpi x
    have hr := LinearMap.congr_fun hrep z
    have h0 := LinearMap.congr_fun hzero z
    change alpha ((C.iCycles 1).hom z) = ell (pi z) at hr
    change alpha ((C.iCycles 1).hom z) = 0 at h0
    have h : ell (pi z) = 0 := hr.symm.trans h0
    simpa only [hz] using h

/-- The accepted representative construction supplies the inputs of the zero
criterion for every functional; no abstract H1-cohomology quotient is needed. -/
theorem actual_h1_functional_representative_detects_zero
    (X : Type u) [TopologicalSpace X] (ell : H1Q X →ₗ[ℚ] ℚ) :
    let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).obj (TopCat.of X))
    ∃ alpha : C.X 1 →ₗ[ℚ] ℚ,
      alpha.comp (C.d 2 1).hom = 0 ∧
      alpha.comp (C.iCycles 1).hom = ell.comp (C.homologyπ 1).hom ∧
      (ell = 0 ↔ ∃ beta : C.X 0 →ₗ[ℚ] ℚ, beta.comp (C.d 1 0).hom = alpha) := by
  obtain ⟨alpha,hclosed,hrep⟩ := actual_h1_functional_cocycle_representative X ell
  exact ⟨alpha,hclosed,hrep,actual_h1_evaluation_zero_iff_coboundary X ell alpha hrep⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation
