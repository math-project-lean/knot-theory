import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.EpiMono

noncomputable section
open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative

theorem actual_h1_functional_cocycle_representative
    (X : Type u) [TopologicalSpace X] (ell : H1Q X →ₗ[ℚ] ℚ) :
    let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).obj (TopCat.of X))
    ∃ c : C.X 1 →ₗ[ℚ] ℚ,
      c.comp (C.d 2 1).hom = 0 ∧
      c.comp (C.iCycles 1).hom = ell.comp (C.homologyπ 1).hom := by
  classical
  let C := (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    rationalCoefficient.{u}).obj (TopCat.of X))
  let inc : C.cycles 1 →ₗ[ℚ] C.X 1 := (C.iCycles 1).hom
  let pi : C.cycles 1 →ₗ[ℚ] H1Q X := (C.homologyπ 1).hom
  have hker : LinearMap.ker inc = ⊥ := by
    exact (ModuleCat.mono_iff_ker_eq_bot (C.iCycles 1)).1 inferInstance
  obtain ⟨r,hr⟩ := inc.exists_leftInverse_of_injective hker
  let c : C.X 1 →ₗ[ℚ] ℚ := (ell.comp pi).comp r
  have hrestrict : c.comp inc = ell.comp pi := by
    dsimp only [c]
    rw [LinearMap.comp_assoc,hr,LinearMap.comp_id]
  have hd : inc.comp (C.toCycles 2 1).hom = (C.d 2 1).hom := by
    simpa only [inc,ModuleCat.hom_comp] using
      congrArg (fun f : C.X 2 ⟶ C.X 1 => f.hom) (C.toCycles_i 2 1)
  have hpi : pi.comp (C.toCycles 2 1).hom = 0 := by
    simpa only [pi,ModuleCat.hom_comp,ModuleCat.hom_zero] using!
      congrArg (fun f : C.X 2 ⟶ C.homology 1 => f.hom)
        (C.toCycles_comp_homologyπ 2 1)
  refine ⟨c,?_,hrestrict⟩
  rw [← hd,← LinearMap.comp_assoc,hrestrict,LinearMap.comp_assoc,hpi,
    LinearMap.comp_zero]

theorem actual_h1_cocycle_representative_pullback
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (ell : H1Q Y →ₗ[ℚ] ℚ) :
    let S := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u})
    let CX := S.obj (TopCat.of X)
    let CY := S.obj (TopCat.of Y)
    let F := S.map (TopCat.ofHom f)
    ∀ cY : CY.X 1 →ₗ[ℚ] ℚ,
      cY.comp (CY.d 2 1).hom = 0 →
      cY.comp (CY.iCycles 1).hom = ell.comp (CY.homologyπ 1).hom →
      let cX := cY.comp (F.f 1).hom
      cX.comp (CX.d 2 1).hom = 0 ∧
      cX.comp (CX.iCycles 1).hom =
        (ell.comp (H1Functor.map (TopCat.ofHom f)).hom).comp (CX.homologyπ 1).hom := by
  let S := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u})
  let CX := S.obj (TopCat.of X)
  let CY := S.obj (TopCat.of Y)
  let F := S.map (TopCat.ofHom f)
  dsimp only
  intro cY hcY hrep
  let cX := cY.comp (F.f 1).hom
  let g := (HomologicalComplex.cyclesMap F 1).hom
  have hchain : (F.f 1).hom.comp (CX.d 2 1).hom =
      (CY.d 2 1).hom.comp (F.f 2).hom := by
    simpa only [ModuleCat.hom_comp] using
      congrArg (fun h : CX.X 2 ⟶ CY.X 1 => h.hom) (F.comm 2 1).symm
  have hcycles : (F.f 1).hom.comp (CX.iCycles 1).hom =
      (CY.iCycles 1).hom.comp g := by
    simpa only [g,ModuleCat.hom_comp] using
      congrArg (fun h : CX.cycles 1 ⟶ CY.X 1 => h.hom)
        (HomologicalComplex.cyclesMap_i F 1).symm
  have hpi : (H1Functor.map (TopCat.ofHom f)).hom.comp (CX.homologyπ 1).hom =
      (CY.homologyπ 1).hom.comp g := by
    change (HomologicalComplex.homologyMap F 1).hom.comp (CX.homologyπ 1).hom =
      (CY.homologyπ 1).hom.comp g
    simpa only [g,ModuleCat.hom_comp] using
      congrArg (fun h : CX.cycles 1 ⟶ CY.homology 1 => h.hom)
        (HomologicalComplex.homologyπ_naturality F 1)
  constructor
  · change (cY.comp (F.f 1).hom).comp (CX.d 2 1).hom = 0
    rw [LinearMap.comp_assoc,hchain,← LinearMap.comp_assoc,hcY,LinearMap.zero_comp]
  · ext z
    change cY ((F.f 1).hom ((CX.iCycles 1).hom z)) =
      ell ((H1Functor.map (TopCat.ofHom f)).hom ((CX.homologyπ 1).hom z))
    have h1 : (F.f 1).hom ((CX.iCycles 1).hom z) =
        (CY.iCycles 1).hom (g z) := LinearMap.congr_fun hcycles z
    have h2 : cY ((CY.iCycles 1).hom (g z)) =
        ell ((CY.homologyπ 1).hom (g z)) := LinearMap.congr_fun hrep (g z)
    have h3 : (H1Functor.map (TopCat.ofHom f)).hom ((CX.homologyπ 1).hom z) =
        (CY.homologyπ 1).hom (g z) := LinearMap.congr_fun hpi z
    exact (congrArg cY h1).trans (h2.trans (congrArg ell h3.symm))

end KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative
