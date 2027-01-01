import AD011014PrismMembershipV2
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import P013SmoothPrism

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Convexity
open scoped Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Staircase

open AD01Reentry1014

theorem stairVertex_eq_predAbove {n : ℕ} (i : Fin (n+1)) :
    stairVertex i = i.predAbove := by
  funext j
  apply Fin.ext
  by_cases h : j ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc i j h]
    simp only [stairVertex, Fin.coe_castPred]
    exact ite_eq_left h
  · rw [Fin.predAbove_of_castSucc_lt i j (lt_of_not_ge h)]
    simp only [stairVertex, Fin.val_pred]
    exact ite_eq_right h

theorem singular_map_apply {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj X).obj a)
    (w : StdSimplex ℝ (Fin (a.unop.len+1))) :
    TopCat.toSSetObjEquiv Y a ((TopCat.toSSet.map f).app a s) w =
      f (TopCat.toSSetObjEquiv X a s w) := rfl

theorem singular_product_apply (X Y : TopCat.{0}) (a : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj X).obj a) (t : (TopCat.toSSet.obj Y).obj a)
    (w : StdSimplex ℝ (Fin (a.unop.len+1))) :
    TopCat.toSSetObjEquiv (X ⊗ Y) a
      ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app a (s,t)) w =
        (TopCat.toSSetObjEquiv X a s w, TopCat.toSSetObjEquiv Y a t w) := by
  apply Prod.ext
  · have h := congrArg (fun k : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶
        TopCat.toSSet.obj X => k.app a (s,t))
      (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
    exact congrArg (fun z => TopCat.toSSetObjEquiv X a z w) h
  · have h := congrArg (fun k : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶
        TopCat.toSSet.obj Y => k.app a (s,t))
      (Functor.Monoidal.μ_snd TopCat.toSSet X Y)
    exact congrArg (fun z => TopCat.toSSetObjEquiv Y a z w) h

theorem intervalSimplex_apply {n : ℕ} (s : (Δ[1] : SSet.{0}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n+1))) :
    TopCat.toSSetObjEquiv TopCat.I (op ⦋n⦌)
      (SSet.stdSimplex.toSSetObjI.app (op ⦋n⦌) s) w =
      TopCat.stdSimplexHomeomorphI (StdSimplex.map (SSet.stdSimplex.objEquiv s) w) := by
  simp only [SSet.stdSimplex.toSSetObjI, Adjunction.homEquiv_unit,
    NatTrans.comp_app, types_comp_apply]
  change SSet.stdSimplex.toTopObjIsoI.hom
    ((TopCat.Hom.hom (((sSetTopAdj.unit.app Δ[1]).app (op ⦋n⦌) s).down)) ⟨w⟩) = _
  rw [sSetTopAdj_unit_app_app_down]
  have hs : SSet.yonedaEquiv.symm s =
      SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s) := by
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_map,
      Equiv.symm_apply_apply]
  rw [hs]
  change TopCat.stdSimplexHomeomorphI
    (SimplexCategory.toTopHomeo ⦋1⦌
      ((SSet.toTop.map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s)))
        (SimplexCategory.toTopHomeo ⦋n⦌ |>.symm w))) = _
  rw [← SimplexCategory.toTopHomeo_symm_naturality_apply, Homeomorph.apply_symm_apply]

/-- The time coordinate in Mathlib's actual product-simplex staircase is
the original AD01 sum of the upper vertices' weights. -/
theorem intervalStaircase_time {n : ℕ} (i : Fin (n+1))
    (w : StdSimplex ℝ (Fin (n+2))) :
    TopCat.I.homeomorph.{0}
      (TopCat.toSSetObjEquiv TopCat.I.{0} (op ⦋n+1⦌)
        (SSet.stdSimplex.toSSetObjI.{0}.app (op ⦋n+1⦌)
          (SSet.stdSimplex.objMk₁ i.succ.castSucc)) w) =
      ⟨stairTime i (fun j => w.weights j), stairTime_mem i w⟩ := by
  rw [intervalSimplex_apply (n := n+1) (SSet.stdSimplex.objMk₁ i.succ.castSucc) w]
  apply Subtype.ext
  change (StdSimplex.map
      (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁ i.succ.castSucc)) w).weights 1 =
    stairTime i (fun j => w.weights j)
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Finsupp.coe_finsetSum, Finset.sum_apply, stairTime_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finsupp.single_apply]
  have h : (SSet.stdSimplex.objEquiv.{0}
      (SSet.stdSimplex.objMk₁.{0} i.succ.castSucc)) j = 1 ↔ i.val < j.val := by
    change (SSet.stdSimplex.objMk₁.{0} i.succ.castSucc) j = 1 ↔ i.val < j.val
    rw [SSet.stdSimplex.objMk₁_apply_eq_one_iff]
    change i.val+1 ≤ j.val ↔ i.val < j.val
    omega
  simp only [h]

variable {X Y : TopCat.{0}} {f g : X ⟶ Y}

/-- Evaluation of the supplied original topological homotopy on a
simplex times the closed interval. -/
def homotopyPrism (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) : C(Prism n,Y) where
  toFun z := H (z.2, TopCat.toSSetObjEquiv X (op ⦋n⦌) s z.1)
  continuous_toFun := H.continuous.comp
    (continuous_snd.prodMk ((TopCat.toSSetObjEquiv X (op ⦋n⦌) s).continuous.comp continuous_fst))

/-- Exact simplex readback: the ordinary staircase used to build the
original signed chain prism is the original AD01 `prismSingular`.
The statement retains the supplied `H`, `s`, and `i` literally. -/
theorem toSSet_staircase (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n+1)) :
    H.toSSet.toSimplicialObjectHomotopy.h i s =
      prismSingular (homotopyPrism H s) i := by
  apply (TopCat.toSSetObjEquiv Y (op ⦋n+1⦌)).injective
  ext w
  rw [prismSingular_apply]
  change TopCat.toSSetObjEquiv Y (op ⦋n+1⦌)
      ((TopCat.toSSet.map H.h).app (op ⦋n+1⦌)
        ((Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app (op ⦋n+1⦌)
          (((TopCat.toSSet.obj X).σ i) s,
            SSet.stdSimplex.toSSetObjI.app (op ⦋n+1⦌)
              (SSet.stdSimplex.objMk₁ i.succ.castSucc)))) w = _
  rw [singular_map_apply, singular_product_apply]
  change H (TopCat.I.homeomorph.{0}
      (TopCat.toSSetObjEquiv TopCat.I.{0} (op ⦋n+1⦌)
        (SSet.stdSimplex.toSSetObjI.{0}.app (op ⦋n+1⦌)
          (SSet.stdSimplex.objMk₁ i.succ.castSucc)) w),
      TopCat.toSSetObjEquiv X (op ⦋n+1⦌) (((TopCat.toSSet.obj X).σ i) s) w) = _
  rw [intervalStaircase_time, TopCat.toSSetObjEquiv_σ_apply]
  simp only [homotopyPrism, ContinuousMap.coe_mk, stairPoint, stairVertex_eq_predAbove]

theorem toSSet_staircase_apply (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n+1))
    (w : StdSimplex ℝ (Fin (n+2))) :
    TopCat.toSSetObjEquiv Y (op ⦋n+1⦌)
      (H.toSSet.toSimplicialObjectHomotopy.h i s) w =
        H ((stairPoint i w).2,
          TopCat.toSSetObjEquiv X (op ⦋n⦌) s (stairPoint i w).1) := by
  rw [toSSet_staircase, prismSingular_apply]
  rfl

/-- The same readback after the original inclusion into the ambient
manifold. This is the form used by a pullback admissible subcomplex on W. -/
theorem toSSet_staircase_postcompose {Z : TopCat.{0}} (u : Y ⟶ Z)
    (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n+1)) :
    (TopCat.toSSet.map u).app (op ⦋n+1⦌)
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      prismSingular (u.hom.comp (homotopyPrism H s)) i := by
  apply (TopCat.toSSetObjEquiv Z (op ⦋n+1⦌)).injective
  ext w
  rw [singular_map_apply, toSSet_staircase, prismSingular_apply, prismSingular_apply]
  rfl

theorem toSSet_staircase_postcompose_apply {Z : TopCat.{0}} (u : Y ⟶ Z)
    (H : TopCat.Homotopy f g) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n+1))
    (w : StdSimplex ℝ (Fin (n+2))) :
    TopCat.toSSetObjEquiv Z (op ⦋n+1⦌)
      ((TopCat.toSSet.map u).app (op ⦋n+1⦌)
        (H.toSSet.toSimplicialObjectHomotopy.h i s)) w =
      u (H ((stairPoint i w).2,
        TopCat.toSSetObjEquiv X (op ⦋n⦌) s (stairPoint i w).1)) := by
  rw [singular_map_apply, toSSet_staircase_apply]

/-- Readback in the exact `P013SmoothPrism.localPrism` vocabulary used by
the actual AD01 receiver and the chosen local pullback subcomplex. -/
theorem toSSet_staircase_pushed
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (ι : C(A,B)) {f₀ f₁ : TopCat.of A ⟶ TopCat.of A}
    (H : TopCat.Homotopy f₀ f₁) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌) (i : Fin (n+1)) :
    (TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋n+1⦌)
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      prismSingular (P013SmoothPrism.localPrism ι H.toContinuousMap s) i := by
  rw [toSSet_staircase_postcompose]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Staircase
