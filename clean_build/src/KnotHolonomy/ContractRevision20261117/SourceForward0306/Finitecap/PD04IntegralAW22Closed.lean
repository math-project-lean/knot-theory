import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalAWFaces
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeActualPlusOneProbe
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01
def awSelect (X : TopCat.{0}) {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (s : simplex X n) : simplex X k := (TopCat.toSSet.obj X).map f.op s
theorem awSelect_comp (X : TopCat.{0}) {n k j : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (g : ⦋j⦌ ⟶ ⦋k⦌) (s : simplex X n) : awSelect X g (awSelect X f s) = awSelect X (g ≫ f) s := ((TopCat.toSSet.obj X).map_comp_apply f.op g.op s).symm
variable {X : Type} [TopologicalSpace X]
def z22Val (L R : Chain 2 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 X) :=
    L (integralSimplexChain 2 (awSelect (TopCat.of X) (awFront 2 2) s)) *
    R (integralSimplexChain 2 (awSelect (TopCat.of X) (awBack 2 2) s))
def z22Cup (L R : Chain 2 X →ₗ[ℤ] ℤ) : Chain 4 X →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 4 X).constr ℤ (z22Val L R)
theorem z22Cup_simplex (L R : Chain 2 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 X) : z22Cup L R (integralSimplexChain 4 s) = z22Val L R s := by
  rw [←integralSingularChainBasis_apply];simp [z22Cup]
def zProbe (L : Chain 2 X →ₗ[ℤ] ℤ) {n : ℕ} (s : integralSingularSimplex n X) (f : ⦋2⦌ ⟶ ⦋n⦌) :=
    L (integralSimplexChain 2 (awSelect (TopCat.of X) f s))
theorem zProbe_tetra (L : Chain 2 X →ₗ[ℤ] ℤ) (hL : ∀ w, L (((integralSingularChains X).d 3 2).hom w) = 0) (s : integralSingularSimplex 5 X) (f : ⦋3⦌ ⟶ ⦋5⦌) :
    (∑ i : Fin 4, (-1:ℤ)^i.val * zProbe L s (SimplexCategory.δ i ≫ f)) = 0 := by
  have h := hL (integralSimplexChain 3 (awSelect (TopCat.of X) f s))
  rw [integralSimplexChain_boundary,map_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl; intro i _
  rw [map_zsmul, zsmul_eq_mul]
  change _ * _ = _ * L (integralSimplexChain 2 (awSelect _ (SimplexCategory.δ i) (awSelect _ f s)))
  rw [awSelect_comp];rfl
theorem z22Cup_closed (L R : Chain 2 X →ₗ[ℤ] ℤ) (hL : ∀ w,L (((integralSingularChains X).d 3 2).hom w) = 0) (hR : ∀ w,R (((integralSingularChains X).d 3 2).hom w) = 0) (w : Chain 5 X) :
    z22Cup L R (((integralSingularChains X).d 5 4).hom w) = 0 := by
  suffices (z22Cup L R).comp ((integralSingularChains X).d 5 4).hom = 0 from LinearMap.congr_fun this w
  apply (integralSingularChainBasis 5 X).ext; intro s
  rw [integralSingularChainBasis_apply]
  change z22Cup L R (((integralSingularChains X).d 5 4).hom _) = 0
  rw [integralSimplexChain_boundary,map_sum]
  simp only [map_zsmul,z22Cup_simplex,zsmul_eq_mul]
  have ein (i : Fin 6) : z22Val L R (((TopCat.toSSet.obj (TopCat.of X)).δ i) s) =
      zProbe L s (awFront 2 2 ≫ SimplexCategory.δ i) * zProbe R s (awBack 2 2 ≫ SimplexCategory.δ i) := by
    unfold z22Val zProbe
    change L (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) * R (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) = _
    rw [awSelect_comp,awSelect_comp]
  simp only [ein]
  have l := zProbe_tetra L hL s (awFront 3 2)
  have r := zProbe_tetra R hR s (awBack 2 3)
  have hFront0 : awFront 2 2 ≫ SimplexCategory.δ (0 : Fin 6) = SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack0 : awBack 2 2 ≫ SimplexCategory.δ (0 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront1 : awFront 2 2 ≫ SimplexCategory.δ (1 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack1 : awBack 2 2 ≫ SimplexCategory.δ (1 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront2 : awFront 2 2 ≫ SimplexCategory.δ (2 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack2 : awBack 2 2 ≫ SimplexCategory.δ (2 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront3 : awFront 2 2 ≫ SimplexCategory.δ (3 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack3 : awBack 2 2 ≫ SimplexCategory.δ (3 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront4 : awFront 2 2 ≫ SimplexCategory.δ (4 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack4 : awBack 2 2 ≫ SimplexCategory.δ (4 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront5 : awFront 2 2 ≫ SimplexCategory.δ (5 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack5 : awBack 2 2 ≫ SimplexCategory.δ (5 : Fin 6) = SimplexCategory.δ (3 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have qL : SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2 = awFront 2 3 := by apply SimplexCategory.Hom.ext;ext k;fin_cases k <;> rfl
  have qR : SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3 = awBack 3 2 := by apply SimplexCategory.Hom.ext;ext k;fin_cases k <;> rfl
  norm_num [Fin.sum_univ_succ] at l r ⊢
  rw [hFront0,hBack0,hFront1,hBack1,hFront2,hBack2,hFront3,hBack3,hFront4,hBack4,hFront5,hBack5]
  rw [qL] at l;rw [qR] at r
  linear_combination (zProbe R s (awBack 3 2)) * l + (zProbe L s (awFront 2 3)) * r
#print axioms z22Cup_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
