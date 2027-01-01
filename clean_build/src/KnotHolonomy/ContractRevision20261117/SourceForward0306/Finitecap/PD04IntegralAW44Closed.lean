import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralAW22Closed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
open CategoryTheory Set Function DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01
variable {X : Type} [TopologicalSpace X]
def z44Val (L R : Chain 4 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 8 X) :=
    L (integralSimplexChain 4 (awSelect (TopCat.of X) (awFront 4 4) s)) *
    R (integralSimplexChain 4 (awSelect (TopCat.of X) (awBack 4 4) s))
def z44Cup (L R : Chain 4 X →ₗ[ℤ] ℤ) : Chain 8 X →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 8 X).constr ℤ (z44Val L R)
theorem z44Cup_simplex (L R : Chain 4 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 8 X) : z44Cup L R (integralSimplexChain 8 s) = z44Val L R s := by
  rw [←integralSingularChainBasis_apply];simp [z44Cup]
def zFourProbe (L : Chain 4 X →ₗ[ℤ] ℤ) {n : ℕ} (s : integralSingularSimplex n X) (f : ⦋4⦌ ⟶ ⦋n⦌) :=
    L (integralSimplexChain 4 (awSelect (TopCat.of X) f s))
theorem zFourProbe_boundary (L : Chain 4 X →ₗ[ℤ] ℤ) (hL : ∀ w, L (((integralSingularChains X).d 5 4).hom w) = 0) (s : integralSingularSimplex 9 X) (f : ⦋5⦌ ⟶ ⦋9⦌) :
    (∑ i : Fin 6, (-1:ℤ)^i.val * zFourProbe L s (SimplexCategory.δ i ≫ f)) = 0 := by
  have h := hL (integralSimplexChain 5 (awSelect (TopCat.of X) f s))
  rw [integralSimplexChain_boundary,map_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl; intro i _
  rw [map_zsmul, zsmul_eq_mul]
  change _ * _ = _ * L (integralSimplexChain 4 (awSelect _ (SimplexCategory.δ i) (awSelect _ f s)))
  rw [awSelect_comp];rfl
theorem z44Cup_closed (L R : Chain 4 X →ₗ[ℤ] ℤ) (hL : ∀ w,L (((integralSingularChains X).d 5 4).hom w) = 0) (hR : ∀ w,R (((integralSingularChains X).d 5 4).hom w) = 0) (w : Chain 9 X) :
    z44Cup L R (((integralSingularChains X).d 9 8).hom w) = 0 := by
  suffices (z44Cup L R).comp ((integralSingularChains X).d 9 8).hom = 0 from LinearMap.congr_fun this w
  apply (integralSingularChainBasis 9 X).ext; intro s
  rw [integralSingularChainBasis_apply]
  change z44Cup L R (((integralSingularChains X).d 9 8).hom _) = 0
  rw [integralSimplexChain_boundary,map_sum]
  simp only [map_zsmul,z44Cup_simplex,zsmul_eq_mul]
  have ein (i : Fin 10) : z44Val L R (((TopCat.toSSet.obj (TopCat.of X)).δ i) s) =
      zFourProbe L s (awFront 4 4 ≫ SimplexCategory.δ i) * zFourProbe R s (awBack 4 4 ≫ SimplexCategory.δ i) := by
    unfold z44Val zFourProbe
    change L (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) * R (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) = _
    rw [awSelect_comp,awSelect_comp]
  simp only [ein]
  have l := zFourProbe_boundary L hL s (awFront 5 4)
  have r := zFourProbe_boundary R hR s (awBack 4 5)
  have hFront0 : awFront 4 4 ≫ SimplexCategory.δ (0 : Fin 10) = SimplexCategory.δ (0 : Fin 6) ≫ awFront 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack0 : awBack 4 4 ≫ SimplexCategory.δ (0 : Fin 10) = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront1 : awFront 4 4 ≫ SimplexCategory.δ (1 : Fin 10) = SimplexCategory.δ (1 : Fin 6) ≫ awFront 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack1 : awBack 4 4 ≫ SimplexCategory.δ (1 : Fin 10) = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront2 : awFront 4 4 ≫ SimplexCategory.δ (2 : Fin 10) = SimplexCategory.δ (2 : Fin 6) ≫ awFront 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack2 : awBack 4 4 ≫ SimplexCategory.δ (2 : Fin 10) = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront3 : awFront 4 4 ≫ SimplexCategory.δ (3 : Fin 10) = SimplexCategory.δ (3 : Fin 6) ≫ awFront 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack3 : awBack 4 4 ≫ SimplexCategory.δ (3 : Fin 10) = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront4 : awFront 4 4 ≫ SimplexCategory.δ (4 : Fin 10) = SimplexCategory.δ (4 : Fin 6) ≫ awFront 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack4 : awBack 4 4 ≫ SimplexCategory.δ (4 : Fin 10) = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront5 : awFront 4 4 ≫ SimplexCategory.δ (5 : Fin 10) = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack5 : awBack 4 4 ≫ SimplexCategory.δ (5 : Fin 10) = SimplexCategory.δ (1 : Fin 6) ≫ awBack 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront6 : awFront 4 4 ≫ SimplexCategory.δ (6 : Fin 10) = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack6 : awBack 4 4 ≫ SimplexCategory.δ (6 : Fin 10) = SimplexCategory.δ (2 : Fin 6) ≫ awBack 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront7 : awFront 4 4 ≫ SimplexCategory.δ (7 : Fin 10) = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack7 : awBack 4 4 ≫ SimplexCategory.δ (7 : Fin 10) = SimplexCategory.δ (3 : Fin 6) ≫ awBack 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront8 : awFront 4 4 ≫ SimplexCategory.δ (8 : Fin 10) = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack8 : awBack 4 4 ≫ SimplexCategory.δ (8 : Fin 10) = SimplexCategory.δ (4 : Fin 6) ≫ awBack 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hFront9 : awFront 4 4 ≫ SimplexCategory.δ (9 : Fin 10) = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have hBack9 : awBack 4 4 ≫ SimplexCategory.δ (9 : Fin 10) = SimplexCategory.δ (5 : Fin 6) ≫ awBack 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have qL : SimplexCategory.δ (5 : Fin 6) ≫ awFront 5 4 = awFront 4 5 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  have qR : SimplexCategory.δ (0 : Fin 6) ≫ awBack 4 5 = awBack 5 4 := by apply SimplexCategory.Hom.ext;ext j;fin_cases j <;> rfl
  norm_num [Fin.sum_univ_succ] at l r ⊢
  rw [hFront0,hBack0,hFront1,hBack1,hFront2,hBack2,hFront3,hBack3,hFront4,hBack4,hFront5,hBack5,hFront6,hBack6,hFront7,hBack7,hFront8,hBack8,hFront9,hBack9]
  rw [qL] at l;rw [qR] at r
  linear_combination (zFourProbe R s (awBack 5 4)) * l + (zFourProbe L s (awFront 4 5)) * r
#print axioms z44Cup_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
