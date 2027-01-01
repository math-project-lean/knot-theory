import KnotHolonomy.ContractRevision20261030.ActualSelfDualWedgeContraction

/-!
SOURCE_ONLY: not elaborated or kernel checked.

One required direction: an actual self-dual two-form is reconstructed
in the original metric-dual row tests of ANY actual tangent basis.
Its coefficients are the original inverse Gram matrix applied to the
same contraction F(b0,bi), scaled by 2/g(b0,b0). Positivity and all matrix
inverses are supplied by the original metric and the actual basis.

The eventual normal-chart caller uses the fixed frozen normal basis.
This is pointwise algebra, not a new target completion or adjoint domain.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
open KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity
open KnotHolonomy.ContractRevision20261030.ActualSelfDualWedgeContraction

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def actualSelfDualGramRowCoefficient
    (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) (i : Fin 3) : W :=
  (2 / g.tensor q (b 0) (b 0)) •
    nativeCoefficientMatrixAction ((actualMetricBilinear g q).toMatrix b)⁻¹
      (fun j => F ![b 0,b j]) i.succ

private theorem actualSelfDualMetricDualWedge_same
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (xi : W) :
    actualSelfDualMetricDualWedge G g q v v xi = 0 := by
  have he : actualMetricDualWedge G g q v v xi = 0 := by
    apply ContinuousAlternatingMap.ext
    intro z
    change actualMetricDualWedge G g q v v xi z = (0 : W)
    simp only [actualMetricDualWedge,ContinuousAlternatingMap.smulRight_apply,
      realCovectorWedge_apply,sub_self,zero_smul]
  rw [actualSelfDualMetricDualWedge,he,nativeHodgeAt_zero,add_zero,smul_zero]

/-- The actual inverse Gram formula, with no orthonormality assumption
on b away from its freezing point. -/
theorem actualSelfDual_gramRow_reconstruct
    (q : ASDGeometry.Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hF : ASDGeometry.hodgeAt G g q F = F) :
    (∑ i : Fin 3, actualSelfDualMetricDualWedge G g q (b 0) (b i.succ)
      (actualSelfDualGramRowCoefficient G g q b F i)) = F := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := (actualMetricBilinear g q).toMatrix b
  let a := g.tensor q (b 0) (b 0)
  let c : Fin 4 → W := fun i => F ![b 0,b i]
  let w := nativeCoefficientMatrixAction M⁻¹ c
  let R := ∑ i : Fin 4, actualSelfDualMetricDualWedge G g q (b 0) (b i) ((2/a) • w i)
  have ha : 0 < a := g.positive q (b 0) (b.ne_zero 0)
  have hMpos : M.PosDef := by
    have hp : (actualMetricBilinear g q).toQuadraticMap.PosDef := by
      intro v hv
      exact g.positive q v hv
    exact ((actualMetricBilinear g q).posDef_toQuadraticMap_iff_matrix b
      (actualMetricBilinear_symmetric g q)).mp hp
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hMpos.isUnit)
  have hsym (i j : Fin 4) : M i j = M j i := by
    simpa only [M,LinearMap.BilinForm.toMatrix_apply,actualMetricBilinear,
      LinearMap.mk₂_apply] using g.symmetric q (b i) (b j)
  have hGw (k : Fin 4) : (∑ i : Fin 4, M k i • w i) = c k := by
    have he : nativeCoefficientMatrixAction M w = c := by
      dsimp only [w]
      rw [←nativeCoefficientMatrixAction_mul,hMinv,nativeCoefficientMatrixAction_one]
    exact congrFun he k
  have hc0 : c 0 = 0 := actualTwoForm_same F (b 0)
  have hscalar (i k : Fin 4) :
      ((a*M i k-M 0 k*M i 0)/2)*(2/a) = M k i-(M 0 k/a)*M 0 i := by
    rw [hsym i k,hsym i 0]
    field_simp [ha.ne']
  have hrow (k : Fin 4) : R ![b 0,b k] = F ![b 0,b k] := by
    have he : (∑ i : Fin 4, (((a*M i k-M 0 k*M i 0)/2)*(2/a)) • w i) = c k := by
      simp only [hscalar,sub_smul,mul_smul,Finset.sum_sub_distrib,←Finset.smul_sum,
        hGw,hc0,smul_zero,sub_zero]
    simpa only [R,ContinuousAlternatingMap.sum_apply,
      actualSelfDualMetricDualWedge_contraction,smul_smul,M,
      LinearMap.BilinForm.toMatrix_apply,actualMetricBilinear,LinearMap.mk₂_apply,a,c]
      using he
  have hR : ASDGeometry.hodgeAt G g q R = R := by
    simp only [R,Fin.sum_univ_succ,nativeHodgeAt_add,
      actualSelfDualMetricDualWedge_isSelfDual,Fin.sum_univ_zero,nativeHodgeAt_zero]
  have hRF : R = F := by
    apply actualSelfDual_eq_of_contraction G g q R F hR hF (b 0) (b.ne_zero 0)
    intro z
    rw [←b.sum_repr z]
    change R.toContinuousMultilinearMap.toMultilinearMap
      ![b 0,∑ i, b.repr z i • b i] =
      F.toContinuousMultilinearMap.toMultilinearMap ![b 0,∑ i, b.repr z i • b i]
    rw [←twoSlotLinear_apply _ _ R.toContinuousMultilinearMap.toMultilinearMap,
      ←twoSlotLinear_apply _ _ F.toContinuousMultilinearMap.toMultilinearMap]
    simp only [map_sum,map_smul,twoSlotLinear_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : W => b.repr z i • x) (hrow i)
  have hRthree : R = ∑ i : Fin 3, actualSelfDualMetricDualWedge G g q (b 0) (b i.succ)
      (actualSelfDualGramRowCoefficient G g q b F i) := by
    dsimp only [R]
    rw [Fin.sum_univ_succ,actualSelfDualMetricDualWedge_same,zero_add]
    rfl
  exact hRthree.symm.trans hRF

#print axioms actualSelfDual_gramRow_reconstruct
end KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows
end
