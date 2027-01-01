import KnotHolonomy.ContractRevision20261030.ActualNormalCovariantSobolevOperator
import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits

/-!
SOURCE_ONLY until a matching full kernel-on receipt exists.

Apply only the fixed inverse of the original frozen normal frame to
the four actual rank-one value rows. The resulting canonical Bessel
witness is a literal finite linear image of the existing witness, so
its norm is controlled before every field and translation. No variable
multiplier theorem or new regularity hypothesis is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalFrozenInverseBessel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelScalarCoordinates NativeModelCovariantPartials
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualFrozenTwoTensorTrace ActualNormalOneFormJetExpansion ActualNormalCoulombValueL2
open ActualNormalFrozenScalarUnits
open KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
open KnotHolonomy.ContractRevision20261030.ActualNormalCovariantSobolevOperator

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual fixed inverse frame, acting on finite coefficient arrays.
The definition is independent of the field, the shift and the equation. -/
def actualNormalFrozenInverseArrayMap
    (s : Completion.Surface d) (z0 : Model 4) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Fin 4 → Fin coefficientDimension → E) →L[ℝ] ActualCovariantCoordinateArray 1 E :=
  ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
    ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0) •
      ((ContinuousLinearMap.proj out : (Fin coefficientDimension → E) →L[ℝ] E).comp
        (ContinuousLinearMap.proj j : (Fin 4 → Fin coefficientDimension → E) →L[ℝ]
          (Fin coefficientDimension → E)))

theorem actualNormalFrozenInverseArrayMap_apply
    (s : Completion.Surface d) (z0 : Model 4) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4 → Fin coefficientDimension → E) (index : Fin 1 → Fin 4)
    (out : Fin coefficientDimension) :
    actualNormalFrozenInverseArrayMap S s z0 E a index out =
      ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0) • a j out := by
  simp only [actualNormalFrozenInverseArrayMap,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

/-- The inverse formula for any pointwise rank-one normal tensor. It
does not assert regularity of the selected rough representative. -/
theorem actualNormalCanonicalCoefficient_from_frozen
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f index out z =
      ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0) *
        actualNormalFrozenScalarCoefficient S s z0 j out f z := by
  let e : Fin 4 → ℝ := fun i =>
    nativeModelScalarTensorCoefficient coefficientBasis f (fun _ => i) out z
  have hf (j : Fin 4) : actualNormalFrozenScalarCoefficient S s z0 j out f z =
      fixedMatrixFrame e (nativeNormalFrozenFrameMatrix S s z0) j := by
    simp only [actualNormalFrozenScalarCoefficient,actualNormalOneFormFrozenComponent,
      fixedMatrixFrame,e,nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,
      map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  have hinv := fixedMatrixFrame_inverse e (nativeNormalFrozenFrameMatrix S s z0)
    (nativeNormalFrozenFrameInverse S s z0)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1 (index 0)
  have hi : index = fun _ => index 0 := by
    funext i
    fin_cases i
    rfl
  calc
    _ = e (index 0) := by dsimp only [e]; rw [hi]
    _ = ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0) *
        fixedMatrixFrame e (nativeNormalFrozenFrameMatrix S s z0) j := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by simp_rw [← hf]

/-- Preserve the exact frozen Bessel witnesses and the same cutoff.
This provides the canonical array consumed by the covariant-jet bound;
its constant is the norm of a single fixed four-term linear map. -/
theorem actualNormalFrozenInverseBessel_same_cutoff
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (k : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (psi : Model 4 → ℝ)
    (R : Fin 4 → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ))
    (hR : ∀ j out, ∃ hLp : MemLp (fun z => psi z*
        actualNormalFrozenScalarCoefficient S s z0 j out f z) 2 volume,
      (R j out).toDistr = nativeRealL2Distribution _ hLp) :
    (∀ index out, ∃ hLp : MemLp (fun z => psi z*
        nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
      (actualNormalFrozenInverseArrayMap S s z0 (H^{(k : ℝ)}(Model 4,ℂ)) R index out).toDistr =
        nativeRealL2Distribution _ hLp) ∧
    ‖actualNormalFrozenInverseArrayMap S s z0 (H^{(k : ℝ)}(Model 4,ℂ)) R‖ₑ^2 ≤
      ‖actualNormalFrozenInverseArrayMap S s z0 (H^{(k : ℝ)}(Model 4,ℂ))‖ₑ^2 * ‖R‖ₑ^2 := by
  constructor
  · intro index out
    choose hLp hdist using fun j => hR j out
    let a : Fin 4 → ℝ := fun j => nativeNormalFrozenFrameInverse S s z0 j (index 0)
    let v : Fin 4 → Model 4 → ℝ := fun j z =>
      psi z*actualNormalFrozenScalarCoefficient S s z0 j out f z
    have heq : (fun z => psi z*nativeModelScalarTensorCoefficient coefficientBasis f index out z) =
        (fun z => ∑ j : Fin 4, a j*v j z) := by
      funext z
      rw [actualNormalCanonicalCoefficient_from_frozen S s z0 hz0 f index out z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a,v]
      ring
    have hsum : MemLp (fun z => ∑ j : Fin 4, a j*v j z) 2 volume :=
      memLp_finsetSum Finset.univ (fun j _ => (hLp j).const_mul (a j))
    have hc : MemLp (fun z => psi z*nativeModelScalarTensorCoefficient coefficientBasis f index out z)
        2 volume := by rw [heq]; exact hsum
    refine ⟨hc,?_⟩
    have hmap :
        (actualNormalFrozenInverseArrayMap S s z0 (H^{(k : ℝ)}(Model 4,ℂ)) R index out).toDistr =
        ∑ j : Fin 4, a j • (R j out).toDistr := by
      rw [actualNormalFrozenInverseArrayMap_apply,← finiteSobolevDistributionMap_apply k]
      simp only [map_sum,map_smul,finiteSobolevDistributionMap_apply,a]
    rw [hmap,nativeRealL2Distribution_ae_congr _ _ hc hsum
      (Eventually.of_forall (fun z => congrFun heq z)),
      nativeRealL2Distribution_finsetSum Finset.univ (fun j z => a j*v j z)
        (fun j => (hLp j).const_mul (a j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdist j,nativeRealL2Distribution_const_mul]
  · let M := actualNormalFrozenInverseArrayMap S s z0 (H^{(k : ℝ)}(Model 4,ℂ))
    have h : ‖M R‖ₑ ≤ ‖M‖ₑ*‖R‖ₑ := by
      simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using
        ENNReal.ofReal_le_ofReal (M.le_opNorm R)
    exact (pow_le_pow_left₀ bot_le h 2).trans_eq (mul_pow _ _ _)

#print axioms actualNormalFrozenInverseArrayMap_apply
#print axioms actualNormalCanonicalCoefficient_from_frozen
#print axioms actualNormalFrozenInverseBessel_same_cutoff
end KnotHolonomy.ContractRevision20261030.ActualNormalFrozenInverseBessel
end
