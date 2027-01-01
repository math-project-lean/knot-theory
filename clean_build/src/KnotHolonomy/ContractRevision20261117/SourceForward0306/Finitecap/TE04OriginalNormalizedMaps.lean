import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalProjectedAW

/-! Exact source-only CP021: actual normalized AW and shuffle on the
same old chain objects have strict AW_N after shuffle_N identity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev ProductN (X Y : TopCat.{0}) :=
  splitComplex (chainComplexQ (actualProduct X Y)) (originalAD07P (actualProduct X Y))

abbrev TensorN (X Y : TopCat.{0}) :=
  splitComplex (awTotalComplex X Y) (originalTensorP X Y)

abbrev productP (X Y : TopCat.{0}) : chainComplexQ (actualProduct X Y) ⟶ ProductN X Y :=
  splitProjection _ (originalAD07P (actualProduct X Y))

abbrev productI (X Y : TopCat.{0}) : ProductN X Y ⟶ chainComplexQ (actualProduct X Y) :=
  splitInclusion _ (originalAD07P (actualProduct X Y))

abbrev tensorP (X Y : TopCat.{0}) : awTotalComplex X Y ⟶ TensorN X Y :=
  splitProjection _ (originalTensorP X Y)

abbrev tensorI (X Y : TopCat.{0}) : TensorN X Y ⟶ awTotalComplex X Y :=
  splitInclusion _ (originalTensorP X Y)

def originalNormalizedAW (X Y : TopCat.{0}) : ProductN X Y ⟶ TensorN X Y :=
  productI X Y ≫ actualAWChainMap X Y ≫ tensorP X Y

def originalNormalizedShuffle (X Y : TopCat.{0}) : TensorN X Y ⟶ ProductN X Y :=
  tensorI X Y ≫ actualShuffleChainMap X Y ≫ productP X Y

private theorem actual_AW_corestriction_ignores_productProjection (X Y : TopCat.{0}) :
    originalAD07P (actualProduct X Y) ≫ actualAWChainMap X Y ≫ tensorP X Y =
      actualAWChainMap X Y ≫ tensorP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change originalTensorPTotal X Y n
    (awTotalMap X Y n ((originalAD07P (actualProduct X Y)).f n z)) =
    originalTensorPTotal X Y n (awTotalMap X Y n z)
  have hz := actualAD07_diff_mem_degenerate (actualProduct X Y) n z
  have h := actual_projected_AW_kills_degeneratePart X Y n _ hz
  simp only [map_sub] at h
  exact (sub_eq_zero.mp h).symm

private theorem actual_AS_after_tensorCorestriction (X Y : TopCat.{0}) :
    actualShuffleChainMap X Y ≫ actualAWChainMap X Y ≫ tensorP X Y = tensorP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun F : awTotalComplex X Y ⟶ awTotalComplex X Y => F.f n z)
    (actual_AS_preserves_original_tensor_projection X Y)

theorem exact_AW_N_after_original_shuffle_N (X Y : TopCat.{0}) :
    originalNormalizedShuffle X Y ≫ originalNormalizedAW X Y = 𝟙 (TensorN X Y) := by
  have hp : productP X Y ≫ productI X Y = originalAD07P (actualProduct X Y) :=
    splitProjection_inclusion _ _
  have ht : tensorI X Y ≫ tensorP X Y = 𝟙 (TensorN X Y) :=
    splitInclusion_projection _ _ (originalTensorP_idempotent X Y)
  calc
    _ = tensorI X Y ≫ actualShuffleChainMap X Y ≫
        ((productP X Y ≫ productI X Y) ≫ actualAWChainMap X Y ≫ tensorP X Y) := by
      simp only [originalNormalizedShuffle, originalNormalizedAW, Category.assoc]
    _ = tensorI X Y ≫ actualShuffleChainMap X Y ≫
        (originalAD07P (actualProduct X Y) ≫ actualAWChainMap X Y ≫ tensorP X Y) := by rw [hp]
    _ = tensorI X Y ≫ (actualShuffleChainMap X Y ≫ actualAWChainMap X Y ≫ tensorP X Y) := by
      rw [actual_AW_corestriction_ignores_productProjection]
    _ = 𝟙 (TensorN X Y) := by
      rw [actual_AS_after_tensorCorestriction, ht]

#print axioms originalNormalizedAW
#print axioms originalNormalizedShuffle
#print axioms exact_AW_N_after_original_shuffle_N

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
