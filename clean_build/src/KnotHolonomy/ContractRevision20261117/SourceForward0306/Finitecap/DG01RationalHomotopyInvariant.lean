import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualSupportSquare
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
theorem absoluteSupportEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (j : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) coeff j) := by
  let F := (singularChainComplexFunctor (ModuleCat ℚ)).obj coeff ⋙ HomologicalComplex.homologyFunctor _ _ j
  change IsIso (F.map (TopCat.ofHom e.toFun))
  refine ⟨F.map (TopCat.ofHom e.invFun), ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    let P : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 (TopCat.of X)) := e.left_inv.some
    exact P.congr_homologyMap_singularChainComplexFunctor coeff j
  · rw [← F.map_comp, ← F.map_id]
    let P : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 (TopCat.of Y)) := e.right_inv.some
    exact P.congr_homologyMap_singularChainComplexFunctor coeff j
#print axioms absoluteSupportEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
