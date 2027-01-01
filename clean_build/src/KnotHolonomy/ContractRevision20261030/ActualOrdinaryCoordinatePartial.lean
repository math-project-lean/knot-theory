import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCoulombCoefficients

/-!
SOURCE_ONLY until matching full kernel-on receipts exist.

Only the two literal declarations consumed by the weak ordinary flux
step are extracted from the unbuilt classical jet-commutation draft.
Their original declaration names, defining formula and theorem header
are retained exactly. No derivative of a rough unknown is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombJetCommutation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def ordinaryCoordinatePartial (i : Fin 4) (f : Model 4 → ℝ) (z : Model 4) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem ordinaryCoordinatePartial_contDiffOn
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (ordinaryCoordinatePartial i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

#print axioms ordinaryCoordinatePartial_contDiffOn
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombJetCommutation
end
