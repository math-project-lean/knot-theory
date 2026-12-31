import KnotHolonomy.ProofExecution20261018.Task0302ActualTenSourceCalibration
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation
import KnotHolonomy.ProofContracts20261013.ClassicalGauss

/-!
UNCOMPILED future numeric10 compound candidate for the same original 03.02.
The original plane-swap sign proof is defined here and consumed directly below.
The source calibration theorem is called on its own SAME U and M.
Neither the prerequisite calibration nor this candidate is assumed adopted.
No current numerical value or whole Contract completion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ContinuousMap Module Set
open scoped Topology InnerProductSpace
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (E3)
open DifferentialGeometry.Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment

local notation "P" => NorthEquatorPlaneZ
local notation "b" => northEquatorOrthonormalBasisZ.toBasis

/-- The literal exchange of the two real coordinates; no generator is chosen. -/
private def coordinateSwap : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' r x := by
    funext i
    fin_cases i <;> rfl

/-- An actual continuous linear equivalence of the original north plane. -/
def planeSwap : P ≃L[ℝ] P :=
  ((b).equivFun.trans (coordinateSwap.trans (b).equivFun.symm)).toContinuousLinearEquiv

private theorem planeSwap_equivFun (v : P) :
    (b).equivFun (planeSwap v) = coordinateSwap ((b).equivFun v) := by
  change (b).equivFun ((b).equivFun.symm (coordinateSwap ((b).equivFun v))) = _
  exact (b).equivFun.apply_symm_apply _

private theorem basis_eq_original (i : Fin 2) :
    b i = northEquatorVectorZ i :=
  northEquatorOrthonormalBasisZ_apply i

private theorem planeSwap_basis_zero : planeSwap (b 0) = b 1 := by
  apply (b).equivFun.injective
  rw [planeSwap_equivFun]
  funext i
  fin_cases i
  · change (b).equivFun (b 0) 1 = (b).equivFun (b 1) 0
    simp only [Basis.equivFun_self,
      if_neg (show (0 : Fin 2) ≠ 1 by decide),
      if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  · change (b).equivFun (b 0) 0 = (b).equivFun (b 1) 1
    simp only [Basis.equivFun_self, if_pos rfl]

private theorem planeSwap_basis_one : planeSwap (b 1) = b 0 := by
  apply (b).equivFun.injective
  rw [planeSwap_equivFun]
  funext i
  fin_cases i
  · change (b).equivFun (b 1) 1 = (b).equivFun (b 0) 0
    simp only [Basis.equivFun_self, if_pos rfl]
  · change (b).equivFun (b 1) 0 = (b).equivFun (b 0) 1
    simp only [Basis.equivFun_self,
      if_neg (show (0 : Fin 2) ≠ 1 by decide),
      if_neg (show (1 : Fin 2) ≠ 0 by decide)]

/-- The rank is calculated from the original explicit ordered plane basis. -/
theorem northEquatorPlane_finrank : Module.finrank ℝ P = 2 := by
  simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b)

/-- This is precisely x e0 + y e1 ↦ y e0 + x e1 in the original plane. -/
theorem planeSwap_on_original_basis (x y : ℝ) :
    planeSwap (x • northEquatorVectorZ 0 + y • northEquatorVectorZ 1) =
      y • northEquatorVectorZ 0 + x • northEquatorVectorZ 1 := by
  have h0 : planeSwap (northEquatorVectorZ 0) = northEquatorVectorZ 1 := by
    simpa only [basis_eq_original] using planeSwap_basis_zero
  have h1 : planeSwap (northEquatorVectorZ 1) = northEquatorVectorZ 0 := by
    simpa only [basis_eq_original] using planeSwap_basis_one
  simp only [map_add, map_smul, h0, h1]
  exact add_comm _ _

/-- Pointwise identity with the literal original ambient coordinate swap. -/
theorem planeSwap_apply (v : P) :
    planeSwap v = (v : E3) 1 • northEquatorVectorZ 0 +
      (v : E3) 0 • northEquatorVectorZ 1 := by
  calc
    planeSwap v = planeSwap ((v : E3) 0 • northEquatorVectorZ 0 +
        (v : E3) 1 • northEquatorVectorZ 1) :=
      congrArg (fun w : P => planeSwap w) (northEquatorVectorZ_decomposition v)
    _ = _ := planeSwap_on_original_basis _ _

/-- The actual matrix in the original e0/e1 basis is the exchange matrix. -/
theorem planeSwap_matrix :
    LinearMap.toMatrix b b planeSwap.toLinearMap = !![0, 1; 1, 0] := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (b).equivFun (planeSwap (b j)) i = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [planeSwap_equivFun]
  fin_cases i <;> fin_cases j
  · change (b).equivFun (b 0) 1 = 0
    simp only [Basis.equivFun_self, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
  · change (b).equivFun (b 1) 1 = 1
    simp only [Basis.equivFun_self, if_pos rfl, ite_true]
  · change (b).equivFun (b 0) 0 = 1
    simp only [Basis.equivFun_self, if_pos rfl, ite_true]
  · change (b).equivFun (b 1) 0 = 0
    simp only [Basis.equivFun_self, if_neg (show (1 : Fin 2) ≠ 0 by decide)]

/-- The determinant is proved from that exact original-basis matrix. -/
theorem planeSwap_det : LinearMap.det planeSwap.toLinearMap = (-1 : ℝ) := by
  rw [← LinearMap.det_toMatrix b planeSwap.toLinearMap, planeSwap_matrix]
  simp only [Matrix.det_fin_two_of, zero_mul, one_mul, zero_sub]

/-- The original punctured-plane pair map is supplied by the actual equivalence. -/
theorem planeSwap_mapsTo :
    MapsTo planeSwap ({0}ᶜ : Set P) ({0}ᶜ : Set P) := by
  intro x hx h
  exact hx (planeSwap.injective (h.trans (map_zero planeSwap).symm))

/-- The H2 sign uses the existing original relative-homology determinant theorem. -/
theorem planeSwap_relativeMap_eq_neg_id :
    integralRelativeHomologyMap 2 (toContinuousMap planeSwap) planeSwap_mapsTo =
      -(LinearMap.id : integralRelativeHomology 2 ({0}ᶜ : Set P) →ₗ[ℤ]
        integralRelativeHomology 2 ({0}ᶜ : Set P)) := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign planeSwap
  rw [northEquatorPlane_finrank, planeSwap_det] at h
  simpa only [sign_neg (show (-1 : ℝ) < 0 by norm_num),
    SignType.coe_neg_one, neg_one_smul] using h

/-- Evaluation uses the independently fixed ORIGINAL positive local class. -/
theorem planeSwap_positive :
    integralRelativeHomologyMap 2 (toContinuousMap planeSwap) planeSwap_mapsTo
      northPlanePositiveLocalZ = -northPlanePositiveLocalZ := by
  simpa only [LinearMap.neg_apply, LinearMap.id_apply] using
    (LinearMap.congr_fun planeSwap_relativeMap_eq_neg_id northPlanePositiveLocalZ)

end KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment

open Set Function Topology CategoryTheory ContinuousMap
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine OffDiagonalTenShear
open ActualTenSourceCalibration ActualSwapSignFragment
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap (Torus LoopCircle)

variable (m : ℕ) (hm : 0 < m)

/-- Candidate: the original coefficient-one ordered actual (1,0) Gauss class
has literal original equator coordinate -1. No calibration/sign supplier is added. -/
theorem actualGauss2EquatorCoordinateZ_one_zero_eq_neg_one :
    actualGauss2EquatorCoordinateZ m hm 1 0 = (-1 : ℤ) := by
  obtain ⟨δ, hδ, hcal⟩ := exists_actual_positive_source_calibration m hm
  have hsmall := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  let ε : ℝ := min (PortCoordinate.smallGaussSize m hm) δ / 2
  have hmin : 0 < min (PortCoordinate.smallGaussSize m hm) δ :=
    lt_min hsmall.1.1 hδ
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hεsmall : ε < PortCoordinate.smallGaussSize m hm := by
    have hle := min_le_left (PortCoordinate.smallGaussSize m hm) δ
    dsimp [ε]
    linarith
  have hεδ : ε < δ := by
    have hle := min_le_right (PortCoordinate.smallGaussSize m hm) δ
    dsimp [ε]
    linarith
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hε0, hεsmall.trans hsmall.1.2⟩
  have hεle : ε ≤ 1 := hεsmall.le.trans hsmall.2
  let f := offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
  obtain ⟨S, V, hS, hV, rstar, hrstar, hroot, hnorth,
      U, hUopen, hUcenter, hUclock, hSouth,
      F₀, Fswap, hF₀, hFswap, K, hK, hf, hs, hHomotopic, hH₂,
      hJopen, e, he, a, ha, hea, heA, heA', L, hL,
      FQ, hFQ, hQ, M, hM, hglobal, hsquare,
      Fplus, hFplus, hplus, hpositive⟩ := hcal ε hε hεle hεδ
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let Tpuncture : Set KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Torus :=
    {(((S 0 : ℝ) : KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.LoopCircle), ((V rstar : ℝ) : KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.LoopCircle))}ᶜ
  let c := integralAbsoluteToRelative 2 Tpuncture torus2ClassZ
  have hFswap_comp : Fswap =
      (toContinuousMap planeSwap).comp Fplus := by
    apply ContinuousMap.ext
    intro q
    change Fswap q = planeSwap (Fplus q)
    rw [hFswap q, hFplus q]
    exact (planeSwap_on_original_basis (q.val.1 - S 0) (q.val.2 - V rstar)).symm
  have hswapMap : integralRelativeHomologyMap 2 Fswap hs =
      (integralRelativeHomologyMap 2 (toContinuousMap planeSwap) planeSwap_mapsTo).comp
        (integralRelativeHomologyMap 2 Fplus hplus) := by
    simpa only [hFswap_comp] using
      (integralRelativeHomologyMap_comp 2 Fplus
        (toContinuousMap planeSwap) hplus planeSwap_mapsTo)
  have hswap_class : integralRelativeHomologyMap 2 Fswap hs (M.symm c) =
      -northPlanePositiveLocalZ := by
    rw [hswapMap, LinearMap.comp_apply]
    have hp : integralRelativeHomologyMap 2 Fplus hplus (M.symm c) =
        northPlanePositiveLocalZ := hpositive
    rw [hp]
    exact planeSwap_positive
  have hlocal : sphereNorthLocalToPlaneZ
      (integralRelativeHomologyMap 2 f hglobal c) = -northPlanePositiveLocalZ := by
    have h := LinearMap.congr_fun hsquare (M.symm c)
    change sphereNorthLocalToPlaneZ
      (integralRelativeHomologyMap 2 f hglobal (M (M.symm c))) =
        integralRelativeHomologyMap 2 Fswap hs (M.symm c) at h
    rw [M.apply_symm_apply] at h
    exact h.trans hswap_class
  have hnat : integralAbsoluteToRelative 2 NorthComplementZ (mappedTorus2ClassZ f) =
      integralRelativeHomologyMap 2 f hglobal c := by
    rw [← torus2ClassZ_naturality f]
    exact LinearMap.congr_fun (integralAbsoluteToRelative_natural 2 f hglobal) torus2ClassZ
  have hactual : actualGauss2ClassZ m hm 1 0 = mappedTorus2ClassZ f :=
    actualGaussClass_eq_portTwoShearRemoved m hm ε hε hεle
  rw [actualGauss2EquatorCoordinateZ_eq_local_pushforward m hm 1 0,
    ← actualGauss2ClassZ_eq_pushforward m hm 1 0, hactual, hnat, hlocal]
  simp only [map_neg, northPlaneLocalCoordinatesZ_positive]

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue

/-- Future uncompiled consumer of the literal original ActualGauss10Goal alias. -/
theorem actualGauss10_goal :
    KnotHolonomy.ProofContracts20261013.Classical.ActualGauss10Goal := by
  intro m hm _
  exact actualGauss2EquatorCoordinateZ_one_zero_eq_neg_one m hm

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.northEquatorPlane_finrank
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_on_original_basis
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_apply
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_matrix
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_det
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_mapsTo
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_relativeMap_eq_neg_id
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_positive
#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss2EquatorCoordinateZ_one_zero_eq_neg_one
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.northEquatorPlane_finrank
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_on_original_basis
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_apply
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_matrix
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_det
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_mapsTo
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_relativeMap_eq_neg_id
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_positive
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss2EquatorCoordinateZ_one_zero_eq_neg_one
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_det
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_relativeMap_eq_neg_id
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualSwapSignFragment.planeSwap_positive
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss2EquatorCoordinateZ_one_zero_eq_neg_one

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss10_goal
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss10_goal
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenNumericValue.actualGauss10_goal
