import HarmonicRows036
import TwinConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

theorem coeffs_elliptic (R : Plane → Frame4) (σ : ℝ) (hs : σ = 1 ∨ σ = -1)
    (y : Plane) : ellipticAt (coeffs R σ) y := by
  let A : Plane →L[ℝ] Plane := (R y).toContinuousLinearMap
  let B : Plane →L[ℝ] Plane := (R y).symm.toContinuousLinearMap
  have hab : A.comp B = ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.ext (R y).apply_symm_apply
  have hba : B.comp A = ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.ext (R y).symm_apply_apply
  have h₁ : A.adjoint.comp B.adjoint = ContinuousLinearMap.id ℝ Plane := by
    rw [← ContinuousLinearMap.adjoint_comp, hba, ContinuousLinearMap.adjoint_id]
  have h₂ : B.adjoint.comp A.adjoint = ContinuousLinearMap.id ℝ Plane := by
    rw [← ContinuousLinearMap.adjoint_comp, hab, ContinuousLinearMap.adjoint_id]
  let L : Frame4 := ContinuousLinearEquiv.equivOfInverse' A.adjoint B.adjoint h₁ h₂
  have hDouble : L.toContinuousLinearMap.adjoint = A :=
    ContinuousLinearMap.adjoint_adjoint A
  refine ⟨L, σ, hs, ?_⟩
  intro r j d
  unfold coeffs actualCoulombCoordinateCoefficient
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold ActualCoulombPerturbationKernel.actualCoulombDirections
    NativeFourierRegularity.nativeFrozenFrameDirections
  change actualCoulombRealCoefficient σ r j k * (R y) (unit k) d =
    actualCoulombRealCoefficient σ r j k *
      L.toContinuousLinearMap.adjoint ((EuclideanSpace.basisFun (Fin 4) ℝ) k) d
  rw [hDouble]
  simp only [unit, EuclideanSpace.basisFun_apply] <;> rfl

theorem coeffs_smooth {R : Plane → Frame4} {U : Set Plane}
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (σ : ℝ) (r j d : Fin 4) :
    ContDiffOn ℝ ∞ (coeffs R σ r j d) U := by
  let read : Plane →L[ℝ] ℝ := EuclideanSpace.proj d
  have hCoordinate (k : Fin 4) : ContDiffOn ℝ ∞ (fun z => (R z) (unit k) d) U :=
    read.contDiff.comp_contDiffOn (hR.clm_apply contDiffOn_const)
  unfold coeffs
  exact ContDiffOn.sum (fun k _ => contDiffOn_const.mul (hCoordinate k))

private theorem vectorAt_single (r : Fin 4) (c : Fin 3) :
    vectorAt r c = EuclideanSpace.single (pack (r, c)) (1 : ℝ) := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  obtain ⟨⟨i, a⟩, rfl⟩ := pack.surjective k
  change stack (Pi.single r (EuclideanSpace.single c (1 : ℝ))) (pack (i, a)) =
    (EuclideanSpace.single (pack (r, c)) (1 : ℝ)) (pack (i, a))
  rw [stack_read, Pi.single_apply]
  have hIndex : pack (i, a) = pack (r, c) ↔ i = r ∧ a = c := by
    rw [pack.injective.eq_iff, Prod.mk.injEq]
  simp only [EuclideanSpace.single_apply (pack (r, c)) (1 : ℝ) (pack (i, a)), hIndex]
  by_cases hir : i = r <;> simp [hir, EuclideanSpace.single_apply]

private theorem inner_vectorAt (v : Fibre) (r : Fin 4) (c : Fin 3) :
    inner ℝ v (vectorAt r c) = blockRead v r c := by
  rw [vectorAt_single]
  simp [blockRead, readCol_read, EuclideanSpace.inner_single_right]

private theorem block_spinLift (M : Plane →L[ℝ] Plane) (r : Fin 4)
    (c : Fin 3) (v : Fibre) :
    blockRead (spinLift M v) r c = ∑ j, planeMatrix M r j * blockRead v j c := by
  let read : RGB →L[ℝ] ℝ := EuclideanSpace.proj c
  change read (readCol r (spinLift M v)) = ∑ j, planeMatrix M r j * read (readCol j v)
  rw [readCol_spinLift]
  simp only [map_sum, map_smul, smul_eq_mul]

set_option maxHeartbeats 6000000 in
private theorem asd_coefficients (r j k : Fin 4) :
    planeMatrix (asdSpin k) r j = actualCoulombRealCoefficient 1 r j k ∧
      planeMatrix (asdSpin k) j r = actualCoulombRealCoefficient (-1) r j k := by
  rw [planeMatrix_asdSpin]
  fin_cases r <;> fin_cases j <;> fin_cases k <;>
    norm_num [P046.SymbolMatrix.asd, actualCoulombRealCoefficient, Pi.single_apply]

private def frameSpin (R : Plane → Frame4) (d : Fin 4) (z : Plane) : Plane →L[ℝ] Plane :=
  ∑ k, (R z) (unit k) d • asdSpin k

private theorem frame_spinLift (R : Plane → Frame4) (d : Fin 4) (z : Plane) :
    frameSymbol primary (frameMap R) d z = spinLift (frameSpin R d z) := by
  unfold frameSymbol primary frameMap frameSpin
  simp only [map_sum, map_smul] <;> rfl

private theorem frame_coefficients (R : Plane → Frame4) (r j d : Fin 4) (z : Plane) :
    planeMatrix (frameSpin R d z) r j = coeffs R 1 r j d z ∧
      planeMatrix (frameSpin R d z).adjoint r j = coeffs R (-1) r j d z := by
  rw [planeMatrix_adjoint, Matrix.transpose_apply]
  constructor
  · simp only [frameSpin, planeMatrix_sum, planeMatrix_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, coeffs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [(asd_coefficients r j k).1]
    exact mul_comm _ _
  · simp only [frameSpin, planeMatrix_sum, planeMatrix_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, coeffs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [(asd_coefficients r j k).2]
    exact mul_comm _ _

theorem block_primary (R : Plane → Frame4) (r : Fin 4) (c : Fin 3)
    (d : Fin 4) (z : Plane) (v : Fibre) :
    inner ℝ v (frameSymbol primary (frameMap R) d z (vectorAt r c)) =
      ∑ j, coeffs R (-1) r j d z * blockRead v j c := by
  rw [← ContinuousLinearMap.adjoint_inner_left, frame_spinLift, spinLift_adjoint,
    inner_vectorAt, block_spinLift]
  exact Finset.sum_congr rfl (fun j _ =>
    congrArg (fun a : ℝ => a * blockRead v j c) (frame_coefficients R r j d z).2)

theorem block_dual (R : Plane → Frame4) (r : Fin 4) (c : Fin 3)
    (d : Fin 4) (z : Plane) (v : Fibre) :
    inner ℝ v ((frameSymbol primary (frameMap R) d z).adjoint (vectorAt r c)) =
      ∑ j, coeffs R 1 r j d z * blockRead v j c := by
  rw [ContinuousLinearMap.adjoint_inner_right, frame_spinLift, inner_vectorAt, block_spinLift]
  exact Finset.sum_congr rfl (fun j _ =>
    congrArg (fun a : ℝ => a * blockRead v j c) (frame_coefficients R r j d z).1)

#print axioms coeffs_elliptic
#print axioms coeffs_smooth
#print axioms block_primary
#print axioms block_dual

end Knot036.Harmonic
end
