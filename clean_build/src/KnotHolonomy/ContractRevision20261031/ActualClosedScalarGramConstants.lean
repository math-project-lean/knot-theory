import KnotHolonomy.ContractRevision20261031.ActualAbelianRootCoefficient
import KnotHolonomy.ContractRevision20261031.ActualAbelianScalarGram
import KnotHolonomy.ContractRevision20261031.ActualBoundaryRootNorm
import KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalConstant

/-!
The original closed scalar equations supply the literal root norm constant
and the Gram constants with the SAME admitted diagonal gauge element.
The original boundary connection supplies every coefficient regularity
claim. Integrability needed to split the combined weak equation is derived
locally, and the resulting constant is transported back to the original
cone measure. No root-zero conclusion or axis comparison is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarGramConstants
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualClosedScalarEuclideanWeak ActualClosedScalarModelWeak ActualClosedScalarAeTransport
open ActualAbelianRootReadouts ActualAbelianRootCoefficient ActualBoundaryRootNorm
open ActualAbelianBoundaryGaugeDomain ActualAbelianScalarGram ActualClosedScalarDiagonalConstant

private theorem split_weak_sum (f g test : Model 3 → ℝ) (i : Fin 3)
    (hg : Integrable (fun x => test x * g x))
    (hsum : Integrable (fun x =>
      fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x + test x * g x) ∧
      (∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x + test x * g x) = 0) :
    (∫ x, g x * test x) =
      -(∫ x, f x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  have hd : Integrable (fun x => fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x) := by
    refine (hsum.1.sub hg).congr ?_
    filter_upwards with x
    exact add_sub_cancel_right _ _
  have hz := hsum.2
  rw [integral_add hd hg] at hz
  calc
    (∫ x, g x * test x) = ∫ x, test x * g x := by
      apply integral_congr_ae
      filter_upwards with x
      exact mul_comm _ _
    _ = -(∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x) := by
      linarith only [hz]
    _ = -(∫ x, f x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      exact mul_comm _ _

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
  (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
  (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)

include hS hAb heta

/-- Actual root equations, actual smooth coefficients and actual local L2
are supplied before the finite-order norm-constancy theorem is applied. -/
theorem actual_closedKernel_root_model_norm_constant :
    let L := ASDGeometry.endKnot (K := K) side
    let u := scalarModelReadout L z0 eta rootReal
    let v := scalarModelReadout L z0 eta rootImag
    ∃ r : ℝ, (fun x => u x ^ 2 + v x ^ 2) =ᵐ[volume.restrict (scalarModelOpen L z0)]
      (fun _ => r) := by
  let L := ASDGeometry.endKnot (K := K) side
  let U := scalarModelOpen L z0
  let u := scalarModelReadout L z0 eta rootReal
  let v := scalarModelReadout L z0 eta rootImag
  let a := scalarModelConnectionCoefficient L z0 (S.boundary side).val (S.boundary side).property.1
  have hU : IsOpen U := scalarModelOpen_isOpen L z0
  have hw := actual_closedKernel_root_model3_weak S hS hAb side z0 eta heta
  have ha : ∀ i, ContDiffOn ℝ ∞ (a i) U := actual_boundary_root_coefficient_contDiffOn S side z0
  have hwu : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, (2*a i x*v x)*test x) =
        -(∫ x, u x*fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
    intro i test ht hc hsub
    let g : Model 3 → ℝ := fun x => 2*a i x*v x
    have hgL2 : LocallyL2 U g :=
      (nativeLocalFourierSobolev_mul_contDiffOn hU
        (nativeLocalFourierSobolev_order_zero U v hw.2.1)
        (contDiffOn_const.mul (ha i))).1
    have hgtest := nativeLocalL2_testPairing_integrable U g hgL2 (tsupport test) hc hsub
      test ht.continuous.continuousOn (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    have hg : Integrable (fun x => test x*g x) :=
      hgtest.congr (Filter.Eventually.of_forall (fun x => mul_comm (g x) (test x)))
    exact split_weak_sum u g test i hg (hw.2.2 i test ht hc hsub).1
  have hwv : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, ((-2)*a i x*u x)*test x) =
        -(∫ x, v x*fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
    intro i test ht hc hsub
    let g : Model 3 → ℝ := fun x => -(2*a i x)*u x
    have hgL2 : LocallyL2 U g :=
      (nativeLocalFourierSobolev_mul_contDiffOn hU
        (nativeLocalFourierSobolev_order_zero U u hw.1)
        (contDiffOn_const.mul (ha i)).neg).1
    have hgtest := nativeLocalL2_testPairing_integrable U g hgL2 (tsupport test) hc hsub
      test ht.continuous.continuousOn (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    have hg : Integrable (fun x => test x*g x) :=
      hgtest.congr (Filter.Eventually.of_forall (fun x => mul_comm (g x) (test x)))
    have hsplit := split_weak_sum v g test i hg (hw.2.2 i test ht hc hsub).2
    simpa only [g, neg_mul] using hsplit
  exact local_unitary_root_normSquare_constant U hU (scalarModelOpen_isPreconnected L z0)
    u v a hw.1 hw.2.1 ha hwu hwv

/-- The literal original complex root norm is constant for the SAME
original physical cone measure, not just in a model coordinate chart. -/
theorem actual_closedKernel_root_norm_sq_ae_constant :
    ∃ r : ℝ, ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      ‖(eta p 0).snd‖ ^ 2 = r := by
  let L := ASDGeometry.endKnot (K := K) side
  let u := scalarModelReadout L z0 eta rootReal
  let v := scalarModelReadout L z0 eta rootImag
  obtain ⟨r, hr⟩ := actual_closedKernel_root_model_norm_constant S hS hAb side z0 eta heta
  have hreadout : (fun x : Model 3 => complementCoordinateExtension L z0
        (fun p => ‖(eta p 0).snd‖ ^ 2) (SphereChart.euclideanCoordinates.symm x)) =
      (fun x => u x ^ 2 + v x ^ 2) := by
    funext x
    by_cases hx : SphereChart.euclideanCoordinates.symm x ∈ complementCoordinateOpen L z0
    · let p := (complementCoordinateDiffeomorph L z0).symm
        ⟨SphereChart.euclideanCoordinates.symm x, hx⟩
      have hp : complementCoordinates L z0 p = SphereChart.euclideanCoordinates.symm x :=
        congrArg Subtype.val ((complementCoordinateDiffeomorph L z0).apply_symm_apply
          ⟨SphereChart.euclideanCoordinates.symm x, hx⟩)
      change complementCoordinateExtension L z0 (fun p => ‖(eta p 0).snd‖ ^ 2)
          (SphereChart.euclideanCoordinates.symm x) =
        (complementCoordinateExtension L z0 (fun p => inner ℝ (eta p 0) rootReal)
          (SphereChart.euclideanCoordinates.symm x)) ^ 2 +
        (complementCoordinateExtension L z0 (fun p => inner ℝ (eta p 0) rootImag)
          (SphereChart.euclideanCoordinates.symm x)) ^ 2
      rw [← hp, complementCoordinateExtension_apply, complementCoordinateExtension_apply,
        complementCoordinateExtension_apply]
      exact (scalar_root_norm_sq (eta p 0)).symm
    · simp only [u, v, scalarModelReadout, scalarCoordinateReadout,
        complementCoordinateExtension_zero L z0 _ hx, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  refine ⟨r, native_scalar_ae_constant_of_model3 L (nu : ℝ) z0
    (fun p => ‖(eta p 0).snd‖ ^ 2) r ?_⟩
  filter_upwards [hr] with x hx
  exact (congrFun hreadout x).trans hx

/-- The constants needed for the two actual cover lifts are all tied to
the same original eta and gamma. Root vanishing is still a later conclusion. -/
theorem actual_closedKernel_scalar_gram_constants :
    let L := ASDGeometry.endKnot (K := K) side
    let gamma := diagonalGaugeHilbert L (Nat.cast_pos.mpr hS.metric.1) z0 1
    ∃ c r : ℝ, ∀ᵐ p ∂patchedConeMeasure L (nu : ℝ),
      (eta p 0).fst = c ∧ ‖(eta p 0).snd‖ ^ 2 = r ∧ ‖eta p 0‖ ^ 2 = c ^ 2 + r ∧
      ‖gamma p 0‖ = 1 ∧ inner ℝ (eta p 0) (gamma p 0) = c ∧
      ‖eta p 0‖ ^ 2 * ‖gamma p 0‖ ^ 2 - (inner ℝ (eta p 0) (gamma p 0)) ^ 2 = r := by
  let L := ASDGeometry.endKnot (K := K) side
  obtain ⟨c, hc⟩ := actual_closedKernel_diagonal_ae_constant S hS hAb side z0 eta heta
  obtain ⟨r, hr⟩ := actual_closedKernel_root_norm_sq_ae_constant S hS hAb side z0 eta heta
  refine ⟨c, r, ?_⟩
  filter_upwards [hc, hr, actual_scalar_gauge_gram_ae L (Nat.cast_pos.mpr hS.metric.1) z0 eta]
    with p hcp hrp hgp
  refine ⟨hcp, hrp, ?_, hgp.1, hgp.2.1.trans hcp, hgp.2.2.trans hrp⟩
  rw [scalar_norm_sq, hcp, hrp]

#print axioms actual_closedKernel_root_model_norm_constant
#print axioms actual_closedKernel_root_norm_sq_ae_constant
#print axioms actual_closedKernel_scalar_gram_constants

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarGramConstants
end
