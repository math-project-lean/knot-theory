import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart

universe u

section NegativeDerivative

variable {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Preconditioning by the unperturbed inverse reduces the negative derivative
to an endomorphism within one half of the identity. -/
private theorem negativeDerivative_bijective [CompleteSpace X]
    (N : X ≃L[ℝ] Y) (Q D : X →L[ℝ] Y)
    (hD : D = -N.toContinuousLinearMap + Q)
    (hsmall : ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 / 2) :
    Function.Bijective D := by
  let K : X →L[ℝ] X := N.symm.toContinuousLinearMap.comp Q
  have hK : ‖K‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans hsmall
  have hunit : IsUnit (1 - K) :=
    isUnit_one_sub_of_norm_lt_one
      (hK.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hbij : Function.Bijective (1 - K : X →L[ℝ] X) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hpreconditioned (x : X) : (1 - K : X →L[ℝ] X) x = N.symm (-D x) := by
    change x - N.symm (Q x) = N.symm (-D x)
    rw [hD]
    change x - N.symm (Q x) = N.symm (-(-N x + Q x))
    have hsign : -(-N x + Q x) = N x - Q x := by abel
    rw [hsign, map_sub, N.symm_apply_apply]
  constructor
  · intro x y hxy
    apply hbij.injective
    rw [hpreconditioned, hpreconditioned, hxy]
  · intro y
    obtain ⟨x, hx⟩ := hbij.surjective (N.symm (-y))
    rw [hpreconditioned] at hx
    have hneg : -D x = -y := N.symm.injective hx
    exact ⟨x, neg_injective hneg⟩

/-- Absorb the perturbation on the unperturbed side. The estimate is stated
on every input, so it also applies to the inverse evaluated on every output. -/
private theorem negativeDerivative_bound
    (N : X ≃L[ℝ] Y) (Q D : X →L[ℝ] Y)
    (hD : D = -N.toContinuousLinearMap + Q)
    (hsmall : ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 / 2)
    (x : X) :
    ‖x‖ ≤ 2 * ‖N.symm.toContinuousLinearMap‖ * ‖D x‖ := by
  have hprincipal : N x = Q x - D x := by
    rw [hD]
    change N x = Q x - (-N x + Q x)
    abel
  have hperturbation :
      ‖N.symm.toContinuousLinearMap‖ * ‖Q x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    calc
      ‖N.symm.toContinuousLinearMap‖ * ‖Q x‖ ≤
          ‖N.symm.toContinuousLinearMap‖ * (‖Q‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (Q.le_opNorm x) (norm_nonneg _)
      _ = (‖N.symm.toContinuousLinearMap‖ * ‖Q‖) * ‖x‖ :=
        (mul_assoc _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  have hfirst :
      ‖x‖ ≤ ‖N.symm.toContinuousLinearMap‖ * ‖D x‖ + (1 / 2 : ℝ) * ‖x‖ := by
    calc
      ‖x‖ = ‖N.symm (Q x - D x)‖ := by
        rw [← hprincipal, N.symm_apply_apply]
      _ ≤ ‖N.symm.toContinuousLinearMap‖ * ‖Q x - D x‖ :=
        N.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖N.symm.toContinuousLinearMap‖ * (‖Q x‖ + ‖D x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ = ‖N.symm.toContinuousLinearMap‖ * ‖D x‖ +
          ‖N.symm.toContinuousLinearMap‖ * ‖Q x‖ := by ring
      _ ≤ _ := add_le_add (le_refl _) hperturbation
  linarith only [hfirst]

/-- The bounded inverse obtained from bijectivity uses the same derivative
as the pointwise estimate. -/
private theorem negativeDerivative_invertible [CompleteSpace X] [CompleteSpace Y]
    (N : X ≃L[ℝ] Y) (Q D : X →L[ℝ] Y)
    (hD : D = -N.toContinuousLinearMap + Q)
    (hsmall : ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 / 2) :
    D.IsInvertible ∧ ‖D.inverse‖ ≤ 2 * ‖N.symm.toContinuousLinearMap‖ ∧
      (∀ x, ‖x‖ ≤ 2 * ‖N.symm.toContinuousLinearMap‖ * ‖D x‖) := by
  have hbij := negativeDerivative_bijective N Q D hD hsmall
  let e := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)
  have hinvertible : D.IsInvertible :=
    ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hpoint := negativeDerivative_bound N Q D hD hsmall
  refine ⟨hinvertible, ?_, hpoint⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have hright : D (D.inverse y) = y :=
    (hinvertible.inverse_apply_eq.mp rfl).symm
  simpa only [hright] using hpoint (D.inverse y)

end NegativeDerivative

section Correction

variable {Z X Y : Type u}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- With its value fixed at the centre, the branch gains at most one
additional unit in the linear cost from the first-order remainder. -/
private theorem eventually_branch_cost
    (a : Z) (ψ : Z → X) (F : Z →L[ℝ] X) (c : ℝ)
    (hzero : ψ a = 0) (hderiv : HasStrictFDerivAt ψ F a) (hF : ‖F‖ ≤ c) :
    ∀ᶠ z in 𝓝 a, ‖ψ z‖ ≤ (c + 1) * ‖z - a‖ := by
  filter_upwards [hderiv.hasFDerivAt.isLittleO.bound (zero_lt_one : (0 : ℝ) < 1)]
    with z hz
  have hremainder : ‖ψ z - F (z - a)‖ ≤ 1 * ‖z - a‖ := by
    simpa only [hzero, sub_zero] using hz
  have htangent : ‖F (z - a)‖ ≤ c * ‖z - a‖ :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  calc
    ‖ψ z‖ = ‖(ψ z - F (z - a)) + F (z - a)‖ := by rw [sub_add_cancel]
    _ ≤ ‖ψ z - F (z - a)‖ + ‖F (z - a)‖ := norm_add_le _ _
    _ ≤ 1 * ‖z - a‖ + c * ‖z - a‖ := add_le_add hremainder htangent
    _ = (c + 1) * ‖z - a‖ := by ring

/-- Use the implicit map at the actual derivative, with both the solution
identity and its uniqueness kept on their respective neighborhood filters. -/
private theorem implicit_branch_of_inverse_bound
    [CompleteSpace Z] [CompleteSpace X] [CompleteSpace Y]
    (a : Z) (P : Z × X → Y) (hzero : P (a, 0) = 0)
    (hsmooth : ContDiffAt ℝ 1 P (a, 0))
    (κ : ℝ) :
    let L := (fderiv ℝ P (a, 0)).comp (ContinuousLinearMap.inl ℝ Z X)
    let D := (fderiv ℝ P (a, 0)).comp (ContinuousLinearMap.inr ℝ Z X)
    D.IsInvertible → ‖D.inverse‖ ≤ κ →
    ∃ ψ : Z → X, ψ a = 0 ∧ ContDiffAt ℝ 1 ψ a ∧
      HasStrictFDerivAt ψ (-(D.inverse.comp L)) a ∧
      (∀ᶠ z in 𝓝 a, P (z, ψ z) = 0 ∧
        ‖ψ z‖ ≤ (κ * ‖L‖ + 1) * ‖z - a‖) ∧
      ∀ᶠ q in 𝓝 (a, (0 : X)), P q = 0 ↔ ψ q.1 = q.2 := by
  intro L D hD hκ
  let ψ := hsmooth.implicitFunction (by simp) hD
  have hψzero : ψ a = 0 :=
    hsmooth.implicitFunction_apply_self (by simp) hD
  have hψsmooth : ContDiffAt ℝ 1 ψ a :=
    hsmooth.contDiffAt_implicitFunction (by simp) hD
  have hψderiv : HasStrictFDerivAt ψ (-(D.inverse.comp L)) a :=
    hsmooth.hasStrictFDerivAt_implicitFunction (by simp) hD
  have hnorm : ‖-(D.inverse.comp L)‖ ≤ κ * ‖L‖ := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hκ (norm_nonneg L))
  have hcost := eventually_branch_cost a ψ (-(D.inverse.comp L))
    (κ * ‖L‖) hψzero hψderiv hnorm
  have hsolve : ∀ᶠ z in 𝓝 a, P (z, ψ z) = 0 := by
    filter_upwards [hsmooth.eventually_apply_implicitFunction (by simp) hD]
      with z hz
    exact hz.trans hzero
  refine ⟨ψ, hψzero, hψsmooth, hψderiv, hsolve.and hcost, ?_⟩
  filter_upwards [hsmooth.eventually_apply_eq_iff_implicitFunction (by simp) hD]
    with q hq
  simpa only [hzero, eq_comm] using hq

end Correction

theorem the_negative_neumann_principal_part_has_a_unique_quantitative_nonlinear_correction :
  ∀ (Z X Y : Type u)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (N : X ≃L[ℝ] Y) (Q : X →L[ℝ] Y)
      (a : Z) (P : Z × X → Y),
    P (a, 0) = 0 → ContDiffAt ℝ 1 P (a, 0) →
    let L := (fderiv ℝ P (a, 0)).comp (ContinuousLinearMap.inl ℝ Z X)
    let D := (fderiv ℝ P (a, 0)).comp (ContinuousLinearMap.inr ℝ Z X)
    D = -N.toContinuousLinearMap + Q →
    ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 / 2 →
    D.IsInvertible ∧ ‖D.inverse‖ ≤ 2 * ‖N.symm.toContinuousLinearMap‖ ∧
    (∀ x, ‖x‖ ≤ 2 * ‖N.symm.toContinuousLinearMap‖ * ‖D x‖) ∧
    ∃ ψ : Z → X, ψ a = 0 ∧ ContDiffAt ℝ 1 ψ a ∧
      HasStrictFDerivAt ψ (-(D.inverse.comp L)) a ∧
      (∀ᶠ z in 𝓝 a, P (z, ψ z) = 0 ∧
        ‖ψ z‖ ≤ (2 * ‖N.symm.toContinuousLinearMap‖ * ‖L‖ + 1) * ‖z - a‖) ∧
      ∀ᶠ q in 𝓝 (a, (0 : X)), P q = 0 ↔ ψ q.1 = q.2 := by
  intro Z X Y _ _ _ _ _ _ _ _ _ N Q a P hzero hsmooth L D hD hsmall
  obtain ⟨hinvertible, hinverse, hpoint⟩ :=
    negativeDerivative_invertible N Q D hD hsmall
  refine ⟨hinvertible, hinverse, hpoint, ?_⟩
  exact implicit_branch_of_inverse_bound a P hzero hsmooth
    (2 * ‖N.symm.toContinuousLinearMap‖) hinvertible hinverse

end KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart
