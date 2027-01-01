import KnotHolonomy.ContractRevision20261029.ActualWeakAxisScalarCurvature
import KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! Actual finite rectangle Stokes for the original weak connection and the
SAME physical actualNormalCurvature. The reference curvature is retained.
Only the original geometry, solution, and noncentral parameter range enter.
Local C0 representatives, the weak derivative, and finite boundary integrals
are all derived in the preceding proved chain. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
open KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential
open KnotHolonomy.ContractRevision20261029.ActualWeakAxisScalarCurvature
open KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal

def axisPairSplit : Model 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem axisPairSplit_apply (x : Model 2) : axisPairSplit x = (x 0,x 1) := rfl

theorem axisPairSplit_measurePreserving :
    MeasurePreserving axisPairSplit (volume : Measure (Model 2)) volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem axisPairSplit_basis_zero :
    axisPairSplit (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (1,0) := by
  rw [axisPairSplit_apply]
  simp [EuclideanSpace.basisFun_apply]

theorem axisPairSplit_basis_one :
    axisPairSplit (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0,1) := by
  rw [axisPairSplit_apply]
  simp [EuclideanSpace.basisFun_apply]

private theorem axisPairSplit_test_fderiv
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Model 2) (v : Model 2) :
    fderiv ℝ (fun x => φ (axisPairSplit x)) x v =
      fderiv ℝ φ (axisPairSplit x) (axisPairSplit v) := by
  have h := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    axisPairSplit.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

/-- The same first diagonal curvature difference in the original ordered
tangential coordinates. This is a definition of the displayed physical
integrand, not an abstract replacement curvature. -/
def actualAxisRectangularCurvature
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (p : ℝ × ℝ) : ℝ :=
  firstImaginary (actualNormalCurvature S hS u s (axisCoordinates (axisPairSplit.symm p))
    ![EuclideanSpace.basisFun (Fin 4) ℝ 0,EuclideanSpace.basisFun (Fin 4) ℝ 1]) -
  firstImaginary (recoveredCoverTensor (referenceCoverCoefficients S hS s)
    (axisCoordinates (axisPairSplit.symm p))
    ![EuclideanSpace.basisFun (Fin 4) ℝ 0,EuclideanSpace.basisFun (Fin 4) ℝ 1])

/-- Every finite rectangle contained in the actual axis chart satisfies
Stokes for the SAME weak solution. Boundary coefficients are the uniquely
derived continuous representatives of its canonical zero jet. -/
theorem actualWeakAxis_rectangle_stokes
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (x₀ x₁ y₀ y₁ : ℝ)
    (hrect : ∀ p ∈ uIcc x₀ x₁ ×ˢ uIcc y₀ y₁,
      axisCoordinates (axisPairSplit.symm p) ∈
        uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ y in y₀..y₁, ∫ x in x₀..x₁, actualAxisRectangularCurvature S hS s u (x,y)) =
      (∫ y in y₀..y₁,
        actualAxisWeakScalarConnection S hS s u.val 1 (axisPairSplit.symm (x₁,y)) -
        actualAxisWeakScalarConnection S hS s u.val 1 (axisPairSplit.symm (x₀,y))) -
      (∫ x in x₀..x₁,
        actualAxisWeakScalarConnection S hS s u.val 0 (axisPairSplit.symm (x,y₁)) -
        actualAxisWeakScalarConnection S hS s u.val 0 (axisPairSplit.symm (x,y₀))) := by
  let U := uniformizingSource S.completion nu (S.atlas.charts s).chart
  let V : Set (ℝ × ℝ) := (fun p => axisCoordinates (axisPairSplit.symm p)) ⁻¹' U
  let A (i : Fin 2) : ℝ × ℝ → ℝ := fun p =>
    actualAxisWeakScalarConnection S hS s u.val i (axisPairSplit.symm p)
  let C : ℝ × ℝ → ℝ := actualAxisRectangularCurvature S hS s u
  have haxis : Continuous axisCoordinates := by unfold axisCoordinates; fun_prop
  have hcoord : Continuous (fun p => axisCoordinates (axisPairSplit.symm p)) :=
    haxis.comp axisPairSplit.symm.continuous
  have hV : IsOpen V :=
    (uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).preimage hcoord
  have hA (i : Fin 2) : ContinuousOn (A i) V :=
    (firstImaginary.continuous.comp_continuousOn
      ((actualConnectionCoverContinuousTensor_continuousOn S hS s u.val).eval_const
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i)))).comp
          hcoord.continuousOn (fun _ hp => hp)
  have hC : ContinuousOn C V := by
    have hcc := (firstImaginary.continuous.comp_continuousOn
      (actualConnectionContinuousCurlVector_continuousOn S hS s u
        (Fin.castAdd 2 (0 : Fin 2)) (Fin.castAdd 2 (1 : Fin 2)))).comp
          hcoord.continuousOn (fun _ hp => hp)
    apply hcc.congr
    intro p hp
    exact (actualConnectionContinuousCurlVector_axis_first S hS h0 hhalf s u 0 1
      (axisPairSplit.symm p) hp).symm
  have hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ p : ℝ × ℝ, C p * φ p + A 1 p * fderiv ℝ φ p (1,0) -
        A 0 p * fderiv ℝ φ p (0,1)) = 0 := by
    intro φ hφ hφc hφV
    let ψ : Model 2 → ℝ := fun x => φ (axisPairSplit x)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp axisPairSplit.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph axisPairSplit.toHomeomorph
    have hψU : ∀ x ∈ tsupport ψ, axisCoordinates x ∈ U := by
      intro x hx
      have hv := hφV (tsupport_comp_subset_preimage φ axisPairSplit.continuous hx)
      simpa only [V, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hv
    have h := actualWeakAxisScalarCurvature_test_identity S hS h0 hhalf s u 0 1 ψ hψ hψc hψU
    rw [← axisPairSplit_measurePreserving.integral_comp
      axisPairSplit.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    convert! h using 1
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A,C,actualAxisRectangularCurvature]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [axisPairSplit_test_fderiv φ hφ x (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      axisPairSplit_test_fderiv φ hφ x (EuclideanSpace.basisFun (Fin 2) ℝ 1),
      axisPairSplit_basis_zero, axisPairSplit_basis_one]
    rfl
  exact rectangle_stokes_of_local_continuous_weak_curl V hV (A 0) (A 1) C
    (hA 0) (hA 1) hC hweak x₀ x₁ y₀ y₁ hrect

#print axioms axisPairSplit_measurePreserving
#print axioms actualWeakAxis_rectangle_stokes

end KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes
end
