import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgePhysicalEquation
import KnotHolonomy.ContractRevision20261020.NativeNormalFrozenHodgeMatrix

/-! Actual full normal-cover specialization; all geometry is derived from the unchanged original setup. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
  ENNReal SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates
open NativeNormalCoverMetricGram NativeNormalCoverHodge NativeNormalCoverSignedDensity
open NativeNormalFullCoverOrientation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (setup : ASDSetup.Raw.{u} d nu omega) (hsetup : setup.GeometryConditions)

def nativeNormalFrozenLocalizedCoefficient (s : Completion.Surface d) (z₀ : Model 4)
    (c : Model 4 → Fin 6 → ℝ) (chi : Model 4 → ℝ) (k : Fin 6) (z : Model 4) : ℝ :=
  chi z*nativeCoefficientMatrixAction
    (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀)) (c z) k

/-- The a.e. defect identity is derived from the SAME original Hodge
matrix and SAME localized coefficient function. Only the cutoff's support
and its outer extension's equality to one on that support are used. -/
theorem nativeNormalFrozenHodge_localized_pointwise_equation
    (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart)
    (U Q : Set (Model 4)) (hQU : Q ⊆ U)
    (c : Model 4 → Fin 6 → ℝ)
    (hASD : ∀ᵐ z ∂volume, z ∈ U →
      c z + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient setup s z) (c z) = 0)
    (chi psi : Model 4 → ℝ) (hchi : tsupport chi ⊆ Q) (hpsi : ∀ z ∈ Q, psi z = 1) :
    let f := nativeNormalFrozenLocalizedCoefficient setup s z₀ c chi
    let sigma := actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀
    ∀ᵐ z ∂volume, ∀ r,
      f (nativeHodgeDefectHighIndex r) z + sigma*f (nativeHodgeDefectLowIndex r) z =
        ∑ j : Fin 6, (psi z*nativeNormalFrozenHodgeDefectMatrix setup s z₀ z
          (nativeHodgeDefectHighIndex r) j)*f j z := by
  dsimp only
  filter_upwards [hASD] with z hz
  intro r
  by_cases hzc : z ∈ tsupport chi
  · let v := nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix setup s z₀)) (c z)
    let sigma := actualNormalFullCoverOrientationSign setup.completion nu (setup.atlas.charts s).chart z₀
    have h := nativeNormalFrozenHodgeDefectMatrix_equation setup s z₀ z hz₀ (c z) (hz (hQU (hchi hzc)))
    have hr := congrFun h (nativeHodgeDefectHighIndex r)
    change v (nativeHodgeDefectHighIndex r) + sigma*
      nativeCoefficientMatrixAction nativeHodgePairMatrix v (nativeHodgeDefectHighIndex r) =
        ∑ j : Fin 6, nativeNormalFrozenHodgeDefectMatrix setup s z₀ z (nativeHodgeDefectHighIndex r) j*v j at hr
    rw [nativeHodgePairMatrix_high_low] at hr
    change chi z*v (nativeHodgeDefectHighIndex r) + sigma*(chi z*v (nativeHodgeDefectLowIndex r)) =
      ∑ j : Fin 6, (psi z*nativeNormalFrozenHodgeDefectMatrix setup s z₀ z
        (nativeHodgeDefectHighIndex r) j)*(chi z*v j)
    calc
      _ = chi z*(v (nativeHodgeDefectHighIndex r)+sigma*v (nativeHodgeDefectLowIndex r)) := by ring
      _ = chi z*(∑ j : Fin 6, nativeNormalFrozenHodgeDefectMatrix setup s z₀ z
        (nativeHodgeDefectHighIndex r) j*v j) := by rw [hr]
      _ = _ := by
        rw [hpsi z (hchi hzc),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  · simp only [nativeNormalFrozenLocalizedCoefficient,image_eq_zero_of_notMem_tsupport hzc,
      zero_mul,mul_zero,add_zero,Finset.sum_const_zero]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
