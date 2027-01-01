import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeCutoffs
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

include hsetup in
theorem nativeNormalFrozenHodgeCutoff_exists
    (s : Completion.Surface d) (z₀ : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : U ⊆ ASDGeometry.uniformizingSource setup.completion nu (setup.atlas.charts s).chart) (hz₀ : z₀ ∈ U)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Q : Set (Model 4)) (psi : Model 4 → ℝ) (D : ℝ),
      IsOpen Q ∧ z₀ ∈ Q ∧ Q ⊆ U ∧
      ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧
      (∀ z ∈ Q, psi z = 1) ∧ (∀ z, psi z ∈ Icc 0 1) ∧ 0 ≤ D ∧
      (∀ i j, ContDiff ℝ ∞
        (fun z => psi z * nativeNormalFrozenHodgeDefectMatrix setup s z₀ z i j)) ∧
      (∀ i j, HasCompactSupport
        (fun z => psi z * nativeNormalFrozenHodgeDefectMatrix setup s z₀ z i j)) ∧
      (∀ i j z, ‖psi z * nativeNormalFrozenHodgeDefectMatrix setup s z₀ z i j‖ ≤ eta) ∧
      (∀ i j z, ‖fderiv ℝ
        (fun y => psi y * nativeNormalFrozenHodgeDefectMatrix setup s z₀ y i j) z‖ ≤ D) := by
  let f : (Fin 6 × Fin 6) → Model 4 → ℝ :=
    fun ij z => nativeNormalFrozenHodgeDefectMatrix setup s z₀ z ij.1 ij.2
  have hf (ij : Fin 6 × Fin 6) : ContDiffOn ℝ ∞ (f ij) U :=
    (nativeNormalFrozenHodgeDefectMatrix_contDiffOn setup hsetup s z₀ ij.1 ij.2).mono hUchart
  have hzero (ij : Fin 6 × Fin 6) : f ij z₀ = 0 := by
    simp only [f,nativeNormalFrozenHodgeDefectMatrix_self,Matrix.zero_apply]
  obtain ⟨Q,psi,hQ,hzQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hfC,hfc,hfbound,D,hD,hDbound⟩ :=
    nativeFrozenCoefficientCutoffs_exists U hU f hf z₀ hz₀ eta heta
  refine ⟨Q,psi,D,hQ,hzQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hD,?_,?_,?_,?_⟩
  · intro i j
    simpa only [hzero,sub_zero,f] using hfC (i,j)
  · intro i j
    simpa only [hzero,sub_zero,f] using hfc (i,j)
  · intro i j z
    simpa only [hzero,sub_zero,f] using hfbound (i,j) z
  · intro i j z
    simpa only [hzero,sub_zero,f] using hDbound (i,j) z


end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
