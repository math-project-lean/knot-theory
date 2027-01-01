import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeMatrix
import KnotHolonomy.ContractRevision20261020.NativeBesselMatrixPerturbation

/-! Genuine small, smooth, compact extensions of the defect of the
original fixed-chart Hodge matrix. The size is selected before any
distribution is supplied, and derivative bounds follow from the same
compact extension rather than from an assumed operator estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeFourierRegularity

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

theorem nativeFrozenHodgeCutoff_exists
    (a : ASDGeometry.Complement G) (z₀ : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : U ⊆ (extChartAt (𝓡 4) a).target) (hz₀ : z₀ ∈ U)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Q : Set (Model 4)) (psi : Model 4 → ℝ) (D : ℝ),
      IsOpen Q ∧ z₀ ∈ Q ∧ Q ⊆ U ∧
      ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧
      (∀ z ∈ Q, psi z = 1) ∧ (∀ z, psi z ∈ Icc 0 1) ∧ 0 ≤ D ∧
      (∀ i j, ContDiff ℝ ∞
        (fun z => psi z * nativeFrozenHodgeDefectMatrix G g a z₀ z i j)) ∧
      (∀ i j, HasCompactSupport
        (fun z => psi z * nativeFrozenHodgeDefectMatrix G g a z₀ z i j)) ∧
      (∀ i j z, ‖psi z * nativeFrozenHodgeDefectMatrix G g a z₀ z i j‖ ≤ eta) ∧
      (∀ i j z, ‖fderiv ℝ
        (fun y => psi y * nativeFrozenHodgeDefectMatrix G g a z₀ y i j) z‖ ≤ D) := by
  let f : (Fin 6 × Fin 6) → Model 4 → ℝ :=
    fun ij z => nativeFrozenHodgeDefectMatrix G g a z₀ z ij.1 ij.2
  have hf (ij : Fin 6 × Fin 6) : ContDiffOn ℝ ∞ (f ij) U :=
    (nativeFrozenHodgeDefectMatrix_contDiffOn G g a z₀ ij.1 ij.2).mono hUchart
  have hzero (ij : Fin 6 × Fin 6) : f ij z₀ = 0 := by
    simp only [f,nativeFrozenHodgeDefectMatrix_self,Matrix.zero_apply]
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

/-- A positive amplitude always exists for BOTH actual H⁰ and H¹
Neumann bounds, regardless of the finite frozen symbol constant. -/
theorem nativeFrozenMatrix_smallAmplitude_exists
    {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ eta : ℝ, 0 < eta ∧
      nativeBesselMatrixSize ι κ*K*eta < 1 ∧
      nativeBesselMatrixSize ι κ*K*nativeBesselMultiplierAmplitudeConstant δ*eta < 1 := by
  let N := nativeBesselMatrixSize ι κ*K
  let A := nativeBesselMultiplierAmplitudeConstant δ
  have hN : 0 ≤ N := mul_nonneg nativeBesselMatrixSize_nonneg hK
  have hA : 0 ≤ A := nativeBesselMultiplierAmplitudeConstant_nonneg
  have hden : 0 < 1+N+N*A := by positivity
  refine ⟨(1+N+N*A)⁻¹,inv_pos.mpr hden,?_,?_⟩
  · change N*(1+N+N*A)⁻¹ < 1
    rw [← div_eq_mul_inv,div_lt_iff₀ hden,one_mul]
    nlinarith [mul_nonneg hN hA]
  · change (N*A)*(1+N+N*A)⁻¹ < 1
    rw [← div_eq_mul_inv,div_lt_iff₀ hden,one_mul]
    linarith

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
