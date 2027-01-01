import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevDerivativeAdmission
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-! The literal Euclidean Hodge identity on scalar distributional two-form
coefficients, followed by an actual Fourier Sobolev derivative gain. This
is the constant principal part for the original fixed-chart ASD/Bianchi
system. No variable-metric estimate is claimed in this module. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv Laplacian BigOperators Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open LineDeriv

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Actual distributional mixed derivatives commute. The proof uses
their literal Fourier multipliers, whose scalar symbols commute. -/
theorem nativeDistribution_lineDeriv_comm
    (f : 𝓢'(Model n,W)) (u v : Model n) :
    ∂_{u} (∂_{v} f) = ∂_{v} (∂_{u} f) := by
  have hu : (fun x : Model n => ((inner ℝ x u : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hv : (fun x : Model n => ((inner ℝ x v : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  simp only [lineDeriv_eq_fourierMultiplierCLM, map_smul, smul_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hv hu,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hu hv]
  rw [mul_comm (fun x : Model n => ((inner ℝ x v : ℝ) : ℂ))
    (fun x : Model n => ((inner ℝ x u : ℝ) : ℂ))]

/-- Literal exterior derivative of the same actual distributional
two-form coefficients in the Euclidean basis. -/
def nativeDistributionExteriorTwo
    (F : Fin n → Fin n → 𝓢'(Model n,W)) (i j k : Fin n) : 𝓢'(Model n,W) :=
  ∂_{EuclideanSpace.basisFun (Fin n) ℝ i} (F j k) -
    ∂_{EuclideanSpace.basisFun (Fin n) ℝ j} (F i k) +
    ∂_{EuclideanSpace.basisFun (Fin n) ℝ k} (F i j)

/-- Literal Euclidean negative divergence in the first form index. -/
def nativeDistributionCodifferentialTwo
    (F : Fin n → Fin n → 𝓢'(Model n,W)) (j : Fin n) : 𝓢'(Model n,W) :=
  -(∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ k} (F k j))

/-- The actual Laplacian of each same coefficient is determined by the
actual exterior derivative and actual codifferential. -/
theorem nativeDistribution_hodge_laplacian
    (F : Fin n → Fin n → 𝓢'(Model n,W)) (i j : Fin n) :
    Δ (F i j) =
      (∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ k}
        (nativeDistributionExteriorTwo F k i j)) -
      ∂_{EuclideanSpace.basisFun (Fin n) ℝ i}
        (nativeDistributionCodifferentialTwo F j) +
      ∂_{EuclideanSpace.basisFun (Fin n) ℝ j}
        (nativeDistributionCodifferentialTwo F i) := by
  have hi : (∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ k}
        (∂_{EuclideanSpace.basisFun (Fin n) ℝ i} (F k j))) =
      ∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ i}
        (∂_{EuclideanSpace.basisFun (Fin n) ℝ k} (F k j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact nativeDistribution_lineDeriv_comm (F k j) _ _
  have hj : (∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ k}
        (∂_{EuclideanSpace.basisFun (Fin n) ℝ j} (F k i))) =
      ∑ k : Fin n, ∂_{EuclideanSpace.basisFun (Fin n) ℝ j}
        (∂_{EuclideanSpace.basisFun (Fin n) ℝ k} (F k i)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact nativeDistribution_lineDeriv_comm (F k i) _ _
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [nativeDistributionExteriorTwo,nativeDistributionCodifferentialTwo,
    sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,lineDerivOp_sum,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_neg]
  rw [hi,hj]
  abel

/-- An actual first-order Hodge regularity gain in the fixed Euclidean
principal part. Membership of dF and δF is used as data about genuine
derivatives, never as a renamed statement that F already has H^(s+1). -/
theorem nativeDistribution_hodge_sobolev_gain
    (s : ℝ) (F : Fin n → Fin n → 𝓢'(Model n,W))
    (hF : ∀ i j, MemSobolev s 2 (F i j))
    (hd : ∀ i j k, MemSobolev s 2 (nativeDistributionExteriorTwo F i j k))
    (hdelta : ∀ j, MemSobolev s 2 (nativeDistributionCodifferentialTwo F j)) :
    ∀ i j, MemSobolev (s+1) 2 (F i j) := by
  intro i j
  have hLap : MemSobolev (s-1) 2 (Δ (F i j)) := by
    rw [nativeDistribution_hodge_laplacian]
    exact ((nativeSobolev_finsetSum Finset.univ (s-1)
      (fun k => ∂_{EuclideanSpace.basisFun (Fin n) ℝ k}
        (nativeDistributionExteriorTwo F k i j))
      (fun k _ => (hd k i j).lineDerivOp)).sub
        (hdelta j).lineDerivOp).add (hdelta i).lineDerivOp
  have h := nativeSobolev_gain_two_of_laplacian (s-1) (F i j)
    ((hF i j).mono (by linarith)) hLap
  have hs : s-1+2 = s+1 := by ring
  rw [hs] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
