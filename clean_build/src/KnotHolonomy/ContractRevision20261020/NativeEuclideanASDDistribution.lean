import KnotHolonomy.ContractRevision20261020.NativeEuclideanHodgeDistribution

/-! The exact four-dimensional constant-metric ASD/Bianchi elliptic
principal part. The SAME alternating coefficient family is used for its
ASD relation, exterior derivative and codifferential. Both possible
orientation signs are retained. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv Laplacian BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open LineDeriv

variable {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [CompleteSpace W]

/-- For this same ASD two-form, the actual negative divergence is the
signed Hodge transform of its actual exterior derivative. -/
theorem nativeEuclideanASD_codifferential
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i)
    (h23 : F 2 3 = -(sigma • F 0 1))
    (h31 : F 3 1 = -(sigma • F 0 2))
    (h12 : F 1 2 = -(sigma • F 0 3)) :
    nativeDistributionCodifferentialTwo F =
      ![-(sigma • nativeDistributionExteriorTwo F 1 2 3),
        sigma • nativeDistributionExteriorTwo F 0 2 3,
        -(sigma • nativeDistributionExteriorTwo F 0 1 3),
        sigma • nativeDistributionExteriorTwo F 0 1 2] := by
  have h10 := hskew 1 0
  have h20 := hskew 2 0
  have h30 := hskew 3 0
  have h21 := hskew 2 1
  have h32 := hskew 3 2
  have h13 := hskew 1 3
  rcases hsigma with rfl | rfl
  · funext j
    fin_cases j <;>
      simp [nativeDistributionCodifferentialTwo,nativeDistributionExteriorTwo,
        Fin.sum_univ_succ,hdiag,h10,h20,h30,h21,h32,h13,h23,h31,h12,
        sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg] <;> abel
  · funext j
    fin_cases j <;>
      simp [nativeDistributionCodifferentialTwo,nativeDistributionExteriorTwo,
        Fin.sum_univ_succ,hdiag,h10,h20,h30,h21,h32,h13,h23,h31,h12,
        sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg] <;> abel

/-- Constant-metric ASD plus actual Bianchi-source H^s regularity gains
one full Fourier order for that SAME two-form. This is a proved principal
part estimate, with the variable-metric localization still separate. -/
theorem nativeEuclideanASD_sobolev_gain
    (s : ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i)
    (h23 : F 2 3 = -(sigma • F 0 1))
    (h31 : F 3 1 = -(sigma • F 0 2))
    (h12 : F 1 2 = -(sigma • F 0 3))
    (hF : ∀ i j, MemSobolev s 2 (F i j))
    (hd : ∀ i j k, MemSobolev s 2 (nativeDistributionExteriorTwo F i j k)) :
    ∀ i j, MemSobolev (s+1) 2 (F i j) := by
  apply nativeDistribution_hodge_sobolev_gain s F hF hd
  rw [nativeEuclideanASD_codifferential F sigma hsigma hdiag hskew h23 h31 h12]
  intro j
  fin_cases j
  · exact ((hd 1 2 3).smul sigma).neg
  · exact (hd 0 2 3).smul sigma
  · exact ((hd 0 1 3).smul sigma).neg
  · exact (hd 0 1 2).smul sigma

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
