import KnotHolonomy.ContractRevision20261020.NativeEuclideanASDDistribution

/-! Exact four-dimensional Hodge identities in any constant real frame,
including the actual ASD defect. The defect is not discarded: its two
derivatives are the variable principal term used by the frozen inverse. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter TemperedDistribution
open scoped Topology SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry LineDeriv

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def nativeFrameExteriorTwo (v : Fin 4 → Model 4)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (i j k : Fin 4) : 𝓢'(Model 4,W) :=
  ∂_{v i} (F j k) - ∂_{v j} (F i k) + ∂_{v k} (F i j)

def nativeFrameCodifferentialTwo (v : Fin 4 → Model 4)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (j : Fin 4) : 𝓢'(Model 4,W) :=
  -(∑ k : Fin 4, ∂_{v k} (F k j))

def nativeFrameLaplacian (v : Fin 4 → Model 4) (f : 𝓢'(Model 4,W)) : 𝓢'(Model 4,W) :=
  ∑ k : Fin 4, ∂_{v k} (∂_{v k} f)

theorem nativeFrame_hodge_laplacian (v : Fin 4 → Model 4)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (i j : Fin 4) :
    nativeFrameLaplacian v (F i j) =
      (∑ k : Fin 4, ∂_{v k} (nativeFrameExteriorTwo v F k i j)) -
      ∂_{v i} (nativeFrameCodifferentialTwo v F j) +
      ∂_{v j} (nativeFrameCodifferentialTwo v F i) := by
  have hi : (∑ k : Fin 4, ∂_{v k} (∂_{v i} (F k j))) =
      ∑ k : Fin 4, ∂_{v i} (∂_{v k} (F k j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact nativeDistribution_lineDeriv_comm (F k j) _ _
  have hj : (∑ k : Fin 4, ∂_{v k} (∂_{v j} (F k i))) =
      ∑ k : Fin 4, ∂_{v j} (∂_{v k} (F k i)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact nativeDistribution_lineDeriv_comm (F k i) _ _
  simp only [nativeFrameLaplacian,nativeFrameExteriorTwo,nativeFrameCodifferentialTwo,
    sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,lineDerivOp_sum,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_neg]
  rw [hi,hj]
  abel

/-- These are the actual three complementary-pair ASD defects, in the
same ordered two-form coefficients 01,02,03,23,31,12. -/
def nativeFrameASDDefect (sigma : ℂ)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) : Fin 3 → 𝓢'(Model 4,W) :=
  ![F 2 3 + sigma • F 0 1,F 3 1 + sigma • F 0 2,F 1 2 + sigma • F 0 3]

def nativeFrameBianchiCodifferential (v : Fin 4 → Model 4) (sigma : ℂ)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) : Fin 4 → 𝓢'(Model 4,W) :=
  ![-(sigma • nativeFrameExteriorTwo v F 1 2 3),
    sigma • nativeFrameExteriorTwo v F 0 2 3,
    -(sigma • nativeFrameExteriorTwo v F 0 1 3),
    sigma • nativeFrameExteriorTwo v F 0 1 2]

def nativeFrameDefectCodifferential (v : Fin 4 → Model 4) (sigma : ℂ)
    (R : Fin 3 → 𝓢'(Model 4,W)) : Fin 4 → 𝓢'(Model 4,W) :=
  ![sigma • (∂_{v 1} (R 0) + ∂_{v 2} (R 1) + ∂_{v 3} (R 2)),
    -(sigma • ∂_{v 0} (R 0)) + ∂_{v 2} (R 2) - ∂_{v 3} (R 1),
    -(sigma • ∂_{v 0} (R 1)) - ∂_{v 1} (R 2) + ∂_{v 3} (R 0),
    -(sigma • ∂_{v 0} (R 2)) + ∂_{v 1} (R 1) - ∂_{v 2} (R 0)]

/-- Exact original constant-frame codifferential = Bianchi contribution
plus the derivative of the SAME ASD defect. Both orientation signs occur. -/
theorem nativeFrameASD_codifferential_with_defect
    (v : Fin 4 → Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i) :
    nativeFrameCodifferentialTwo v F =
      nativeFrameBianchiCodifferential v sigma F +
        nativeFrameDefectCodifferential v sigma (nativeFrameASDDefect sigma F) := by
  have h10 := hskew 1 0
  have h20 := hskew 2 0
  have h30 := hskew 3 0
  have h21 := hskew 2 1
  have h32 := hskew 3 2
  have h13 := hskew 1 3
  rcases hsigma with rfl | rfl
  · funext j
    fin_cases j <;>
      simp [nativeFrameCodifferentialTwo,nativeFrameBianchiCodifferential,
        nativeFrameDefectCodifferential,nativeFrameASDDefect,nativeFrameExteriorTwo,
        Fin.sum_univ_succ,hdiag,h10,h20,h30,h21,h32,h13,
        sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg] <;> abel
  · funext j
    fin_cases j <;>
      simp [nativeFrameCodifferentialTwo,nativeFrameBianchiCodifferential,
        nativeFrameDefectCodifferential,nativeFrameASDDefect,nativeFrameExteriorTwo,
        Fin.sum_univ_succ,hdiag,h10,h20,h30,h21,h32,h13,
        sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg] <;> abel

def nativeFrameDefectCoefficient (sigma : ℂ) : Fin 4 → Fin 4 → Fin 3 → ℂ :=
  ![![![0,0,0],![sigma,0,0],![0,sigma,0],![0,0,sigma]],
    ![![-sigma,0,0],![0,0,0],![0,0,1],![0,-1,0]],
    ![![0,-sigma,0],![0,0,-1],![0,0,0],![1,0,0]],
    ![![0,0,-sigma],![0,1,0],![-1,0,0],![0,0,0]]]

theorem nativeFrameDefectCodifferential_eq_sum
    (v : Fin 4 → Model 4) (sigma : ℂ) (R : Fin 3 → 𝓢'(Model 4,W)) (j : Fin 4) :
    nativeFrameDefectCodifferential v sigma R j =
      ∑ k : Fin 4, ∑ r : Fin 3, nativeFrameDefectCoefficient sigma j k r • ∂_{v k} (R r) := by
  fin_cases j <;>
    simp [nativeFrameDefectCodifferential,nativeFrameDefectCoefficient,
      Fin.sum_univ_succ,smul_add,sub_eq_add_neg] <;> abel

theorem nativeFrameDefectCoefficient_norm_le
    (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1) (j k : Fin 4) (r : Fin 3) :
    ‖nativeFrameDefectCoefficient sigma j k r‖ ≤ 1 := by
  rcases hsigma with rfl | rfl <;>
    fin_cases j <;> fin_cases k <;> fin_cases r <;>
    norm_num [nativeFrameDefectCoefficient]

theorem nativeFrameASD_laplacian_with_defect
    (v : Fin 4 → Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i)
    (i j : Fin 4) :
    nativeFrameLaplacian v (F i j) =
      ((∑ k : Fin 4, ∂_{v k} (nativeFrameExteriorTwo v F k i j)) -
        ∂_{v i} (nativeFrameBianchiCodifferential v sigma F j) +
        ∂_{v j} (nativeFrameBianchiCodifferential v sigma F i)) +
      ((∑ k : Fin 4, ∑ r : Fin 3,
        -(nativeFrameDefectCoefficient sigma j k r) •
          ∂_{v i} (∂_{v k} (nativeFrameASDDefect sigma F r))) +
       (∑ k : Fin 4, ∑ r : Fin 3,
        nativeFrameDefectCoefficient sigma i k r •
          ∂_{v j} (∂_{v k} (nativeFrameASDDefect sigma F r)))) := by
  rw [nativeFrame_hodge_laplacian,
    nativeFrameASD_codifferential_with_defect v sigma hsigma F hdiag hskew]
  simp only [Pi.add_apply,lineDerivOp_add,nativeFrameDefectCodifferential_eq_sum,
    lineDerivOp_sum,lineDerivOp_smul,neg_smul]
  simp only [Finset.sum_neg_distrib]
  abel

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
