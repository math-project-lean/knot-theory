import KnotHolonomy.ContractRevision20261020.NativeFrozenEllipticResolvent
import KnotHolonomy.ContractRevision20261020.NativeFrameHodgeDefect

/-! Applying the genuine frozen inverse to the exact Hodge identity.
The actual Fourier phase cancels its actual Laplacian factor in the
second-order defect term. Bianchi and defect terms remain the same
distributional expressions throughout. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform
open scoped Topology BesselPotentialSpace SchwartzMap LineDeriv BigOperators Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def nativeFrozenStandardDirections (A : Model 4 ≃L[ℝ] Model 4) : Fin 4 → Model 4 :=
  nativeFrozenFrameDirections A (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem nativeBesselLaplacianFactor_phase_square :
    nativeBesselLaplacianFactor*(2*π*Complex.I)^2 = -1 := by
  have hphase : (2*π*Complex.I)^2 = -(((2*π)^2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp
  rw [hphase,nativeBesselLaplacianFactor,mul_neg,← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)),Complex.ofReal_one]

def nativeFrozenBianchiResolved (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (i j : Fin 4) : 𝓢'(Model 4,W) :=
  ((∑ k : Fin 4, (2*π*Complex.I) •
      fourierMultiplierCLM W (nativeFrozenFirstSymbol A (nativeFrozenStandardDirections A k))
        (nativeFrameExteriorTwo (nativeFrozenStandardDirections A) F k i j)) -
    (2*π*Complex.I) •
      fourierMultiplierCLM W (nativeFrozenFirstSymbol A (nativeFrozenStandardDirections A i))
        (nativeFrameBianchiCodifferential (nativeFrozenStandardDirections A) sigma F j)) +
    (2*π*Complex.I) •
      fourierMultiplierCLM W (nativeFrozenFirstSymbol A (nativeFrozenStandardDirections A j))
        (nativeFrameBianchiCodifferential (nativeFrozenStandardDirections A) sigma F i)

def nativeFrozenDefectResolved (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ)
    (R : Fin 3 → 𝓢'(Model 4,W)) (i j : Fin 4) : 𝓢'(Model 4,W) :=
  (∑ k : Fin 4, ∑ r : Fin 3, -(nativeFrameDefectCoefficient sigma j k r) •
    fourierMultiplierCLM W (nativeFrozenSecondSymbol A
      (nativeFrozenStandardDirections A i) (nativeFrozenStandardDirections A k)) (R r)) +
  (∑ k : Fin 4, ∑ r : Fin 3, nativeFrameDefectCoefficient sigma i k r •
    fourierMultiplierCLM W (nativeFrozenSecondSymbol A
      (nativeFrozenStandardDirections A j) (nativeFrozenStandardDirections A k)) (R r))

theorem nativeFrozenResolvent_scaledSecondDerivative
    (A : Model 4 ≃L[ℝ] Model 4) (c : ℂ) (m l : Model 4) (u : 𝓢'(Model 4,W)) :
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (c • ∂_{m} (∂_{l} u)) =
      (2*π*Complex.I)^2 •
        (c • fourierMultiplierCLM W (nativeFrozenSecondSymbol A m l) u) := by
  rw [map_smul,nativeFrozenResolvent_secondDerivative,smul_smul,smul_smul]
  congr 1
  ring

/-- The literal Laplacian identity after applying the SAME frozen
resolvent, with its real phase explicitly retained. -/
theorem nativeFrozenHodge_resolvedLaplacian
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i) (i j : Fin 4) :
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (nativeFrozenLaplacian A (EuclideanSpace.basisFun (Fin 4) ℝ) (F i j)) =
        nativeFrozenBianchiResolved A sigma F i j +
          (2*π*Complex.I)^2 •
            nativeFrozenDefectResolved A sigma (nativeFrameASDDefect sigma F) i j := by
  have h := nativeFrameASD_laplacian_with_defect
    (nativeFrozenStandardDirections A) sigma hsigma F hdiag hskew i j
  change nativeFrozenLaplacian A (EuclideanSpace.basisFun (Fin 4) ℝ) (F i j) = _ at h
  rw [h,map_add]
  apply congrArg₂ (· + ·)
  · simp only [map_add,map_sub,map_sum,nativeFrozenResolvent_firstDerivative,
      nativeFrozenBianchiResolved]
  · simp only [map_add,map_sum,nativeFrozenResolvent_scaledSecondDerivative,
      nativeFrozenDefectResolved,smul_add,Finset.smul_sum]

/-- Exact equation solved by the original distribution. The finite
zeroth-order Fourier terms contain the SAME ASD defect, not a discarded
error or a separate curvature witness. -/
theorem nativeFrozenHodge_resolvent_identity
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i) (i j : Fin 4) :
    F i j =
      (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (F i j) -
        nativeBesselLaplacianFactor • nativeFrozenBianchiResolved A sigma F i j) +
      nativeFrozenDefectResolved A sigma (nativeFrameASDDefect sigma F) i j := by
  have h := nativeFrozenResolvent_inverse A (EuclideanSpace.basisFun (Fin 4) ℝ) (F i j)
  rw [map_sub,map_smul,nativeFrozenHodge_resolvedLaplacian A sigma hsigma F hdiag hskew,
    smul_add,smul_smul,nativeBesselLaplacianFactor_phase_square,neg_one_smul] at h
  calc
    F i j = _ := h.symm
    _ = _ := by abel

theorem nativeFrozenResolvent_memSobolev_one
    (A : Model 4 ≃L[ℝ] Model 4) (u : 𝓢'(Model 4,W)) (hu : MemSobolev 0 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) u) := by
  have h := (nativeFrozenResolventTwo A hu.toBesselPotentialSpace).memSobolev_toDistr
  have h2 : MemSobolev 2 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) u) := by
    simpa only [nativeFrozenResolventTwo_toDistr,MemSobolev.toBesselPotentialSpace_toDistr] using h
  exact h2.mono (by norm_num)

theorem nativeFrozenFirstSymbol_memSobolev_one
    (A : Model 4 ≃L[ℝ] Model 4) (m : Model 4) (u : 𝓢'(Model 4,W))
    (hu : MemSobolev 0 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenFirstSymbol A m) u) := by
  simpa only [nativeFrozenFirstResolventOne_toDistr,MemSobolev.toBesselPotentialSpace_toDistr] using
    (nativeFrozenFirstResolventOne A m hu.toBesselPotentialSpace).memSobolev_toDistr

theorem nativeFrozenSecondSymbol_memSobolev_one
    (A : Model 4 ≃L[ℝ] Model 4) (m l : Model 4) (u : 𝓢'(Model 4,W))
    (hu : MemSobolev 1 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenSecondSymbol A m l) u) := by
  simpa only [nativeFrozenSecondResolvent_toDistr,MemSobolev.toBesselPotentialSpace_toDistr] using
    (nativeFrozenSecondResolvent A 1 m l hu.toBesselPotentialSpace).memSobolev_toDistr

theorem nativeFrameBianchiCodifferential_memSobolev
    (v : Fin 4 → Model 4) (sigma : ℂ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (s : ℝ)
    (hd : ∀ i j k, MemSobolev s 2 (nativeFrameExteriorTwo v F i j k)) (i : Fin 4) :
    MemSobolev s 2 (nativeFrameBianchiCodifferential v sigma F i) := by
  fin_cases i
  · exact ((hd 1 2 3).smul sigma).neg
  · exact (hd 0 2 3).smul sigma
  · exact ((hd 0 1 3).smul sigma).neg
  · exact (hd 0 1 2).smul sigma

theorem nativeFrozenBianchiResolved_memSobolev_one
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (hd : ∀ i j k, MemSobolev 0 2 (nativeFrameExteriorTwo (nativeFrozenStandardDirections A) F i j k))
    (i j : Fin 4) : MemSobolev 1 2 (nativeFrozenBianchiResolved A sigma F i j) := by
  have hdelta := nativeFrameBianchiCodifferential_memSobolev
    (nativeFrozenStandardDirections A) sigma F 0 hd
  exact ((nativeSobolev_finsetSum Finset.univ 1 _ (fun k _ =>
    (nativeFrozenFirstSymbol_memSobolev_one A _ _ (hd k i j)).smul (2*π*Complex.I))).sub
    ((nativeFrozenFirstSymbol_memSobolev_one A _ _ (hdelta j)).smul (2*π*Complex.I))).add
    ((nativeFrozenFirstSymbol_memSobolev_one A _ _ (hdelta i)).smul (2*π*Complex.I))

theorem nativeFrozenDefectResolved_memSobolev_one
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (R : Fin 3 → 𝓢'(Model 4,W))
    (hR : ∀ r, MemSobolev 1 2 (R r)) (i j : Fin 4) :
    MemSobolev 1 2 (nativeFrozenDefectResolved A sigma R i j) := by
  exact (nativeSobolev_finsetSum Finset.univ 1 _ (fun k _ =>
    nativeSobolev_finsetSum Finset.univ 1 _ (fun r _ =>
      (nativeFrozenSecondSymbol_memSobolev_one A _ _ _ (hR r)).smul
        (-(nativeFrameDefectCoefficient sigma j k r))))).add
    (nativeSobolev_finsetSum Finset.univ 1 _ (fun k _ =>
      nativeSobolev_finsetSum Finset.univ 1 _ (fun r _ =>
        (nativeFrozenSecondSymbol_memSobolev_one A _ _ _ (hR r)).smul
          (nativeFrameDefectCoefficient sigma i k r))))

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
