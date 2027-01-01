import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeRegularity
import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeCutoffs
import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgePhysicalEquation
import KnotHolonomy.ContractRevision20261020.NativeLocalizedCoefficientMatrix
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientAlternation
import KnotHolonomy.ContractRevision20261020.NativeAlternatingPairProperties

/-! The actual original smooth metric supplies a genuine local H²-to-H³
Hodge gain. Its inverse-square-root frame, signed Hodge matrix, small
compact defect and Fourier inverse are all the same objects constructed
from that metric. The conclusion concerns the original scalar functions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal SchwartzMap Matrix LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeFourierRegularity

theorem nativeAlternatingPairFamily_memSobolev
    (u : Fin 6 → 𝓢'(Model 4,ℂ)) (s : ℝ) (hu : ∀ k, MemSobolev s 2 (u k)) (i j : Fin 4) :
    MemSobolev s 2 (nativeAlternatingPairFamily u i j) := by
  exact nativeAlternatingPairFamily_property u (fun T => MemSobolev s 2 T)
    (memSobolev_fun_zero (Model 4) ℂ s 2) hu (fun k => (hu k).neg) i j

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

/-- The exact original Hodge matrix and genuine Bianchi equation force
H³ on an actual neighborhood of any chart point. No elliptic estimate,
regular representative or replacement connection is supplied as input. -/
theorem nativeActualChartHodge_local_gain_two_to_three
    (q : ASDGeometry.Complement G) (z₀ : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : U ⊆ (extChartAt (𝓡 4) q).target) (hz₀ : z₀ ∈ U)
    (f : Fin 4 → Fin 4 → Model 4 → ℝ)
    (source : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (hf : ∀ i j, nativeLocalFourierSobolev U (f i j) 2)
    (hs : ∀ i j k, nativeLocalFourierSobolev U (source i j k) 2)
    (hdiag : ∀ i z, z ∈ U → f i i z = 0)
    (hskew : ∀ i j z, z ∈ U → f i j z = -f j i z)
    (hASD : ∀ᵐ z ∂volume, z ∈ U →
      (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) +
        nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g q z)
          (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) = 0)
    (hweak : ∀ (i j k : Fin 4) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
        (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
        (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
          ∫ z, source i j k z*test z) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z₀ ∈ Q ∧ Q ⊆ U ∧
      ∀ i j, nativeLocalFourierSobolev Q (f i j) 3 := by
  let A := nativeFrozenMetricFourierFrame G g q z₀ (hUchart hz₀)
  let P := nativeFrozenChartFrameMatrix G g q z₀
  let L := nativeExteriorTwoMatrix P
  let B := nativeExteriorTwoMatrix (nativeFrozenChartFrameInverse G g q z₀)
  let sigmaR := nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z₀)
  let sigma : ℂ := sigmaR
  have hsigma : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma,sigmaR,nativeScalarOrientationSign]
    split <;> simp
  have hBL : B*L = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeFrozenChartFrame_matrix_inverse G g q z₀ (hUchart hz₀)).1
  obtain ⟨eta,heta,hsmall₀,hsmall₁⟩ :=
    nativeFrozenMatrix_smallAmplitude_exists (ι := Fin 6) (κ := NativeFrozenDefectIndex)
      (δ := Fin 4) (nativeFrozenHodgeSymbolBound A) (nativeFrozenHodgeSymbolBound_nonneg A)
  obtain ⟨Q,psi,D,hQ,hzQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hD,hep,hepc,hepb,hepd⟩ :=
    nativeFrozenHodgeCutoff_exists G g q z₀ U hU hUchart hz₀ eta heta
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro i j
  refine ⟨(fun C hC hCQ => (hf i j).1 C hC (hCQ.trans hQU)),?_⟩
  intro chi hchi hcc hcQ hLp
  have hcU : tsupport chi ⊆ U := hcQ.trans hQU
  let T := nativeLocalizedTwoFormDistribution U f (fun i j => (hf i j).1) chi hchi hcc hcU
  let c : Fin 6 → Model 4 → ℝ := fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
  let u : Fin 6 → 𝓢'(Model 4,ℂ) := fun k => T (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
  let v : Fin 6 → 𝓢'(Model 4,ℂ) := nativeCoefficientMatrixAction L u
  have hT (i j : Fin 4) : MemSobolev 2 2 (T i j) :=
    nativeLocalizedTwoFormDistribution_memSobolev U f 2 hf chi hchi hcc hcU i j
  have hTd (i j k : Fin 4) : MemSobolev 2 2 (nativeDistributionExteriorTwo T i j k) :=
    nativeLocalBianchi_cutoff_exterior_memSobolev U f source 2 hf hs hweak chi hchi hcc hcU i j k
  have hTdiag (i : Fin 4) : T i i = 0 :=
    nativeLocalizedTwoFormDistribution_diagonal U f (fun i j => (hf i j).1)
      hdiag chi hchi hcc hcU i
  have hTskew (i j : Fin 4) : T i j = -T j i :=
    nativeLocalizedTwoFormDistribution_skew U f (fun i j => (hf i j).1)
      hskew chi hchi hcc hcU i j
  have hAlt : nativeAlternatingPairFamily u = T :=
    nativeAlternatingPairFamily_reconstruct T hTdiag hTskew
  have hPull : nativeConstantTwoFormPullback P T = nativeAlternatingPairFamily v := by
    have h := nativeConstantTwoFormPullback_eq_pairFamily P u
    rw [hAlt] at h
    exact h
  have hv (k : Fin 6) : MemSobolev 2 2 (v k) :=
    nativeCoefficientMatrixAction_memSobolev L u 2 (fun k => hT _ _) k
  have hdirections : nativeFrozenStandardDirections A = nativeConstantMatrixFrame P :=
    funext (nativeFrozenMetricFourierFrame_directions G g q z₀ (hUchart hz₀))
  have hvd (i j k : Fin 4) : MemSobolev 2 2 (nativeFrameExteriorTwo
      (nativeFrozenStandardDirections A) (nativeAlternatingPairFamily v) i j k) := by
    rw [hdirections,← hPull]
    exact nativeConstantTwoFormPullback_bianchi_memSobolev P T 2 hTd i j k
  let epsR : Fin 3 → Fin 6 → Model 4 → ℝ := fun r k z =>
    psi z*nativeFrozenHodgeDefectMatrix G g q z₀ z (nativeHodgeDefectHighIndex r) k
  let eps : Fin 3 → Fin 6 → Model 4 → ℂ := fun r k z => epsR r k z
  have hepsR (r : Fin 3) (k : Fin 6) : ContDiff ℝ ∞ (epsR r k) := hep _ _
  have hepsRc (r : Fin 3) (k : Fin 6) : HasCompactSupport (epsR r k) := hepc _ _
  have heps (r : Fin 3) (k : Fin 6) : ContDiff ℝ ∞ (eps r k) :=
    Complex.ofRealCLM.contDiff.comp (hepsR r k)
  have hepsc (r : Fin 3) (k : Fin 6) : HasCompactSupport (eps r k) :=
    (hepsRc r k).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hbound (r : Fin 3) (k : Fin 6) (z : Model 4) : ‖eps r k z‖ ≤ eta := by
    simpa only [eps,Complex.norm_real] using hepb (nativeHodgeDefectHighIndex r) k z
  let vreal : Fin 6 → Model 4 → ℝ :=
    nativeFrozenChartLocalizedCoefficient G g q z₀ (fun z k => c k z) chi
  have hvlp (k : Fin 6) : MemLp (vreal k) 2 volume :=
    nativeLocalizedCoefficientMatrix_memLp U L c (fun k => (hf _ _).1) chi hchi hcc hcU k
  have hvid (k : Fin 6) : nativeRealL2Distribution (vreal k) (hvlp k) = v k :=
    nativeLocalizedCoefficientMatrix_distribution U L c (fun k => (hf _ _).1) chi hchi hcc hcU k
  have hpoint : ∀ᵐ z ∂volume, ∀ r,
      vreal (nativeHodgeDefectHighIndex r) z + sigmaR*vreal (nativeHodgeDefectLowIndex r) z =
        ∑ k : Fin 6, epsR r k z*vreal k z :=
    nativeFrozenHodge_localized_pointwise_equation G g q z₀ (hUchart hz₀) U Q hQU
      (fun z k => c k z) hASD chi psi hcQ hpQ
  have hdefect : nativeFrameASDDefect sigma (nativeAlternatingPairFamily v) =
      fun r => ∑ k : Fin 6, smulLeftCLM ℂ (eps r k) (v k) := by
    have h := nativeRealL2_ASDDefect_physical_equation sigmaR vreal hvlp epsR hepsR hepsRc hpoint
    have hid : (fun k => nativeRealL2Distribution (vreal k) (hvlp k)) = v := funext hvid
    rw [hid] at h
    simpa only [hvid] using h
  have hgain : ∀ k, MemSobolev 3 2 (v k) :=
    nativeFrozenHodge_compactDefect_gain_two_to_three A sigma hsigma eps heps hepsc eta heta.le
      hbound hsmall₀ hsmall₁ v hv hvd hdefect
  have hback : nativeCoefficientMatrixAction B v = u := by
    change nativeCoefficientMatrixAction B (nativeCoefficientMatrixAction L u) = u
    rw [← nativeCoefficientMatrixAction_mul,hBL,nativeCoefficientMatrixAction_one]
  have hu (k : Fin 6) : MemSobolev 3 2 (u k) := by
    rw [← hback]
    exact nativeCoefficientMatrixAction_memSobolev B v 3 hgain k
  have hfull : MemSobolev 3 2 (T i j) := by
    rw [← hAlt]
    exact nativeAlternatingPairFamily_memSobolev u 3 hu i j
  exact hfull

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
