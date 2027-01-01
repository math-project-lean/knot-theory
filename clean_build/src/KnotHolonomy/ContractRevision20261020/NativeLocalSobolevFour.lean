import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! The actual four-dimensional Sobolev inequality localized to the ORIGINAL
fixed chart. Multiplication by a genuine compact cutoff takes place before
differentiation. The coefficient need only be smooth on that chart; arbitrary
off-chart values are eliminated by the cutoff's actual support condition. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- Local smoothness is sufficient after multiplication by an actual cutoff
whose closed support lies inside the original open coordinate domain. -/
theorem nativeLocalCutoff_contDiff
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsub : tsupport ψ ⊆ U) :
    ContDiff ℝ ∞ (fun z => ψ z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hψ.contDiffAt.mul ((hf z hz).contDiffAt (hU.mem_nhds hz))
  · have hzψ : z ∉ tsupport ψ := fun h => hz (hsub h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hzψ] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- The derivative is the literal derivative of the product; the cutoff is
not moved past the native differentiation. -/
theorem nativeLocalCutoff_fderiv
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (z : Model n) (hz : z ∈ U) :
    fderiv ℝ (fun y => ψ y * f y) z =
      ψ z • fderiv ℝ f z + f z • fderiv ℝ ψ z := by
  exact fderiv_fun_mul (hψ.differentiable (by simp) z)
    (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- Outside the closed cutoff support, the complete differentiated product
vanishes, irrespective of the coefficient's off-chart definition. -/
theorem nativeLocalCutoff_fderiv_zero
    (f ψ : Model n → ℝ) (z : Model n) (hz : z ∉ tsupport ψ) :
    fderiv ℝ (fun y => ψ y * f y) z = 0 := by
  apply fderiv_of_notMem_tsupport ℝ
  exact fun h => hz (tsupport_mul_subset_left h)

/-- One finite constant, fixed by the ORIGINAL four-dimensional Euclidean
coordinate measure, works for every locally smooth coefficient and cutoff. -/
def nativeFourSobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Model 4)) 2

theorem nativeLocalCutoff_eLpNorm_four_le
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model 4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) :
    eLpNorm (fun z => ψ z * f z) 4 volume ≤
      nativeFourSobolevConstant *
        eLpNorm (fderiv ℝ (fun z => ψ z * f z)) 2 volume := by
  have hproduct := nativeLocalCutoff_contDiff U hU f hf ψ hψ hsub
  have hcompact : HasCompactSupport (fun z => ψ z * f z) := hsupp.mul_right
  simpa only [nativeFourSobolevConstant, ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    (eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Model 4))
      (hproduct.of_le (by simp)) hcompact
      (p := (2 : ℝ≥0)) (p' := (4 : ℝ≥0)) (by norm_num)
      (by simp [Model]) (by norm_num [Model]))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Apply the uniform four-dimensional estimate to the SAME original
tensor coefficient, with the SAME genuine cutoff on its original chart. -/
theorem nativeSmoothTensorCoefficient_cutoff_L4_bound {p : ℕ}
    (a : Tensor (n := 4) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (index : Fin p → Fin 4) (out : Fin r)
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ chartDomain (n := 4) F (V := V) q) :
    eLpNorm (fun z => ψ z * tensorCoefficient F b a q index out z) 4 volume ≤
      nativeFourSobolevConstant * eLpNorm
        (fderiv ℝ (fun z => ψ z * tensorCoefficient F b a q index out z)) 2 volume :=
  nativeLocalCutoff_eLpNorm_four_le _ (nativeWeakChartDomain_isOpen F q)
    _ (nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out) ψ hψ hsupp hsub

/-- The same estimate controls differences of the actual original
coefficients. No smoothness or linearity is postulated outside the chart. -/
theorem nativeSmoothTensorCoefficient_cutoff_L4_difference_bound {p : ℕ}
    (a c : Tensor (n := 4) (V := V) p)
    (ha : SmoothTensor F a) (hc : SmoothTensor F c)
    (q : M) (index : Fin p → Fin 4) (out : Fin r)
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ chartDomain (n := 4) F (V := V) q) :
    eLpNorm (fun z => ψ z *
      (tensorCoefficient F b a q index out z - tensorCoefficient F b c q index out z))
        4 volume ≤
      nativeFourSobolevConstant * eLpNorm
        (fderiv ℝ (fun z => ψ z *
          (tensorCoefficient F b a q index out z - tensorCoefficient F b c q index out z)))
        2 volume :=
  nativeLocalCutoff_eLpNorm_four_le _ (nativeWeakChartDomain_isOpen F q) _
    ((nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out).sub
      (nativeSmoothTensorCoefficient_contDiffOn F b c hc q index out)) ψ hψ hsupp hsub

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
