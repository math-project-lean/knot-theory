import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Local uniqueness of the ORIGINAL weak covariant derivative of zero.
The literal original chart coefficients and compactly supported tests are
used. This is the distributional uniqueness step needed for actual jet
closability; no identification of the original completion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem nativeWeakChartDomain_isOpen (q : M) :
    IsOpen (chartDomain (n := n) F (V := V) q) :=
  (continuousOn_extChartAt_symm (I := 𝓡 n) q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) (trivializationAt F V q).open_baseSet

/-- The literal local L2 requirement entails local integrability on the
same open chart, since every compact subset has finite Euclidean volume. -/
theorem nativeLocallyL2_locallyIntegrableOn (U : Set (Model n)) (hU : IsOpen U)
    (f : Model n → ℝ) (hf : LocallyL2 U f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro C hCU hC
  letI : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf C hC hCU)

/-- Scalar distributional uniqueness, isolated from all native tensor
definitions so its finite-dimensional analytic instances are fixed once. -/
theorem nativeLocallyL2_ae_zero_of_test_identity
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ) (hf : LocallyL2 U f)
    (htest : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, test z * f z) = 0) :
    ∀ᵐ z ∂(volume : Measure (Model n)), z ∈ U → f z = 0 := by
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := (volume : Measure (Model n))) (f := f) hU
    (nativeLocallyL2_locallyIntegrableOn (n := n) U hU f hf)
  intro test hdiff hsupp hsub
  change (∫ z, test z * f z) = 0
  exact htest test hdiff hsupp hsub

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Only the actual common chart is used: outside it a trivialization has
junk values, so zero coefficients are not silently asserted globally. -/
theorem nativeTensorCoefficient_zero_of_mem {p : ℕ}
    (q : M) (index : Fin p → Fin n) (out : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := V) q) :
    tensorCoefficient F b (0 : Tensor (n := n) (V := V) p) q index out z = 0 := by
  have hzero := ((trivializationAt F V q).toPretrivialization.linear ℝ hz.2).map_zero
  change ((trivializationAt F V q) ⟨(extChartAt (𝓡 n) q).symm z,
    (0 : V ((extChartAt (𝓡 n) q).symm z))⟩).2 = 0 at hzero
  simp only [tensorCoefficient, Pi.zero_apply, ContinuousMultilinearMap.zero_apply,
    hzero, map_zero, Finsupp.zero_apply]

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- With zero original input tensor, all native lower-order terms vanish
on the actual common chart. The remaining coefficient is the actual output. -/
theorem nativeWeakPartial_zero_of_mem {p : ℕ}
    (da : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := V) q) :
    weakPartialCoefficient F g A b (0 : Tensor (n := n) (V := V) p)
      da q i index out z = tensorCoefficient F b da q (Fin.cases i index) out z := by
  have hzero (j : Fin p → Fin n) (l : Fin r) :=
    nativeTensorCoefficient_zero_of_mem F b q j l z hz
  simp only [weakPartialCoefficient, hzero, mul_zero, Finset.sum_const_zero,
    sub_zero, add_zero]

/-- The original test identity annihilates each coefficient of the weak
derivative of zero. This is kept separate from distributional uniqueness. -/
theorem nativeWeakDerivative_zero_test_identity {p : ℕ}
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b (0 : Tensor (n := n) (V := V) p) da)
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ chartDomain (n := n) F (V := V) q) :
    (∫ z, test z * tensorCoefficient F b da q (Fin.cases i index) out z) = 0 := by
  have hleft :
      (fun z => test z * tensorCoefficient F b da q (Fin.cases i index) out z) =
      (fun z => weakPartialCoefficient F g A b (0 : Tensor (n := n) (V := V) p)
        da q i index out z * test z) := by
    funext z
    by_cases ht : test z = 0
    · simp only [ht, zero_mul, mul_zero]
    · have hz := hsub (subset_tsupport test ht)
      rw [nativeWeakPartial_zero_of_mem F b g A da q i index out z hz]
      exact mul_comm _ _
  have hright :
      (fun z => tensorCoefficient F b (0 : Tensor (n := n) (V := V) p) q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) = (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ chartDomain (n := n) F (V := V) q
    · rw [nativeTensorCoefficient_zero_of_mem F b q index out z hz]
      exact zero_mul _
    · have hzsupport : z ∉ tsupport test := fun h => hz (hsub h)
      rw [fderiv_of_notMem_tsupport ℝ hzsupport]
      simp only [ContinuousLinearMap.zero_apply, mul_zero]
  have h := hda.2.2 q i index out test htest hsupp hsub
  rw [hright] at h
  rw [hleft]
  simpa only [integral_zero, neg_zero] using h

set_option backward.isDefEq.respectTransparency true in
set_option diagnostics false in
/-- The ORIGINAL weak covariant derivative of zero has every full-rank
local coefficient zero almost everywhere. The full index is kept as one
variable in the scalar analytic theorem rather than repeatedly unfolding
Fin.cases through native frames during type inference. -/
theorem nativeWeakDerivative_zero_coefficient_ae {p : ℕ}
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b (0 : Tensor (n := n) (V := V) p) da)
    (q : M) (index : Fin (p + 1) → Fin n) (out : Fin r) :
    ∀ᵐ z ∂(volume : Measure (Model n)), z ∈ chartDomain (n := n) F (V := V) q →
      tensorCoefficient (n := n) F (V := V) b da q index out z = 0 := by
  have hU : IsOpen (chartDomain (n := n) F (V := V) q) :=
    nativeWeakChartDomain_isOpen (n := n) (M := M) F (V := V) q
  have hf : LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient (n := n) F (V := V) b da q index out) :=
    hda.2.1 q index out
  have hcase : Fin.cases (index 0) (fun j => index j.succ) = index := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have ht : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ chartDomain (n := n) F (V := V) q →
      (∫ z, test z * tensorCoefficient (n := n) F (V := V) b da q index out z) = 0 := by
    intro test htest hsupp hsub
    have h := nativeWeakDerivative_zero_test_identity (n := n) (M := M) F (V := V) b g A
      (p := p) da hda q (index 0) (fun j => index j.succ) out test htest hsupp hsub
    simpa only [hcase] using h
  exact nativeLocallyL2_ae_zero_of_test_identity (n := n)
    (chartDomain (n := n) F (V := V) q) hU
    (tensorCoefficient (n := n) F (V := V) b da q index out) hf ht

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
