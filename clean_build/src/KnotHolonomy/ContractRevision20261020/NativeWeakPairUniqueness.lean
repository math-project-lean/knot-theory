import KnotHolonomy.ContractRevision20261020.NativeWeakTensorUniqueness
import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.NativeChristoffelRegularity

/-! Pairwise uniqueness of the ORIGINAL weak derivative. The original smooth
connection supplies continuous local lower-order coefficients, which makes
the actual Bochner test integrals integrable before subtraction. This avoids
using the undefined-integral convention as a linearity rule. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

theorem nativeLocallyIntegrable_test_mul
    (U : Set (Model n)) (f : Model n → ℝ) (hf : LocallyIntegrableOn f U volume)
    (test : Model n → ℝ) (htest : Continuous test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ U) : Integrable (fun z => f z * test z) := by
  have hC := (hf.integrableOn_compact_subset hsub hsupp).mul_continuousOn htest.continuousOn hsupp
  apply hC.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Local integrability of the original corrected partial coefficient is
proved from original local L2 and the actual smooth connection/metric. -/
theorem nativeWeakPartial_locallyIntegrable {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (fullIndex : Fin (p + 1) → Fin n) (hfull : fullIndex = Fin.cases i index) :
    LocallyIntegrableOn (weakPartialCoefficient F g A b a da q i index out)
      (chartDomain (n := n) F (V := V) q) volume := by
  have hU := nativeWeakChartDomain_isOpen (n := n) F (V := V) q
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro C hCU hC
  letI : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hinput (j : Fin p → Fin n) (l : Fin r) :
      IntegrableOn (tensorCoefficient F b a q j l) C volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hda.1 q j l C hC hCU)
  have houtput : IntegrableOn
      (tensorCoefficient F b da q fullIndex out) C volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (hda.2.1 q fullIndex out C hC hCU)
  have hconn (l : Fin r) : IntegrableOn
      (fun z => connectionCoefficient F A b q i out l z * tensorCoefficient F b a q index l z)
      C volume :=
    (hinput index l).continuousOn_mul
      ((nativeConnectionCoefficient_continuousOn F A b hA q i out l).mono hCU) hC
  have hchrist (slot : Fin p) (j : Fin n) : IntegrableOn
      (fun z => christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z) C volume :=
    (hinput (Function.update index slot j) out).continuousOn_mul
      ((nativeChristoffel_continuousOn g q j i (index slot)).mono
        (hCU.trans inter_subset_left)) hC
  have hsumconn := integrable_finsetSum Finset.univ (fun l _ => hconn l)
  have hsumchrist := integrable_finsetSum Finset.univ
    (fun slot _ => integrable_finsetSum Finset.univ (fun j _ => hchrist slot j))
  change IntegrableOn (fun z =>
    tensorCoefficient F b da q (Fin.cases i index) out z -
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) +
      ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z) C volume
  rw [← hfull]
  exact (houtput.sub hsumconn).add hsumchrist

theorem nativeWeakPartial_difference_of_tensor_eq {p : ℕ}
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n)
    (hac : a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z)) :
    weakPartialCoefficient F g A b a da q i index out z -
      weakPartialCoefficient F g A b c dc q i index out z =
      tensorCoefficient F b da q (Fin.cases i index) out z -
        tensorCoefficient F b dc q (Fin.cases i index) out z := by
  have hc (j : Fin p → Fin n) (l : Fin r) :=
    nativeTensorCoefficient_congr_at F b a c q z hac j l
  simp only [weakPartialCoefficient, hc, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]

/-- Pairwise original test identity, with every Bochner integral justified
by the original local L² conditions and the actual smooth connection. -/
theorem nativeWeakDerivative_pair_test_identity {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (hdc : WeakCovariantDerivative F g A b c dc) (q : M)
    (hac : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ chartDomain (n := n) F (V := V) q) :
    (∫ z, test z * (tensorCoefficient F b da q (Fin.cases i index) out z -
      tensorCoefficient F b dc q (Fin.cases i index) out z)) = 0 := by
  have hI1 := nativeLocallyIntegrable_test_mul
    (chartDomain (n := n) F (V := V) q)
    (weakPartialCoefficient F g A b a da q i index out)
    (nativeWeakPartial_locallyIntegrable F b g A hA a da hda q i index out (Fin.cases i index) rfl)
    test htest.continuous hsupp hsub
  have hI2 := nativeLocallyIntegrable_test_mul
    (chartDomain (n := n) F (V := V) q)
    (weakPartialCoefficient F g A b c dc q i index out)
    (nativeWeakPartial_locallyIntegrable F b g A hA c dc hdc q i index out (Fin.cases i index) rfl)
    test htest.continuous hsupp hsub
  have hleft :
      (fun z => test z * (tensorCoefficient F b da q (Fin.cases i index) out z -
        tensorCoefficient F b dc q (Fin.cases i index) out z)) =ᵐ[volume]
      (fun z => weakPartialCoefficient F g A b a da q i index out z * test z -
        weakPartialCoefficient F g A b c dc q i index out z * test z) := by
    filter_upwards [hac] with z hz
    by_cases ht : test z = 0
    · simp only [ht, zero_mul, mul_zero, sub_self]
    · have hzU := hsub (subset_tsupport test ht)
      rw [← nativeWeakPartial_difference_of_tensor_eq F b g A a c da dc q i index out z
        (hz hzU), mul_sub]
      congr 1 <;> exact mul_comm _ _
  have hright :
      (fun z => tensorCoefficient F b a q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᵐ[volume]
      (fun z => tensorCoefficient F b c q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
    filter_upwards [hac] with z hz
    by_cases hzU : z ∈ chartDomain (n := n) F (V := V) q
    · rw [nativeTensorCoefficient_congr_at F b a c q z (hz hzU) index out]
    · have hnot : z ∉ tsupport test := fun h => hzU (hsub h)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp only [ContinuousLinearMap.zero_apply, mul_zero]
  rw [integral_congr_ae hleft, integral_sub hI1 hI2,
    hda.2.2 q i index out test htest hsupp hsub,
    hdc.2.2 q i index out test htest hsupp hsub,
    integral_congr_ae hright, sub_self]

/-- Equality of actual input tensors chart-a.e. forces equality of each
full-rank actual output coefficient on the same chart. -/
theorem nativeWeakDerivative_coefficient_eq_of_tensor_chart_ae {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (hdc : WeakCovariantDerivative F g A b c dc) (q : M)
    (hac : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (index : Fin (p + 1) → Fin n) (out : Fin r) :
    ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      tensorCoefficient F b da q index out z = tensorCoefficient F b dc q index out z := by
  have hcase : Fin.cases (index 0) (fun j => index j.succ) = index := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  suffices hzero : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      tensorCoefficient F b da q index out z - tensorCoefficient F b dc q index out z = 0 by
    filter_upwards [hzero] with z hz hzU
    exact sub_eq_zero.mp (hz hzU)
  apply nativeLocallyL2_ae_zero_of_test_identity (n := n)
    (chartDomain (n := n) F (V := V) q)
    (nativeWeakChartDomain_isOpen (n := n) F (V := V) q)
    (fun z => tensorCoefficient F b da q index out z - tensorCoefficient F b dc q index out z)
  · intro C hC hCU
    exact (hda.2.1 q index out C hC hCU).sub (hdc.2.1 q index out C hC hCU)
  · intro test htest hsupp hsub
    have h := nativeWeakDerivative_pair_test_identity F b g A hA a c da dc hda hdc q hac
      (index 0) (fun j => index j.succ) out test htest hsupp hsub
    simpa only [hcase] using h

/-- Pairwise uniqueness is of the same actual tensor, with all finite
coordinates sharing one full-measure set in each actual chart. -/
theorem nativeWeakDerivative_tensor_eq_of_tensor_chart_ae {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (hdc : WeakCovariantDerivative F g A b c dc) (q : M)
    (hac : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z)) :
    ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      da ((extChartAt (𝓡 n) q).symm z) = dc ((extChartAt (𝓡 n) q).symm z) := by
  have hcoeff (index : Fin (p + 1) → Fin n) (out : Fin r) :
      ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = tensorCoefficient F b dc q index out z := by
    exact nativeWeakDerivative_coefficient_eq_of_tensor_chart_ae F b g A hA
      a c da dc hda hdc q hac index out
  have hall : ∀ᵐ z ∂volume, ∀ (index : Fin (p + 1) → Fin n) (out : Fin r),
      z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = tensorCoefficient F b dc q index out z :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (hcoeff index))
  filter_upwards [hall] with z hz hzU
  exact nativeTensor_eq_of_chartCoefficient_eq F b da dc q z hzU (fun index out => hz index out hzU)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
