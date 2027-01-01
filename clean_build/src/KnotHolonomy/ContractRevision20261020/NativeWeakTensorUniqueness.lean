import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness
import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Fixed-chart uniqueness concerns the ORIGINAL native tensors, not an
independent coefficient surrogate. The tangent basis is the literal chartFrame
on the literal chart domain; all finitely many coefficients share the same
tensor and the same almost-everywhere set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Equality of the actual fixed-chart coefficients determines the original
multilinear tensor at that point. -/
theorem nativeTensor_eq_of_chartCoefficient_eq {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (h : ∀ (index : Fin p → Fin n) (out : Fin r),
      tensorCoefficient F b a q index out z = tensorCoefficient F b c q index out z) :
    a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z) := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear
    (fun _ : Fin p => actualChartTangentBasis q z hz.1)
  intro index
  simp only [actualChartTangentBasis_apply, ContinuousMultilinearMap.coe_coe]
  apply ((trivializationAt F V q).continuousLinearEquivAt ℝ
    ((extChartAt (𝓡 n) q).symm z) hz.2).injective
  apply b.repr.injective
  ext out
  exact h index out

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Distributional uniqueness in all finite coordinates yields equality of
the actual tensor on a single common full-measure subset of each chart. -/
theorem nativeWeakDerivative_zero_tensor_chart_ae {p : ℕ}
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b (0 : Tensor (n := n) (V := V) p) da)
    (q : M) :
    ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      da ((extChartAt (𝓡 n) q).symm z) = 0 := by
  have hcoeff (index : Fin (p + 1) → Fin n) (out : Fin r) :
      ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = 0 := by
    exact nativeWeakDerivative_zero_coefficient_ae F b g A da hda q index out
  have hall : ∀ᵐ z ∂volume, ∀ (index : Fin (p + 1) → Fin n) (out : Fin r),
      z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = 0 :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (hcoeff index))
  filter_upwards [hall] with z hz hzU
  apply nativeTensor_eq_of_chartCoefficient_eq F b da 0 q z hzU
  intro index out
  rw [hz index out hzU, nativeTensorCoefficient_zero_of_mem F b q index out z hzU]

/-- Locality here uses only the actual tensor's value at the same point. -/
theorem nativeTensorCoefficient_congr_at {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M) (z : Model n)
    (h : a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (index : Fin p → Fin n) (out : Fin r) :
    tensorCoefficient F b a q index out z = tensorCoefficient F b c q index out z := by
  simp only [tensorCoefficient, h]

theorem nativeWeakPartial_eq_output_of_zero_at {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (ha : a ((extChartAt (𝓡 n) q).symm z) = 0) :
    weakPartialCoefficient F g A b a da q i index out z =
      tensorCoefficient F b da q (Fin.cases i index) out z := by
  have hzero (j : Fin p → Fin n) (l : Fin r) : tensorCoefficient F b a q j l z = 0 :=
    (nativeTensorCoefficient_congr_at F b a 0 q z ha j l).trans
      (nativeTensorCoefficient_zero_of_mem F b q j l z hz)
  simp only [weakPartialCoefficient, hzero, mul_zero, Finset.sum_const_zero,
    sub_zero, add_zero]

/-- The original weak test identity for a chart-a.e. zero actual input. -/
theorem nativeWeakDerivative_test_identity_of_tensor_chart_ae {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da) (q : M)
    (ha : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = 0)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ chartDomain (n := n) F (V := V) q) :
    (∫ z, test z * tensorCoefficient F b da q (Fin.cases i index) out z) = 0 := by
  have hleft :
      (fun z => test z * tensorCoefficient F b da q (Fin.cases i index) out z) =ᵐ[volume]
      (fun z => weakPartialCoefficient F g A b a da q i index out z * test z) := by
    filter_upwards [ha] with z haz
    by_cases ht : test z = 0
    · simp only [ht, zero_mul, mul_zero]
    · have hz := hsub (subset_tsupport test ht)
      rw [nativeWeakPartial_eq_output_of_zero_at F b g A a da q i index out z hz (haz hz)]
      exact mul_comm _ _
  have hright :
      (fun z => tensorCoefficient F b a q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [ha] with z haz
    by_cases hz : z ∈ chartDomain (n := n) F (V := V) q
    · rw [nativeTensorCoefficient_congr_at F b a 0 q z (haz hz) index out,
        nativeTensorCoefficient_zero_of_mem F b q index out z hz]
      exact zero_mul _
    · have hzsupport : z ∉ tsupport test := fun h => hz (hsub h)
      rw [fderiv_of_notMem_tsupport ℝ hzsupport]
      simp only [ContinuousLinearMap.zero_apply, mul_zero]
  have h := hda.2.2 q i index out test htest hsupp hsub
  rw [integral_congr_ae hright] at h
  rw [integral_congr_ae hleft]
  simpa only [integral_zero, neg_zero] using h

/-- Every full-rank coefficient of the actual weak output vanishes when its
actual input vanishes chart-a.e. The full index stays opaque during scalar
analytic inference and is decomposed only in the already-fixed test identity. -/
theorem nativeWeakDerivative_coefficient_zero_of_tensor_chart_ae {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da) (q : M)
    (ha : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = 0)
    (index : Fin (p + 1) → Fin n) (out : Fin r) :
    ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      tensorCoefficient F b da q index out z = 0 := by
  have hcase : Fin.cases (index 0) (fun j => index j.succ) = index := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  apply nativeLocallyL2_ae_zero_of_test_identity (n := n)
    (chartDomain (n := n) F (V := V) q)
    (nativeWeakChartDomain_isOpen (n := n) F (V := V) q)
    (tensorCoefficient (n := n) F (V := V) b da q index out) (hda.2.1 q index out)
  intro test htest hsupp hsub
  have h := nativeWeakDerivative_test_identity_of_tensor_chart_ae
    F b g A a da hda q ha (index 0) (fun j => index j.succ) out test htest hsupp hsub
  simpa only [hcase] using h

/-- Actual local weak-jet zero propagates to the next actual tensor. -/
theorem nativeWeakDerivative_tensor_zero_of_tensor_chart_ae {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da) (q : M)
    (ha : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = 0) :
    ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      da ((extChartAt (𝓡 n) q).symm z) = 0 := by
  have hcoeff (index : Fin (p + 1) → Fin n) (out : Fin r) :
      ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = 0 := by
    exact nativeWeakDerivative_coefficient_zero_of_tensor_chart_ae F b g A a da hda q ha index out
  have hall : ∀ᵐ z ∂volume, ∀ (index : Fin (p + 1) → Fin n) (out : Fin r),
      z ∈ chartDomain (n := n) F (V := V) q →
        tensorCoefficient F b da q index out z = 0 :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (hcoeff index))
  filter_upwards [hall] with z hz hzU
  apply nativeTensor_eq_of_chartCoefficient_eq F b da 0 q z hzU
  intro index out
  rw [hz index out hzU, nativeTensorCoefficient_zero_of_mem F b q index out z hzU]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
