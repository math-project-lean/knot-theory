import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartFourier
import KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev

/-! Bounded ordinary-chart restrictions of the SAME original completed
covariant jets. The genuine native metric-volume estimate supplies the
operator bound; the canonical weak representative is retained a.e. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
  (index : Fin (tensorRank degree j.val) → Fin 4)
  (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)

def actualCanonicalTensor (v : ActualSobolev S degree k) :
    CovariantTensor S.bundle (tensorRank degree j.val) :=
  (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v).val j

def actualCanonicalChartScalar (v : ActualSobolev S degree k) : Model 4 → ℝ :=
  tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualCanonicalTensor S hS degree k j v) q index out

theorem actualCanonicalTensor_weighted (v : ActualSobolev S degree k) :
    weightedTensor AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualCanonicalTensor S hS degree k j v) = v.val j :=
  originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v j

theorem actualCanonicalTensor_add_ae (v w : ActualSobolev S degree k) :
    ∀ᵐ x ∂S.measure, actualCanonicalTensor S hS degree k j (v+w) x =
      actualCanonicalTensor S hS degree k j v x + actualCanonicalTensor S hS degree k j w x := by
  filter_upwards [Lp.coeFn_add (v.val j) (w.val j)] with x hx
  apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) x one_ne_zero
    (actualCanonicalTensor S hS degree k j (v+w))
    (actualCanonicalTensor S hS degree k j v + actualCanonicalTensor S hS degree k j w)
  rw [weightedTensor_add,actualCanonicalTensor_weighted,actualCanonicalTensor_weighted,
    actualCanonicalTensor_weighted]
  exact hx

theorem actualCanonicalTensor_smul_ae (c : ℝ) (v : ActualSobolev S degree k) :
    ∀ᵐ x ∂S.measure, actualCanonicalTensor S hS degree k j (c • v) x =
      c • actualCanonicalTensor S hS degree k j v x := by
  filter_upwards [Lp.coeFn_smul c (v.val j)] with x hx
  apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) x one_ne_zero
    (actualCanonicalTensor S hS degree k j (c • v))
    (c • actualCanonicalTensor S hS degree k j v)
  rw [weightedTensor_smul,actualCanonicalTensor_weighted,actualCanonicalTensor_weighted]
  exact hx

theorem actualCanonicalChartScalar_add_ae (v w : ActualSobolev S degree k) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      actualCanonicalChartScalar S hS q degree k j index out (v+w) z =
        actualCanonicalChartScalar S hS q degree k j index out v z +
        actualCanonicalChartScalar S hS q degree k j index out w z := by
  have he := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp (actualCanonicalTensor_add_ae S hS degree k j v w) q
  filter_upwards [he] with z hz
  intro hzin
  have heq := hz hzin
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber S.bundle) q
  simp only [actualCanonicalChartScalar,tensorCoefficient]
  rw [←e.continuousLinearMapAt_apply_of_mem ℝ hzin.2,
    ←e.continuousLinearMapAt_apply_of_mem ℝ hzin.2,
    ←e.continuousLinearMapAt_apply_of_mem ℝ hzin.2,heq]
  simp only [ContinuousMultilinearMap.add_apply,map_add,Finsupp.add_apply]

theorem actualCanonicalChartScalar_smul_ae (c : ℝ) (v : ActualSobolev S degree k) :
    ∀ᵐ z ∂volume, z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      actualCanonicalChartScalar S hS q degree k j index out (c • v) z =
        c * actualCanonicalChartScalar S hS q degree k j index out v z := by
  have he := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp (actualCanonicalTensor_smul_ae S hS degree k j c v) q
  filter_upwards [he] with z hz
  intro hzin
  have heq := hz hzin
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber S.bundle) q
  simp only [actualCanonicalChartScalar,tensorCoefficient]
  rw [←e.continuousLinearMapAt_apply_of_mem ℝ hzin.2,
    ←e.continuousLinearMapAt_apply_of_mem ℝ hzin.2,heq]
  simp only [ContinuousMultilinearMap.smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem actualCanonicalChartScalar_localFourierSobolev
    (v : ActualSobolev S degree k) (ell : ℕ) (hj : j.val+ell ≤ k) :
    nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualCanonicalChartScalar S hS q degree k j index out v) (ell : ℝ) :=
  originalSobolev_canonical_coefficient_localFourierSobolev S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k
    v q ell j hj index out

theorem actualCanonicalChartScalar_memLp
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (v : ActualSobolev S degree k) :
    MemLp (actualCanonicalChartScalar S hS q degree k j index out v) 2 (volume.restrict P) :=
  (actualCanonicalChartScalar_localFourierSobolev S hS q degree k j index out v 0
    (by have h := j.isLt; omega)).1 P hP hPU

theorem actualCanonicalChartScalar_eLpNorm_bound
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : ActualSobolev S degree k,
      eLpNorm (actualCanonicalChartScalar S hS q degree k j index out v) 2 (volume.restrict P) ≤
        C * eLpNorm (v.val j) 2 S.measure := by
  obtain ⟨C,hC,hbound⟩ := nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
    S.completion S.metricData.metric S.measure S.bundle S.adjoint hS.volume
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
    (tensorRank degree j.val) P hP hPU
  refine ⟨C,hC,?_⟩
  intro v
  have hm := (Lp.memLp (v.val j)).aestronglyMeasurable
  rw [←actualCanonicalTensor_weighted S hS degree k j v] at hm
  have hb := hbound (actualCanonicalTensor S hS degree k j v) index out hm
    (actualCanonicalChartScalar_memLp S hS q degree k j index out P hP hPU v).aestronglyMeasurable
  have hg := hb.trans (_root_.mul_le_mul_right
    (eLpNorm_mono_measure _ Measure.restrict_le_self) C)
  simpa only [actualCanonicalChartScalar,actualCanonicalTensor_weighted] using hg

#print axioms actualCanonicalChartScalar_add_ae
#print axioms actualCanonicalChartScalar_smul_ae
#print axioms actualCanonicalChartScalar_eLpNorm_bound

end KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
end
