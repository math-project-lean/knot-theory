import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same actual canonical chart coefficient has a bounded REAL L2
restriction on each genuine compact chart subset, including at order
zero. Its literal compact-test integral is consequently continuous.

This is the narrow continuity interface for taking the original smooth
core's actual weak rows to the closed value/output pair. It adds no H1,
new smoothness of rough fields, or weak equation as a final assumption.
All metric-volume bounds come from ActualCanonicalChartLinear.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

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
  (P : Set (Model 4)) (hP : IsCompact P)
  (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)

def actualCanonicalChartLp (v : ActualSobolev S degree k) :
    Lp ℝ 2 (volume.restrict P) :=
  (actualCanonicalChartScalar_memLp S hS q degree k j index out P hP hPU v).toLp
    (actualCanonicalChartScalar S hS q degree k j index out v)

theorem actualCanonicalChartLp_ae (v : ActualSobolev S degree k) :
    (actualCanonicalChartLp S hS q degree k j index out P hP hPU v : Model 4 → ℝ)
      =ᵐ[volume.restrict P] actualCanonicalChartScalar S hS q degree k j index out v :=
  MemLp.coeFn_toLp _

def actualCanonicalChartL2Linear : ActualSobolev S degree k →ₗ[ℝ]
    Lp ℝ 2 (volume.restrict P) where
  toFun := actualCanonicalChartLp S hS q degree k j index out P hP hPU
  map_add' v w := by
    apply Lp.ext
    filter_upwards [actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU (v+w),
      actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU v,
      actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU w,
      ae_restrict_mem hP.measurableSet,
      ae_restrict_of_ae (actualCanonicalChartScalar_add_ae S hS q degree k j index out v w),
      Lp.coeFn_add (actualCanonicalChartLp S hS q degree k j index out P hP hPU v)
        (actualCanonicalChartLp S hS q degree k j index out P hP hPU w)]
      with z hvw hv hw hz hadd hlp
    simp only [Pi.add_apply] at hlp
    rw [hvw,hlp,hv,hw,hadd (hPU hz)]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU (c • v),
      actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU v,
      ae_restrict_mem hP.measurableSet,
      ae_restrict_of_ae (actualCanonicalChartScalar_smul_ae S hS q degree k j index out c v),
      Lp.coeFn_smul c (actualCanonicalChartLp S hS q degree k j index out P hP hPU v)]
      with z hcv hv hz hsmul hlp
    simp only [Pi.smul_apply] at hlp
    simp only [RingHom.id_apply]
    rw [hcv,hlp,hv,hsmul (hPU hz)]
    rfl

theorem actualCanonicalChartL2Linear_exists_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ActualSobolev S degree k,
      ‖actualCanonicalChartL2Linear S hS q degree k j index out P hP hPU v‖ ≤ C*‖v‖ := by
  obtain ⟨C,hC,hbound⟩ := actualCanonicalChartScalar_eLpNorm_bound
    S hS q degree k j index out P hP hPU
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro v
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.memLp (v.val j)).ne) (hbound v)
  change ‖actualCanonicalChartLp S hS q degree k j index out P hP hPU v‖ ≤ _
  rw [actualCanonicalChartLp,Lp.norm_toLp]
  calc
    _ ≤ C.toReal*‖v.val j‖ := by simpa only [ENNReal.toReal_mul,Lp.norm_def] using hr
    _ ≤ C.toReal*‖v‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v.val j)
      ENNReal.toReal_nonneg

def actualCanonicalChartL2Map : ActualSobolev S degree k →L[ℝ]
    Lp ℝ 2 (volume.restrict P) :=
  (actualCanonicalChartL2Linear S hS q degree k j index out P hP hPU).mkContinuous
    (Classical.choose (actualCanonicalChartL2Linear_exists_bound S hS q degree k j index out P hP hPU))
    (Classical.choose_spec (actualCanonicalChartL2Linear_exists_bound S hS q degree k j index out P hP hPU)).2

theorem actualCanonicalChartL2Map_ae (v : ActualSobolev S degree k) :
    (actualCanonicalChartL2Map S hS q degree k j index out P hP hPU v : Model 4 → ℝ)
      =ᵐ[volume.restrict P] actualCanonicalChartScalar S hS q degree k j index out v :=
  actualCanonicalChartLp_ae S hS q degree k j index out P hP hPU v

include hP hPU in
/-- The test may already contain the original smooth principal, lower,
or density coefficient. Only its actual compact support is used. -/
theorem actualCanonicalChart_testPairing_continuous
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun v : ActualSobolev S degree k =>
      ∫ z, actualCanonicalChartScalar S hS q degree k j index out v z*test z) := by
  let ht := nativeContinuousOn_compact_memLp P hP test htest
  have he (v : ActualSobolev S degree k) :
      inner ℝ (actualCanonicalChartL2Map S hS q degree k j index out P hP hPU v)
        (ht.toLp test) =
      ∫ z, actualCanonicalChartScalar S hS q degree k j index out v z*test z := by
    change inner ℝ
      ((actualCanonicalChartScalar_memLp S hS q degree k j index out P hP hPU v).toLp
        (actualCanonicalChartScalar S hS q degree k j index out v)) (ht.toLp test) = _
    rw [nativeL2Pairing_toLp_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hsupport z hz,mul_zero])
  have hc : Continuous (fun v : ActualSobolev S degree k =>
      inner ℝ (actualCanonicalChartL2Map S hS q degree k j index out P hP hPU v)
        (ht.toLp test)) :=
    (actualCanonicalChartL2Map S hS q degree k j index out P hP hPU).continuous.inner
      continuous_const
  simpa only [he] using hc

#print axioms actualCanonicalChartL2Linear_exists_bound
#print axioms actualCanonicalChartL2Map_ae
#print axioms actualCanonicalChart_testPairing_continuous
end KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map
end
