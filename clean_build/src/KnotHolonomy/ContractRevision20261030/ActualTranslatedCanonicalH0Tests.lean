import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalCoreLimit
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

/-!
SOURCE_ONLY: not elaborated, compiled, or kernel checked.

The literal translated canonical H0 tensor defines a bounded linear
readout on each compact full normal-cover subset of the actual product
tail. Its linearity and physical readback are almost-everywhere facts
transported by the actual translated parameter map, not pointwise
identifications of arbitrary representatives.

The original global H0 estimate is used here only for continuity of
compact-test pairings and the original pair-core dense limit. It is not
the localized quantitative right-hand side to be summed over translated
patches; that separate right-hand side is retained in
ActualTranslatedCanonicalRestrictedEnergy. No higher jet of an H0 pair
value occurs in this file.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalH0Tests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeCovariantCalculus NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains (PhysicalRealization)
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualCanonicalChartLinear
open ActualTranslatedNormalTensorJet ActualTranslatedNormalAEPullback ActualTranslatedNormalCoreLimit
open KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)

abbrev actualTranslatedCanonicalH0Tensor (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS p 0 0 v)

variable (P : Set (Model 4)) (hP : IsCompact P)
  (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ P → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ P → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hS hP hsub hend ht in
theorem actualTranslatedCanonicalH0Tensor_memLp (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) :
    MemLp (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v)
      2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalPhysical_translatedNormal_compact_L2_uniform
    S hS side anchor q0 s P hP hsub hend ht p 0
  exact (hbound c hc v (actualCanonicalTensor S hS p 0 0 v)
    (actualCanonicalH0_physical S hS p v)).1

include hS hP hsub hend ht in
theorem actualTranslatedCanonicalH0Tensor_physical_ae (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T) :
    actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v =ᵐ[volume.restrict P]
      actualTranslatedNormalTensor S side anchor c hc q0 s T := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have he := actualTranslatedNormalBase_ae_comp S hS side anchor q0 s P hP hsub hend ht c hc _
    (actualCanonicalH0_eq_physical_ae S hS p v T hT)
  filter_upwards [he] with z hz
  unfold actualTranslatedCanonicalH0Tensor actualTranslatedNormalTensor
  rw [hz]

include hS hP hsub hend ht in
private theorem translatedH0_add_ae (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v w : OriginalTensorSobolevModule S p 0) :
    actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p (v+w) =ᵐ[volume.restrict P]
      actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v +
        actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have he := actualTranslatedNormalBase_ae_comp S hS side anchor q0 s P hP hsub hend ht c hc _
    (actualCanonicalTensor_add_ae S hS p 0 0 v w)
  filter_upwards [he] with z hz
  apply ContinuousMultilinearMap.ext
  intro b
  let q := nativeTranslatedCoverBase S side anchor c hc q0 s z
  let args := fun j : Fin p => actualParameterTangent S.completion
    (nativeTranslatedCoverBase S side anchor c hc q0 s) z (b j)
  change actualTranslatedNormalFiberMap S side anchor c hc q0 s z
      (actualCanonicalTensor S hS p 0 0 (v+w) q args) =
    actualTranslatedNormalFiberMap S side anchor c hc q0 s z
      (actualCanonicalTensor S hS p 0 0 v q args) +
    actualTranslatedNormalFiberMap S side anchor c hc q0 s z
      (actualCanonicalTensor S hS p 0 0 w q args)
  rw [hz]
  simp only [ContinuousMultilinearMap.add_apply,map_add,q]

include hS hP hsub hend ht in
private theorem translatedH0_smul_ae (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (a : ℝ) (v : OriginalTensorSobolevModule S p 0) :
    actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p (a • v) =ᵐ[volume.restrict P]
      a • actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have he := actualTranslatedNormalBase_ae_comp S hS side anchor q0 s P hP hsub hend ht c hc _
    (actualCanonicalTensor_smul_ae S hS p 0 0 a v)
  filter_upwards [he] with z hz
  apply ContinuousMultilinearMap.ext
  intro b
  let q := nativeTranslatedCoverBase S side anchor c hc q0 s z
  let args := fun j : Fin p => actualParameterTangent S.completion
    (nativeTranslatedCoverBase S side anchor c hc q0 s) z (b j)
  change actualTranslatedNormalFiberMap S side anchor c hc q0 s z
      (actualCanonicalTensor S hS p 0 0 (a • v) q args) =
    a • actualTranslatedNormalFiberMap S side anchor c hc q0 s z
      (actualCanonicalTensor S hS p 0 0 v q args)
  rw [hz]
  simp only [ContinuousMultilinearMap.smul_apply,map_smul,q]

private def translatedH0Lp (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
      2 (volume.restrict P) :=
  (actualTranslatedCanonicalH0Tensor_memLp S hS side anchor q0 s P hP hsub hend ht c hc p v).toLp
    (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v)

private theorem translatedH0Lp_ae (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) :
    (translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p v : Model 4 → _)
      =ᵐ[volume.restrict P] actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v :=
  MemLp.coeFn_toLp _

private def translatedH0Linear (c : ℝ) (hc : 0 ≤ c) (p : ℕ) :
    OriginalTensorSobolevModule S p 0 →ₗ[ℝ]
      Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
        2 (volume.restrict P) where
  toFun := translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p
  map_add' v w := by
    apply Lp.ext
    filter_upwards [translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p (v+w),
      translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p v,
      translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p w,
      translatedH0_add_ae S hS side anchor q0 s P hP hsub hend ht c hc p v w,
      Lp.coeFn_add (translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p v)
        (translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p w)]
      with z hvw hv hw hadd hlp
    simp only [Pi.add_apply] at hadd hlp
    rw [hvw,hlp,hv,hw]
    exact hadd
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p (a • v),
      translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p v,
      translatedH0_smul_ae S hS side anchor q0 s P hP hsub hend ht c hc p a v,
      Lp.coeFn_smul a (translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p v)]
      with z hav hv hsmul hlp
    simp only [Pi.smul_apply] at hsmul hlp
    simp only [RingHom.id_apply]
    rw [hav,hlp,hv]
    exact hsmul

private theorem translatedH0Linear_exists_bound (c : ℝ) (hc : 0 ≤ c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : OriginalTensorSobolevModule S p 0,
      ‖translatedH0Linear S hS side anchor q0 s P hP hsub hend ht c hc p v‖ ≤ C * ‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalPhysical_translatedNormal_compact_L2_uniform
    S hS side anchor q0 s P hP hsub hend ht p 0
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro v
  have hb := (hbound c hc v (actualCanonicalTensor S hS p 0 0 v)
    (actualCanonicalH0_physical S hS p v)).2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne (enorm_ne_top (x := v.val))) hb
  change ‖translatedH0Lp S hS side anchor q0 s P hP hsub hend ht c hc p v‖ ≤ C.toReal * ‖v.val‖
  rw [translatedH0Lp,Lp.norm_toLp]
  simpa only [actualTranslatedCanonicalH0Tensor,ENNReal.toReal_mul,toReal_enorm] using hr

def actualTranslatedCanonicalH0Map (c : ℝ) (hc : 0 ≤ c) (p : ℕ) :
    OriginalTensorSobolevModule S p 0 →L[ℝ]
      Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
        2 (volume.restrict P) :=
  (translatedH0Linear S hS side anchor q0 s P hP hsub hend ht c hc p).mkContinuous
    (Classical.choose (translatedH0Linear_exists_bound S hS side anchor q0 s P hP hsub hend ht c hc p))
    (Classical.choose_spec (translatedH0Linear_exists_bound S hS side anchor q0 s P hP hsub hend ht c hc p)).2

theorem actualTranslatedCanonicalH0Map_ae (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) :
    (actualTranslatedCanonicalH0Map S hS side anchor q0 s P hP hsub hend ht c hc p v : Model 4 → _)
      =ᵐ[volume.restrict P] actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v :=
  translatedH0Lp_ae S hS side anchor q0 s P hP hsub hend ht c hc p v

variable (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
  (C : (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →L[ℝ] ℝ)

def actualTranslatedCanonicalH0ScalarMap :
    OriginalTensorSobolevModule S p 0 →L[ℝ] Lp ℝ 2 (volume.restrict P) :=
  (C.compLpL 2 (volume.restrict P)).comp
    (actualTranslatedCanonicalH0Map S hS side anchor q0 s P hP hsub hend ht c hc p)

theorem actualTranslatedCanonicalH0ScalarMap_ae (v : OriginalTensorSobolevModule S p 0) :
    (actualTranslatedCanonicalH0ScalarMap S hS side anchor q0 s P hP hsub hend ht c hc p C v :
      Model 4 → ℝ) =ᵐ[volume.restrict P]
        fun z => C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z) := by
  filter_upwards [C.coeFn_compLpL
      (actualTranslatedCanonicalH0Map S hS side anchor q0 s P hP hsub hend ht c hc p v),
    actualTranslatedCanonicalH0Map_ae S hS side anchor q0 s P hP hsub hend ht c hc p v]
    with z hz hv
  exact hz.trans (congrArg C hv)

include hS hP hsub hend ht in
theorem actualTranslatedCanonicalH0_testPairing_integrable
    (v : OriginalTensorSobolevModule S p 0)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Integrable (fun z => C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z)*test z) := by
  letI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict P) :=
    isFiniteMeasure_restrict.mpr hP.measure_lt_top.ne
  have hf : IntegrableOn
      (fun z => C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z)) P volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (C.comp_memLp' (actualTranslatedCanonicalH0Tensor_memLp S hS
        side anchor q0 s P hP hsub hend ht c hc p v))
  apply (hf.mul_continuousOn htest hP).integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [hsupport z hz,mul_zero]

include hS hP hsub hend ht in
theorem actualTranslatedCanonicalH0_testPairing_continuous
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun v : OriginalTensorSobolevModule S p 0 =>
      ∫ z, C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z)*test z) := by
  let htestLp := nativeContinuousOn_compact_memLp P hP test htest
  have he (v : OriginalTensorSobolevModule S p 0) :
      inner ℝ
        (actualTranslatedCanonicalH0ScalarMap S hS side anchor q0 s P hP hsub hend ht c hc p C v)
        (htestLp.toLp test) =
      ∫ z, C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z)*test z := by
    let hf := C.comp_memLp' (actualTranslatedCanonicalH0Tensor_memLp S hS
      side anchor q0 s P hP hsub hend ht c hc p v)
    have hv : actualTranslatedCanonicalH0ScalarMap S hS side anchor q0 s P hP hsub hend ht c hc p C v =
        hf.toLp (fun z => C (actualTranslatedCanonicalH0Tensor S hS side anchor q0 s c hc p v z)) := by
      apply Lp.ext
      exact (actualTranslatedCanonicalH0ScalarMap_ae S hS side anchor q0 s P hP hsub hend ht c hc p C v).trans
        (MemLp.coeFn_toLp hf).symm
    rw [hv,nativeL2Pairing_toLp_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hsupport z hz,mul_zero])
  have hcont : Continuous (fun v : OriginalTensorSobolevModule S p 0 =>
      inner ℝ
        (actualTranslatedCanonicalH0ScalarMap S hS side anchor q0 s P hP hsub hend ht c hc p C v)
        (htestLp.toLp test)) :=
    (actualTranslatedCanonicalH0ScalarMap S hS side anchor q0 s P hP hsub hend ht c hc p C).continuous.inner
      continuous_const
  simpa only [he] using hcont

#print axioms actualTranslatedCanonicalH0Tensor_memLp
#print axioms actualTranslatedCanonicalH0Tensor_physical_ae
#print axioms actualTranslatedCanonicalH0Map_ae
#print axioms actualTranslatedCanonicalH0ScalarMap_ae
#print axioms actualTranslatedCanonicalH0_testPairing_integrable
#print axioms actualTranslatedCanonicalH0_testPairing_continuous

end KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalH0Tests
end
