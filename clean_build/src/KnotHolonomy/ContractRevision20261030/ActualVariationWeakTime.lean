import KnotHolonomy.ContractRevision20261030.ActualVariationNativeGraph
import KnotHolonomy.ContractRevision20261029.NativeL2SpatialTimeTests
import KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
import KnotHolonomy.ContractRevision20261029.NativeConeHilbertSeparable

/-! The genuine weak time derivative of the SAME full original core
variation in the SAME original boundary Hilbert space. The actual scalar
sign is retained. Arbitrary fixed spatial L2 tests are admitted directly
by the already verified positive-time integration-by-parts theorem;
no spatial differentiability or boundary-domain assumption is imposed
on the test vector. SOURCE_ONLY until a matching kernel-on receipt exists.

This supplies the time and graph sides of the original end equation.
It does not itself supply the weighted physical output identity, global
slab estimate, physical adjoint identification, Fredholmness or index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualVariationWeakTime
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeFredholm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorReadout ActualEndTensorRealTime ActualWeakCurvatureTimeDerivative
open ActualEndSmoothTestReadout ActualEndNativeTestCore
open PositiveTimeWeakIntegration L2WeakPairingLimit ProductL2SeparatedTests
open ProductL2SliceHilbert ProductL2SliceNorm NativeL2SpatialTimeTests
open NativeConeHilbertSeparable
open KnotHolonomy.ContractRevision20261030
open ActualVariationSliceBounds ActualVariationNativeGraph

section SameSlice
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (mu : Measure X) [SFinite mu]

/-- Only the SAME pointwise smooth core and its actual product-L2
derivative enter this direction. The fixed spatial test is arbitrary L2. -/
theorem positiveTimeL2Slice_weak_derivative
    (f d : X × Completion.PositiveTime → V)
    (hf : MemLp f 2 (mu.prod nativeEndTailTimeMeasure))
    (hd : MemLp d 2 (mu.prod nativeEndTailTimeMeasure))
    (hTime : ∀ (x : X) (t : Completion.PositiveTime), 1 < t.val →
      HasDerivAt (positiveTimeExtension (fun s => f (x,s))) (d (x,t)) t.val)
    (xi : Lp V 2 mu) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val * inner ℝ (productL2Slice mu f t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val * inner ℝ (productL2Slice mu d t) xi)
      nativeEndTailTimeMeasure ∧
    -(∫ t, deriv h t.val * inner ℝ (productL2Slice mu f t) xi
        ∂nativeEndTailTimeMeasure) =
      ∫ t, h t.val * inner ℝ (productL2Slice mu d t) xi
        ∂nativeEndTailTimeMeasure := by
  let eta := nativeEndTailTimeMeasure
  have hhm : MemLp (fun t : Completion.PositiveTime => h t.val) 2 eta :=
    originalTime_tail_memLp hh.continuous hhc
  have hdm : MemLp (fun t : Completion.PositiveTime => deriv h t.val) 2 eta :=
    originalTime_tail_memLp (hh.continuous_deriv (by simp)) hhc.deriv
  have htest := separatedL2_memLp mu eta (Lp.memLp xi) hhm
  have htestD := separatedL2_memLp mu eta (Lp.memLp xi) hdm
  have hiF := memLp_two_inner_integrable (mu.prod eta) hf htestD
  have hiD := memLp_two_inner_integrable (mu.prod eta) hd htest
  have hw := positiveTime_product_weak_derivative mu f d hf hd hTime
    (fun p : X × ℝ => h p.2 • xi p.1)
    (fun p : X × ℝ => deriv h p.2 • xi p.1) htest htestD
    (fun x t => ((hh.differentiable (by simp) t).hasDerivAt.smul_const (xi x)))
    (by
      intro x
      apply (closure_minimal ?_ (isClosed_tsupport h)).trans hTail
      intro t ht
      apply subset_tsupport h
      intro hz
      exact ht (by simp only [hz,zero_smul]))
  have hFt : Integrable (fun t => deriv h t.val *
      (∫ x, inner ℝ (f (x,t)) (xi x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hiF.integral_prod_right
  have hDt : Integrable (fun t => h t.val *
      (∫ x, inner ℝ (d (x,t)) (xi x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hiD.integral_prod_right
  have heF : (fun t => deriv h t.val * inner ℝ (productL2Slice mu f t) xi) =ᵐ[eta]
      (fun t => deriv h t.val * (∫ x, inner ℝ (f (x,t)) (xi x) ∂mu)) := by
    filter_upwards [productL2Slice_inner_ae mu eta hf xi] with t ht
    rw [ht]
  have heD : (fun t => h t.val * inner ℝ (productL2Slice mu d t) xi) =ᵐ[eta]
      (fun t => h t.val * (∫ x, inner ℝ (d (x,t)) (xi x) ∂mu)) := by
    filter_upwards [productL2Slice_inner_ae mu eta hd xi] with t ht
    rw [ht]
  refine ⟨hFt.congr heF.symm,hDt.congr heD.symm,?_⟩
  rw [integral_congr_ae heF,integral_congr_ae heD]
  rw [integral_prod_symm _ hiD,integral_prod_symm _ hiF] at hw
  simp only [real_inner_smul_right,integral_const_mul] at hw
  exact hw.symm

theorem productL2Slice_memLp_two [CompleteSpace V]
    [TopologicalSpace.SeparableSpace (Lp V 2 mu)]
    {f : X × Completion.PositiveTime → V}
    (hf : MemLp f 2 (mu.prod nativeEndTailTimeMeasure)) :
    MemLp (productL2Slice mu f) 2 nativeEndTailTimeMeasure := by
  apply (productSliceL2Norm_memLp_two mu nativeEndTailTimeMeasure hf).mono'
    (productL2Slice_aestronglyMeasurable mu nativeEndTailTimeMeasure hf)
  filter_upwards [productL2Slice_norm_ae mu nativeEndTailTimeMeasure hf,
    productSliceL2Norm_eq_lpNorm_ae mu nativeEndTailTimeMeasure hf] with t ht he
  exact (ht.trans he.symm).le
end SameSlice

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualVariationSign (side : Bool) (j : Fin 4) : ℝ :=
  Fin.cases (if side then 1 else -1) (fun _ => 1) j

def actualCoreVariationReadout (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) : NativeEndProduct K side → RealForm :=
  actualEndSignedTestReadout S.bundle nu z0 (if side then 1 else -1) side b.val.val

theorem actualCoreVariationReadout_coordinate (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (j : Fin 4) :
    actualCoreVariationReadout S k b z0 side p j =
      actualVariationSign side j • actualEndTensorComponent S b.val.val z0 side (fun _ => j) p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (NativeEndTranslation.nativeOpenEnd_offAxis_iff S.completion side
    (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := NativeProductEndTangentBasis.actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let L := NativeProductEndAdjointFrame.nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  refine Fin.cases ?_ (fun i => ?_) j
  · change (if side then (1 : ℝ) else -1) • L (oneFormLinear b.val.val q (e 0)) =
      (if side then (1 : ℝ) else -1) • L (b.val.val q (fun _ => e 0))
    rw [oneFormLinear_apply]
  · change L (oneFormLinear b.val.val q (e i.succ)) =
      (1 : ℝ) • L (b.val.val q (fun _ => e i.succ))
    rw [oneFormLinear_apply,one_smul]

theorem actualCoreVariationReadout_eq_slice (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) :
    actualCoreVariationReadout S k b z0 side p =
      fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (actualCoreVariationSmoothSlice S k b
          (if side then 1 else -1) side anchor p.2)) p.1 :=
  actualEndSignedTestReadout_slice S.bundle S.adjoint nu z0
    (if side then 1 else -1) side anchor b.val.val b.val.property.1 p.2 p.1

def actualCoreVariationTimeReadout (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (fun j : Fin 4 => actualVariationSign side j •
    actualEndTensorComponent S (originalCoreCovariantDerivative S hS 1 k b).val.val
      z0 side (Fin.cases 0 (fun _ => j)) p)

include hS in
theorem actualCoreVariationReadout_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationReadout S k b z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_piLp_iff.mpr
  intro j
  simp_rw [actualCoreVariationReadout_coordinate]
  exact (originalCore_endTensorComponent_memLp_two S hS 1 k b z0 side
    (fun _ => j)).const_smul (actualVariationSign side j)

include hS in
set_option backward.isDefEq.respectTransparency true in
theorem actualCoreVariationTimeReadout_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationTimeReadout S hS k b z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let D : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k := originalCoreCovariantDerivative S hS 1 k b
  apply memLp_piLp_iff.mpr
  intro j
  change MemLp (fun p : NativeEndProduct K side => actualVariationSign side j •
    actualEndTensorComponent S D.val.val
      z0 side (Fin.cases 0 (fun _ => j)) p) 2
    (nativeProductEndTailMeasure K (nu : ℝ) side)
  have hD := originalCore_endTensorComponent_memLp_two S hS 2 k D z0 side
    (Fin.cases 0 (fun _ : Fin 1 => j))
  exact hD.const_smul (actualVariationSign side j)

include hS in
/-- Literal ordinary derivative of the full signed original readout,
with the SAME original covariant derivative core in its first time slot. -/
theorem actualCoreVariationReadout_hasDerivAt (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (x : Complement (ASDGeometry.endKnot (K := K) side))
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    HasDerivAt (positiveTimeExtension (fun s => actualCoreVariationReadout S (k+1) b z0 side (x,s)))
      (actualCoreVariationTimeReadout S hS k b z0 side (x,t)) t.val := by
  let anchor : physicalEndOpen S.completion side :=
    ⟨nativeProductEndPoint S.completion side (x,t),⟨(x.val,t),rfl⟩⟩
  let f := fun s : ℝ => fun j : Fin 4 => actualVariationSign side j •
    actualEndTensorRealComponent S b.val.val z0 side (fun _ => j) x s
  let df := fun j : Fin 4 => actualVariationSign side j •
    actualEndTensorComponent S (originalCoreCovariantDerivative S hS 1 k b).val.val
      z0 side (Fin.cases 0 (fun _ => j)) (x,t)
  have hf : HasDerivAt f df t.val := by
    apply hasDerivAt_pi.mpr
    intro j
    exact (actualEndTensorRealComponent_hasDerivAt S hS b.val.val b.val.property.1
      z0 side anchor (fun _ => j) (x,t) ht).const_smul (actualVariationSign side j)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm
  have hv := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t.val hf
  apply hv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds t.property] with s hs
  let st : Completion.PositiveTime := ⟨s,hs⟩
  rw [show s = st.val from rfl,positiveTimeExtension_atPositive]
  apply PiLp.ext
  intro j
  change actualCoreVariationReadout S (k+1) b z0 side (x,st) j =
    actualVariationSign side j • actualEndTensorRealComponent S b.val.val z0 side (fun _ => j) x st.val
  rw [actualCoreVariationReadout_coordinate]
  exact congrArg (fun v : HilbertSU2 => actualVariationSign side j • v)
    (actualEndTensorRealComponent_atPositive S b.val.val z0 side (fun _ => j) (x,st)).symm

def actualCoreVariationHilbert (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) : Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualCoreVariationReadout S k b z0 side)

def actualCoreVariationTimeHilbert (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) : Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualCoreVariationTimeReadout S hS k b z0 side)

def actualCoreVariationHessianHilbert (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) : Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualVariationHessianReadout S hS k b z0 side)

include hS in
theorem actualCoreVariationHilbert_fields_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationHilbert S (k+1) b z0 side) 2 nativeEndTailTimeMeasure ∧
    MemLp (actualCoreVariationTimeHilbert S hS k b z0 side) 2 nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  exact ⟨productL2Slice_memLp_two _ (actualCoreVariationReadout_memLp_two S hS (k+1) b z0 side),
    productL2Slice_memLp_two _ (actualCoreVariationTimeReadout_memLp_two S hS k b z0 side)⟩

include hS in
theorem actualCoreVariationHessianHilbert_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationHessianHilbert S hS k b z0 side) 2 nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  exact productL2Slice_memLp_two _ (actualVariationHessianReadout_memLp_two S hS k b z0 side)

include hS in
/-- The same literal L2 slices used for weak time differentiation belong
to the original minimal graph almost everywhere; no domain is replaced. -/
theorem actualCoreVariationHilbert_graph_ae (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      (actualCoreVariationHilbert S (k+1) b z0 side t,
        actualCoreVariationHessianHilbert S hS k b z0 side t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  apply Filter.Eventually.mono
    (actualCoreVariation_native_minimal_ae S hS k b z0 side anchor)
  intro t ht
  have hvalue : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (actualCoreVariationSmoothSlice S (k+1) b
        (if side then 1 else -1) side anchor t)) := Classical.choose ht.2
  have houtput : MemLp (fun x => actualVariationHessianReadout S hS k b z0 side (x,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :=
    Classical.choose (Classical.choose_spec ht.2)
  have hgraph := Classical.choose_spec (Classical.choose_spec ht.2)
  have hinput : MemLp (fun x => actualCoreVariationReadout S (k+1) b z0 side (x,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) := by
    exact (memLp_congr_ae (Filter.Eventually.of_forall (fun x =>
      actualCoreVariationReadout_eq_slice S (k+1) b z0 side anchor (x,t)))).mpr hvalue
  have he : actualCoreVariationHilbert S (k+1) b z0 side t =
      toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (actualCoreVariationSmoothSlice S (k+1) b
          (if side then 1 else -1) side anchor t)) hvalue := by
    rw [actualCoreVariationHilbert,productL2Slice_eq _ hinput]
    apply Lp.ext
    filter_upwards [hinput.coeFn_toLp,hvalue.coeFn_toLp] with x hx hy
    exact hx.trans ((actualCoreVariationReadout_eq_slice S (k+1) b z0 side anchor (x,t)).trans hy.symm)
  rw [he,actualCoreVariationHessianHilbert,productL2Slice_eq _ houtput]
  exact hgraph

include hS in
/-- Weak time differentiation in the original H against every fixed
original H test, chosen after this same derivative and variation. -/
theorem actualCoreVariationHilbert_weak_time (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val * inner ℝ (actualCoreVariationHilbert S (k+1) b z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val * inner ℝ (actualCoreVariationTimeHilbert S hS k b z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    -(∫ t, deriv h t.val * inner ℝ (actualCoreVariationHilbert S (k+1) b z0 side t) xi
        ∂nativeEndTailTimeMeasure) =
      ∫ t, h t.val * inner ℝ (actualCoreVariationTimeHilbert S hS k b z0 side t) xi
        ∂nativeEndTailTimeMeasure :=
  positiveTimeL2Slice_weak_derivative
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualCoreVariationReadout S (k+1) b z0 side)
    (actualCoreVariationTimeReadout S hS k b z0 side)
    (actualCoreVariationReadout_memLp_two S hS (k+1) b z0 side)
    (actualCoreVariationTimeReadout_memLp_two S hS k b z0 side)
    (actualCoreVariationReadout_hasDerivAt S hS k b z0 side) xi h hh hhc hTail

#print axioms positiveTimeL2Slice_weak_derivative
#print axioms productL2Slice_memLp_two
#print axioms actualCoreVariationReadout_coordinate
#print axioms actualCoreVariationReadout_eq_slice
#print axioms actualCoreVariationReadout_memLp_two
#print axioms actualCoreVariationTimeReadout_memLp_two
#print axioms actualCoreVariationReadout_hasDerivAt
#print axioms actualCoreVariationHilbert_fields_memLp_two
#print axioms actualCoreVariationHessianHilbert_memLp_two
#print axioms actualCoreVariationHilbert_graph_ae
#print axioms actualCoreVariationHilbert_weak_time
end KnotHolonomy.ContractRevision20261030.ActualVariationWeakTime
end
