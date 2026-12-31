import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The prescribed target-frame columns are readouts of the same physical
self-dual fibers almost everywhere. They are recovered from the exact `IY`
identity with finite-measure constant tests; no alternative frame is selected. -/
theorem original_target_frame_columns_have_same_selfdual_two_row
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
    (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
    (targetFrame : ASDGeometry.Complement S.completion →
      EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2
        ((CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) ×
          NativeTwoValue))
    (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)),
    ∀ v : EuclideanSpace ℝ (Fin 12), ∀ᵐ q ∂S.measure,
      (WithLp.ofLp (targetFrame q v)).2 ∈ nativeSelfDualValues S q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY₁ hTY₁ IY targetFrame hRead v
  letI : SigmaFinite S.measure := pro002_same_original_measure_is_sigmaFinite S hGeom
  have hIY (f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure) :
      ∀ᵐ q ∂S.measure,
        (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q ∈
          nativeSelfDualValues S q := by
    apply original_low_target_has_same_selfdual_zero_row S
      (IY f : ASDLinearization.TargetSpace S.measure 1)
    rw [← hTY₁]
    exact (IY f).property
  have hn (n : ℕ) : ∀ᵐ q ∂S.measure, q ∈ spanningSets S.measure n →
      (WithLp.ofLp (targetFrame q v)).2 ∈ nativeSelfDualValues S q := by
    let s := spanningSets S.measure n
    have hs : MeasurableSet s := measurableSet_spanningSets S.measure n
    have hi : MemLp (s.indicator (fun _ : ASDGeometry.Complement S.completion => v)) 2 S.measure :=
      memLp_indicator_const 2 hs v (Or.inr (measure_spanningSets_lt_top S.measure n).ne)
    let f := hi.toLp (s.indicator (fun _ : ASDGeometry.Complement S.completion => v))
    have hf : (fun q => f q) =ᵐ[S.measure]
        s.indicator (fun _ : ASDGeometry.Complement S.completion => v) := hi.coeFn_toLp
    filter_upwards [hIY f, hRead f, hf] with q hmem hread hval
    intro hq
    rw [hval, indicator_of_mem hq] at hread
    have htwo := congrArg (fun z => (WithLp.ofLp z).2) hread
    change (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q =
      (WithLp.ofLp (targetFrame q v)).2 at htwo
    rw [← htwo]
    exact hmem
  filter_upwards [ae_all_iff.2 hn] with q hq
  have hu : q ∈ ⋃ n, spanningSets S.measure n := by
    rw [iUnion_spanningSets]
    trivial
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu
  exact hq n hn

/-- One common conull set suffices for the entire original frame range.
Finite-dimensional linearity extends the finitely many original basis columns. -/
theorem original_target_frame_range_is_in_same_selfdual_fiber_ae :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (targetFrame : ASDGeometry.Complement S.completion →
      EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2
        ((CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) ×
          NativeTwoValue)),
      (∀ v : EuclideanSpace ℝ (Fin 12), ∀ᵐ q ∂S.measure,
        (WithLp.ofLp (targetFrame q v)).2 ∈ nativeSelfDualValues S q) →
      ∀ᵐ q ∂S.measure, ∀ v : EuclideanSpace ℝ (Fin 12),
        (WithLp.ofLp (targetFrame q v)).2 ∈ nativeSelfDualValues S q := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro targetFrame hcol
  let b := PiLp.basisFun 2 ℝ (Fin 12)
  have hb (i : Fin 12) : ∀ᵐ q ∂S.measure,
      (WithLp.ofLp (targetFrame q (b i))).2 ∈ nativeSelfDualValues S q := hcol (b i)
  filter_upwards [ae_all_iff.2 hb] with q hq
  intro v
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let L : EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] NativeTwoValue :=
    (LinearMap.snd ℝ J0 NativeTwoValue).comp
      ((WithLp.linearEquiv 2 ℝ (J0 × NativeTwoValue)).toLinearMap.comp
        (targetFrame q).toLinearMap)
  change L v ∈ nativeSelfDualValues S q
  rw [← b.sum_repr v, map_sum]
  apply (nativeSelfDualValues S q).sum_mem
  intro i _
  rw [map_smul]
  exact (nativeSelfDualValues S q).smul_mem _ (hq i)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
