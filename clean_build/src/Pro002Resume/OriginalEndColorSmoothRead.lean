import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import Pro002Resume.OriginalEndSmoothMap

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndColorSmoothRead

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

/-- The literal actual end map always lies in the original end framing.
Only the two framing-coverage fields already in the original bundle are used. -/
theorem actualEndMap_lies_in_original_end_framing
    (E : ASDSectors.FramedSU2Bundle disk G) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    (actualEndMap G side p).val ∈ (if side = true then E.outer else E.inner).baseSet := by
  letI := G.ambientCharts
  cases side with
  | false =>
    change Completion.innerOpenEnd disk (p.1.val,p.2) ∈ E.inner.baseSet
    exact E.inner_end ⟨_,rfl⟩
  | true =>
    change Completion.outerOpenEnd disk (p.1.val,p.2) ∈ E.outer.baseSet
    exact E.outer_end ⟨_,rfl⟩

variable {N EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [ChartedSpace HN N]

/-- The original endpoint color is smooth on any smooth map into the native
adjoint bundle whose base point is in the original end framing. The source
may be a boundary or its tangent bundle; it need not be a global section over
the four-dimensional complement. -/
theorem original_end_color_of_native_smooth_map_at
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : N → ASDGeometry.Complement G) (s : ∀ x, ASDAdjoint.Fiber E (q x)) (x : N),
      ContMDiffAt IN ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨q y,s y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x →
      (q x).val ∈ (if side = true then E.outer else E.inner).baseSet →
      ContMDiffAt IN 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
        (fun y => AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient E side (q y) (s y))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q s x hs hend
  let a := q x
  let tr := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have hbase : a ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ a
  have hS := (Bundle.contMDiffAt_totalSpace (IB := 𝓡 4)
    (F := ASDAdjoint.AdjointModel) (E := ASDAdjoint.Fiber E)).mp hs
  have hq : ContMDiffAt IN (𝓡 4) ∞ q x := hS.1
  have hsRead : ContMDiffAt IN 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
      (fun y => (tr (⟨q y,s y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2) x :=
    hS.2
  have hC := original_actual_adjoint_end_transition_smooth E J side a a hbase hend
  have hApplied := (hC.comp x hq).clm_apply hsRead
  have hColor : ContMDiffAt IN 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
      (fun y => originalActualAdjointEndCoefficient E side (q y) (s y)) x := by
    apply hApplied.congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, q y ∈ tr.baseSet :=
      hq.continuousAt (tr.open_baseSet.mem_nhds hbase)
    filter_upwards [hNear] with y hy
    change originalActualAdjointEndCoefficient E side (q y) (s y) =
      originalActualAdjointEndTransition E J side a (q y)
        (tr (⟨q y,s y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2
    symm
    rw [original_actual_adjoint_end_transition_full_value]
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := ASDAdjoint.AdjointModel) (E := ASDAdjoint.Fiber E) ℝ tr hy (s y)]
    rw [tr.symmL_continuousLinearMapAt (R := ℝ) hy (s y)]
  have hI : ContDiff ℝ ∞ AdjointModelIdentification.modelIdentification.val :=
    AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.contDiff
  exact hI.contMDiff.contMDiffAt.comp x hColor

/-- Global source version of the same actual end-color read. This is native
bundle smoothness only and makes no assertion of original SourceSet return. -/
theorem original_end_color_of_native_smooth_map
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : N → ASDGeometry.Complement G) (s : ∀ x, ASDAdjoint.Fiber E (q x)),
      ContMDiff IN ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨q y,s y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) →
      (∀ x, (q x).val ∈ (if side = true then E.outer else E.inner).baseSet) →
      ContMDiff IN 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
        (fun y => AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient E side (q y) (s y))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q s hs hend x
  exact original_end_color_of_native_smooth_map_at IN E J side q s x (hs x) (hend x)

end Pro002Resume.OriginalEndColorSmoothRead
