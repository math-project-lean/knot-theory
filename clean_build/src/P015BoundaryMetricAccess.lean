import P015OutgoingBoundary
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The derivative of the original boundary inclusion is the actual zero-normal insertion.
This includes the ramification axis, using the original native manifold chart. -/
theorem originalBoundary_inclusion_tangent :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (p : actualBoundary x d n hn) (v : Fin 3 → ℝ),
      mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (modelWithCornersEuclideanHalfSpace 4)
        (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) p v =
      tangentialInsertCLM4 v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  intro p v
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let e := extChartAt I p.val
  let b := extChartAt J p
  have hb : p ∈ (actualBoundaryPartialChart x d n hn p).source :=
    actualBoundaryPartialChart_center x d n hn p
  have hi := ((actualBoundary_inclusion_smooth x d n hn) p).mdifferentiableAt (by simp)
  have he := (contMDiffAt_extChartAt (I := I) (n := ∞) (x := p.val)).mdifferentiableAt (by simp)
  have hbD := (contMDiffAt_extChartAt (I := J) (n := ∞) (x := p)).mdifferentiableAt (by simp)
  have hl := he.hasMFDerivAt.comp p hi.hasMFDerivAt
  have hr := (tangentialInsertCLM4.hasMFDerivAt (x := b p)).comp p hbD.hasMFDerivAt
  have heq : (fun q : actualBoundary x d n hn => e q.val) =ᶠ[𝓝 p]
      (fun q => tangentialInsertCLM4 (b q)) := by
    filter_upwards [(actualBoundaryPartialChart x d n hn p).open_source.mem_nhds hb] with q hq
    exact (actualBoundaryPartialChart_forward_insert x d n hn p q hq).symm
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq heq).mfderiv
  rw [mfderiv_extChartAt_self] at hleft hright
  exact hleft.symm.trans hright

theorem originalBoundary_inclusion_tangent_injective :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ p : actualBoundary x d n hn,
      Function.Injective (mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (modelWithCornersEuclideanHalfSpace 4)
        (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) p) := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro p u v huv
  have h : tangentialInsertCLM4 u = tangentialInsertCLM4 v :=
    (originalBoundary_inclusion_tangent x d n hn p u).symm.trans
      (huv.trans (originalBoundary_inclusion_tangent x d n hn p v))
  funext i
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z.ofLp i.succ) h

/-- The full original inverse boundary chart is an immersion into the actual cap. -/
theorem originalBoundary_parameter_tangent_injective
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ (actualBoundaryPartialChart x d n hn p).target) :
    letI := capFilledChartedSpace x d n hn
    Function.Injective (mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ))
      (modelWithCornersEuclideanHalfSpace 4)
      (fun z : Fin 3 → ℝ => ((actualBoundaryPartialChart x d n hn p).symm z).val) u) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := actualBoundaryPartialChart x d n hn p
  have he : e.MDifferentiable J J := mdifferentiable_chart (I := J) p
  have hi := ((actualBoundary_inclusion_smooth x d n hn) (e.symm u)).mdifferentiableAt (by simp)
  have hb := he.symm.mdifferentiableAt hu
  have hc := mfderiv_comp u hi hb
  change Function.Injective (mfderiv J I
    ((Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) ∘ e.symm) u)
  rw [hc]
  exact (originalBoundary_inclusion_tangent_injective x d n hn (e.symm u)).comp
    (he.symm.mfderiv_injective hu)

/-- The intrinsic boundary metric is the two-slot restriction of the unchanged cap metric. -/
def originalBoundaryMetric
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (p : actualBoundary x d n hn) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let D := mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ))
    (modelWithCornersEuclideanHalfSpace 4)
    (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) p
  (g p.val).bilinearComp D D

theorem originalBoundaryMetric_actual
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (p : actualBoundary x d n hn) (u v : Fin 3 → ℝ) :
    originalBoundaryMetric x d n hn g p u v =
      g p.val (tangentialInsertCLM4 u) (tangentialInsertCLM4 v) := by
  simp only [originalBoundaryMetric, ContinuousLinearMap.bilinearComp_apply]
  exact congrArg₂ (fun a b => g p.val a b)
    (originalBoundary_inclusion_tangent x d n hn p u)
    (originalBoundary_inclusion_tangent x d n hn p v)

theorem originalBoundaryMetric_symmetric
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (hg : ∀ z u v, g z u v = g z v u)
    (p : actualBoundary x d n hn) (u v : Fin 3 → ℝ) :
    originalBoundaryMetric x d n hn g p u v =
      originalBoundaryMetric x d n hn g p v u := by
  rw [originalBoundaryMetric_actual,originalBoundaryMetric_actual]
  exact hg _ _ _

theorem originalBoundaryMetric_positive
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (hg : ∀ z u, u ≠ 0 → 0 < g z u u)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    0 < originalBoundaryMetric x d n hn g p u u := by
  rw [originalBoundaryMetric_actual]
  apply hg
  intro h
  apply hu
  funext i
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z.ofLp i.succ) h

theorem originalBoundaryMetric_quadratic_smooth
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd) →
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (actualBoundary x d n hn) =>
        originalBoundaryMetric x d n hn g z.proj z.snd z.snd) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hg
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact hg.comp ((actualBoundary_inclusion_smooth x d n hn).contMDiff_tangentMap (by simp))

#print axioms originalBoundary_inclusion_tangent
#print axioms originalBoundary_parameter_tangent_injective
#print axioms originalBoundaryMetric_quadratic_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
