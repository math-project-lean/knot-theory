import KnotHolonomy.ContractRevision20261109.SourceActualCapProductCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Small actual-chart facts used to construct the cap collar metric.
The positive-time inclusion has its literal standard derivative.  The
inverse-chart tangent-vector test is proved directly from the tangent-map
calculus, so no unavailable historical metric constructor is a supplier. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Manifold Filter Function Set
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMetricCalculus
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem positiveTime_val_mfderiv (t : Completion.PositiveTime) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : Completion.PositiveTime → ℝ) t =
      ContinuousLinearMap.id ℝ ℝ := by
  have h : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) t :=
    (contMDiff_subtype_val (n:=∞) t).mdifferentiableAt (by simp)
  have he := (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
      (H := ℝ) Completion.positiveTimeOpen (x := t)).symm
  change Subtype.val ∘ (chartAt ℝ t).symm =ᶠ[𝓝 t.val] id at he
  simp only [mfderiv,h,ite_true]
  simp [writtenInExtChartAt,extChartAt]
  change fderiv ℝ (Subtype.val ∘ (chartAt ℝ t).symm) t.val = ContinuousLinearMap.id ℝ ℝ
  rw [he.fderiv_eq]
  simp

theorem positiveTime_velocity_smooth :
    ContMDiff 𝓘(ℝ,ℝ).tangent 𝓘(ℝ,ℝ) ∞
      (fun v : TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime => v.2) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp))
  convert h using 1
  funext v
  change v.2 = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
    (Subtype.val : Completion.PositiveTime → ℝ) v.proj v.2
  rw [positiveTime_val_mfderiv]
  rfl

#print axioms positiveTime_val_mfderiv
#print axioms positiveTime_velocity_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapMetricCalculus
