import SubtypeTransfer036
import SourceParam036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ASDCharacteristicNumbers
open Manifold
open scoped Manifold

variable {K : Representative} {d : ImmersedDisk K}

open P044IntegrationGeometry
open EndpointIndexContracts

def from_core (G : Completion.Geometry d) (p : PuncturedSource d) : Axis2 →L[ℝ] Axis2 := by
  letI := G.surfaceCharts
  exact mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p

def from_end (G : Completion.Geometry d) (b : Bool) (z : Axis2) : Axis2 →L[ℝ] Axis2 := by
  letI := G.surfaceCharts
  exact mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d b) z

variable (G : Completion.Geometry d)
  (U : Set (Completion.Surface d)) (hU : IsOpen U)
  (f : Completion.Surface d → Axis2) (J : Completion.Surface d → Axis2 →L[ℝ] Axis2)
  (hf : Set.InjOn f U)
  (hd : letI := G.surfaceCharts
        ∀ p ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) f p (J p))
  (g : Axis2 → ℝ) (hg : Integrable g volume)

include G hU hf hd hg

theorem core_source_patch (w : PuncturedSource d → ℝ)
    (hw : ∀ p, Completion.surfaceCore d p ∉ U → w p = 0)
    (he : ∀ p, Completion.surfaceCore d p ∈ U →
      |(((J (Completion.surfaceCore d p)).comp (from_core G p)).comp
        (source_iso d p).symm.toContinuousLinearMap).det| * g (f (Completion.surfaceCore d p)) = w p) :
    let V := Completion.surfaceCore d ⁻¹' U
    let C := f ∘ Completion.surfaceCore d
    MeasurableSet (C '' V) ∧ Integrable w (properSourceAreaMeasure d) ∧
      (∫ y in C '' V, g y) = ∫ p, w p ∂properSourceAreaMeasure d := by
  letI := G.surfaceCharts
  let V := Completion.surfaceCore d ⁻¹' U
  let C := f ∘ Completion.surfaceCore d
  let D := fun p => ((J (Completion.surfaceCore d p)).comp (from_core G p)).comp
    (source_iso d p).symm.toContinuousLinearMap
  have hV : MeasurableSet V := (hU.preimage G.surfaceCore_smooth.continuous).measurableSet
  have hi : Set.InjOn C V := by
    intro p hp q hq h
    exact P044OriginalCoverage.original_core_injective d (hf hp hq h)
  refine subtype_transfer (source_measurable d) V hV C D g w ?_ hi hg he hw
  intro p hp F hF
  have ht := (G.surfaceCore_smooth p).mdifferentiableAt (by simp)
  have hcomp := (hd (Completion.surfaceCore d p) hp).comp p ht.hasMFDerivAt
  exact plane_within C F hF p ((J (Completion.surfaceCore d p)).comp (from_core G p)) hcomp

theorem end_source_patch (b : Bool) (w : Axis2 → ℝ)
    (hw : ∀ z ∈ endFundamentalDomain, surfaceEndParam d b z ∉ U → w z = 0)
    (he : ∀ z ∈ endFundamentalDomain, surfaceEndParam d b z ∈ U →
      |((J (surfaceEndParam d b z)).comp (from_end G b z)).det| * g (f (surfaceEndParam d b z)) = w z) :
    let V := endFundamentalDomain ∩ (surfaceEndParam d b ⁻¹' U)
    let E := f ∘ surfaceEndParam d b
    MeasurableSet (E '' V) ∧ IntegrableOn w endParameterRegion volume ∧
      (∫ y in E '' V, g y) = ∫ z in endParameterRegion, w z := by
  letI := G.surfaceCharts
  let V := endFundamentalDomain ∩ (surfaceEndParam d b ⁻¹' U)
  let E := f ∘ surfaceEndParam d b
  let D := fun z => (J (surfaceEndParam d b z)).comp (from_end G b z)
  have hV : MeasurableSet V := end_region_measurable G b hU
  have hi : Set.InjOn E V := by
    intro p hp q hq h
    exact half_end_inj G b hp.1 hq.1 (hf hp.2 hq.2 h)
  have hd' : ∀ z ∈ V, HasFDerivWithinAt E (D z) V z := by
    intro z hz
    have ht := end_param_smooth G b z hz.1.2.2
    exact ((hd _ hz.2).comp z ht.hasMFDerivAt).hasFDerivAt.hasFDerivWithinAt
  have hr := patch_transfer (V := endFundamentalDomain) half_end_measurable hV
    Set.inter_subset_left hd' hi hg (fun z hz => he z hz.1 hz.2)
    (fun z hz hn => hw z hz (fun h => hn ⟨hz,h⟩))
  unfold IntegrableOn at *
  rw [half_end_measure] at hr
  exact hr

#print axioms from_core
#print axioms from_end
#print axioms core_source_patch
#print axioms end_source_patch
end Knot036.Chart
end
