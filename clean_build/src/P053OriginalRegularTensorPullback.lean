import P053OriginalPhysicalTensor
import P053OriginalMeasureGeometry
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import P053FramedMultilinearPullbackAt

/-! Smooth pullback of the actual physical tensor represented by the
unchanged original compact core. A fixed ordinary chart is used around
each physical point. Its derivative is inserted into every tensor slot,
so the moving physical tangent coordinates cancel by the actual chain
rule. No smoothness of `OriginalPhysicalTensor.value` by itself is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace P053.OriginalRegularTensorPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame
open KnotHolonomy.P002I02 P026Ordinary

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

def regularLift (b : Complement S.completion) (z : Model 4)
    (hz : z ∈ originalRegularDomain S b) : OriginalNativeOffAxis S (.inr b) :=
  ⟨z,hz,(originalRegularPoint S b z).property⟩

/-- The same original global frame, read in the fixed ordinary native
frame. Its value outside that frame domain is an unused totalization. -/
def fromGlobal (b : Complement S.completion) (z : Model 4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if hz : z ∈ originalRegularDomain S b then
    (OriginalPhysicalTensor.colour S (.inr b) (regularLift S b z hz)).symm
  else LinearIsometryEquiv.refl ℝ _

theorem fromGlobal_read (b : Complement S.completion) (z : Model 4)
    (hz : z ∈ originalRegularDomain S b) (v : AdjointModel) :
    fromGlobal S b z v = originalRegularReadout S b
      (originalFrameSection S.bundle (actualAmbientSection S.bundle)
        (actualAmbientSection_smooth S.bundle) v) z := by
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  let e := trivializationAt AdjointModel (Fiber S.bundle) b
  simp only [fromGlobal,dif_pos hz]
  change originalNativeFrameIsometry S (.inr b) (regularLift S b z hz)
      (actualOriginalFrame S.bundle (originalRegularPoint S b z) v) = _
  rw [originalNativeFrameIsometry_apply]
  change (e.continuousLinearEquivAt ℝ (originalRegularPoint S b z) hz.2)
      (actualOriginalFrame S.bundle (originalRegularPoint S b z) v) =
    e.continuousLinearMapAt ℝ (originalRegularPoint S b z)
      (originalFrameSection S.bundle (actualAmbientSection S.bundle)
        (actualAmbientSection_smooth S.bundle) v (originalRegularPoint S b z))
  rw [actualOriginalFrame_section]
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hz.2) _

theorem fromGlobal_smooth (b : Complement S.completion) :
    ContDiffOn ℝ ∞
      (fun z => (fromGlobal S b z).toContinuousLinearEquiv.toContinuousLinearMap)
      (originalRegularDomain S b) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply (originalRegularReadout_smooth S b
    (originalFrameSection S.bundle (actualAmbientSection S.bundle)
      (actualAmbientSection_smooth S.bundle) v)
    (actualOriginalFrame_smooth S.bundle S.adjoint v)).congr
  intro z hz
  exact fromGlobal_read S b z hz v

def toGlobal (b : Complement S.completion) (z : Model 4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := (fromGlobal S b z).symm

theorem toGlobal_read (b : Complement S.completion) (z : Model 4)
    (hz : z ∈ originalRegularDomain S b) :
    toGlobal S b z = OriginalPhysicalTensor.colour S (.inr b) (regularLift S b z hz) := by
  simp only [toGlobal,fromGlobal,dif_pos hz,LinearIsometryEquiv.symm_symm]

theorem toGlobal_smooth (b : Complement S.completion) :
    ContDiffOn ℝ ∞
      (fun z => (toGlobal S b z).toContinuousLinearEquiv.toContinuousLinearMap)
      (originalRegularDomain S b) := by
  intro z hz
  let F := fun y => (fromGlobal S b y).toContinuousLinearEquiv.toContinuousLinearMap
  have hF := (fromGlobal_smooth S b).contDiffAt
    ((originalRegularDomain_open S b).mem_nhds hz)
  have hInv : (F z).IsInvertible :=
    ⟨(fromGlobal S b z).toContinuousLinearEquiv,rfl⟩
  have h := hInv.contDiffAt_map_inverse.comp z hF
  have he : (fun y => (F y).inverse) =
      (fun y => (toGlobal S b y).toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun y => (F y).inverse) z at h
  rw [he] at h
  exact h.contDiffWithinAt

def coordinates (b : Complement S.completion) (p : Model 4 → Complement S.completion) :
    Model 4 → Model 4 := (chartAt (Model 4) b) ∘ p

theorem coordinates_mem (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (z : Model 4)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b) :
    coordinates S b p z ∈ originalRegularDomain S b := by
  refine ⟨(chartAt (Model 4) b).map_source hc,?_⟩
  change (chartAt (Model 4) b).symm ((chartAt (Model 4) b) (p z)) ∈ originalRegularFrameBase S b
  rw [(chartAt (Model 4) b).left_inv hc]
  exact hf

theorem coordinates_smoothAt (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (z : Model 4)
    (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source) :
    ContDiffAt ℝ ∞ (coordinates S b p) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ((contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞) (x := b) hc).comp z hp).contDiffAt

theorem coordinates_physical (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (z : Model 4)
    (hp : ContinuousAt p z) (hc : p z ∈ (chartAt (Model 4) b).source) :
    (originalNativeProjection S (.inr b) ∘ coordinates S b p) =ᶠ[𝓝 z]
      (originalInclusion S ∘ p) := by
  filter_upwards [hp.preimage_mem_nhds ((chartAt (Model 4) b).open_source.mem_nhds hc)]
    with y hy
  exact congrArg Subtype.val ((chartAt (Model 4) b).left_inv hy)

/-- The actual derivative of the physical parameter in each tangent slot. -/
def parameterTangent (p : Model 4 → Complement S.completion) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 :=
  (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) p z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

variable (hS : S.GeometryConditions)

include hS in
/-- The actual ordinary native metric in the coordinates of a smooth
physical parameter. Both tangent slots use its genuine derivative. -/
theorem coordinates_metric (b : Complement S.completion)
    (p : Model 4 → Complement S.completion) (z : Model 4)
    (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b) (v w : Model 4) :
    originalNativeMetricTensor S (.inr b) (coordinates S b p z)
      (fderiv ℝ (coordinates S b p) z v) (fderiv ℝ (coordinates S b p) z w) =
      S.metricData.metric.tensor (p z)
        (parameterTangent S p z v) (parameterTangent S p z w) := by
  let hz := coordinates_mem S b p z hc hf
  let ζ := regularLift S b (coordinates S b p z) hz
  exact OriginalParameterTangent.metric S (.inr b) (coordinates S b p) p z
    ((coordinates_smoothAt S b p z hp hc).differentiableAt (by simp)) ζ.property
    (coordinates_physical S b p z hp.continuousAt hc) hS v w

/-- The ordinary chart frame has the original connection transformation
law. It is derived by applying the native readback to a constant original
global-frame section; no gauge or parallelism equation is an input. -/
theorem fromGlobal_connection (b : Complement S.completion) (z : Model 4)
    (hz : z ∈ originalRegularDomain S b) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (v : Model 4) (a : AdjointModel),
      fderiv ℝ (fun y => fromGlobal S b y a) z v +
        (originalNativeConnection S hS).coefficient (.inr b) z v (fromGlobal S b z a) =
      fromGlobal S b z
        (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
          (originalRegularPoint S b z)
          (originalNativeTangent S (.inr b) (regularLift S b z hz) v) a) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro v a
  let T := originalFrameSection S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) a
  let ζ := regularLift S b z hz
  have ht : SmoothSection S.bundle S.adjoint T :=
    actualOriginalFrame_smooth S.bundle S.adjoint a
  have he : (fun y => fromGlobal S b y a) =ᶠ[𝓝 z]
      originalUnifiedReadout S (.inr b) T := by
    filter_upwards [(originalRegularDomain_open S b).mem_nhds hz] with y hy
    exact fromGlobal_read S b y hy a
  have hr := originalNativeConnection_readback S hS (.inr b) T ht ζ v
  change fderiv ℝ (originalUnifiedReadout S (.inr b) T) z v +
    (originalNativeConnection S hS).coefficient (.inr b) z v
      (originalUnifiedReadout S (.inr b) T z) = _ at hr
  rw [← he.fderiv_eq,← he.self_of_nhds] at hr
  refine hr.trans ?_
  rw [actualOriginalCoefficients_read]
  simp only [fromGlobal,dif_pos hz,OriginalPhysicalTensor.colour]
  change originalNativeFrame S (.inr b) ζ
      (S.nativeAdjoint.val T (originalRegularPoint S b z)
        (originalNativeTangent S (.inr b) ζ v)) =
    originalNativeFrame S (.inr b) ζ
      (actualOriginalFrame S.bundle (originalRegularPoint S b z)
        ((actualOriginalFrame S.bundle (originalRegularPoint S b z)).symm
          (S.nativeAdjoint.val T (originalRegularPoint S b z)
            (originalNativeTangent S (.inr b) ζ v))))
  rw [LinearIsometryEquiv.apply_symm_apply]

def pullback {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (p : Model 4 → Complement S.completion) (z : Model 4) : NativeOrdered 4 q AdjointModel :=
  (OriginalPhysicalTensor.value S hS a (p z)).compContinuousLinearMap
    (fun _ => parameterTangent S p z)

def inFixedChart {q : ℕ} (b : Complement S.completion)
    (a : OriginalPhysicalTensor.Core S q) (p : Model 4 → Complement S.completion)
    (z : Model 4) : NativeOrdered 4 q AdjointModel :=
  (toGlobal S b (coordinates S b p z)).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((a.val (.inr b) (coordinates S b p z)).compContinuousLinearMap
      (fun _ => fderiv ℝ (coordinates S b p) z))

theorem pullback_all_slots {q : ℕ} (b : Complement S.completion)
    (a : OriginalPhysicalTensor.Core S q) (p : Model 4 → Complement S.completion)
    (z : Model 4) (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b) (v : Fin q → Model 4) :
    pullback S hS a p z v = inFixedChart S b a p z v := by
  let hz := coordinates_mem S b p z hc hf
  let w := regularLift S b (coordinates S b p z) hz
  have hψ := coordinates_smoothAt S b p z hp hc
  have hread := coordinates_physical S b p z hp.continuousAt hc
  have hpoint : originalNativePoint S (.inr b) w = p z :=
    OriginalParameterTangent.point S (.inr b) (coordinates S b p) p z w.property hread
  have hv : OriginalPhysicalTensor.value S hS a (p z) =
      OriginalPhysicalTensor.inChart S hS a (.inr b) w := by
    rw [← hpoint]
    exact OriginalPhysicalTensor.value_readback S hS a (.inr b) w
  have ht (e : Model 4) :
      (originalNativeTangentEquiv S hS (.inr b) w).symm (parameterTangent S p z e) =
        fderiv ℝ (coordinates S b p) z e := by
    apply (originalNativeTangentEquiv S hS (.inr b) w).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (OriginalParameterTangent.tangent S (.inr b) (coordinates S b p) p z
      (hψ.differentiableAt (by simp)) w.property hread e).symm
  change OriginalPhysicalTensor.value S hS a (p z)
    (fun j => parameterTangent S p z (v j)) = _
  rw [hv]
  change OriginalPhysicalTensor.colour S (.inr b) w
    (a.val (.inr b) (coordinates S b p z)
      (fun j => (originalNativeTangentEquiv S hS (.inr b) w).symm
        (parameterTangent S p z (v j)))) = _
  simp_rw [ht]
  change OriginalPhysicalTensor.colour S (.inr b) w
    (a.val (.inr b) (coordinates S b p z)
      (fun j => fderiv ℝ (coordinates S b p) z (v j))) =
    toGlobal S b (coordinates S b p z)
      (a.val (.inr b) (coordinates S b p z)
        (fun j => fderiv ℝ (coordinates S b p) z (v j)))
  rw [toGlobal_read S b (coordinates S b p z) hz]

theorem inFixedChart_smoothAt {q : ℕ} (b : Complement S.completion)
    (a : OriginalPhysicalTensor.Core S q) (p : Model 4 → Complement S.completion)
    (z : Model 4) (hp : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ p z)
    (hc : p z ∈ (chartAt (Model 4) b).source)
    (hf : p z ∈ originalRegularFrameBase S b) :
    ContDiffAt ℝ ∞ (inFixedChart S b a p) z := by
  have hz := coordinates_mem S b p z hc hf
  have hψ := coordinates_smoothAt S b p z hp hc
  have hD : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (coordinates S b p) y) z :=
    hψ.fderiv_right (by simp)
  have ha : ContDiffAt ℝ ∞ (fun y => a.val (.inr b) (coordinates S b p y)) z :=
    ((NativeCompactCore.core_smooth a (.inr b)).contDiffAt
      ((originalRegularDomain_open S b).mem_nhds hz)).comp z hψ
  have hG := ((toGlobal_smooth S b).contDiffAt
    ((originalRegularDomain_open S b).mem_nhds hz)).comp z hψ
  exact FramedMultilinearPullback.smoothAt q _ _ _ z hG hD ha

/-- Every original smooth physical parameter has a smooth tensor pullback
on its actual open parameter domain, for every number of tangent slots. -/
theorem pullback_smoothOn {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (p : Model 4 → Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ p U) :
    ContDiffOn ℝ ∞ (pullback S hS a p) U := by
  intro z hz
  have hpz := hp.contMDiffAt (hU.mem_nhds hz)
  let b := p z
  have hc : p z ∈ (chartAt (Model 4) b).source := mem_chart_source _ _
  have hf : p z ∈ originalRegularFrameBase S b := originalRegularFrameBase_self S b
  have hs := inFixedChart_smoothAt S b a p z hpz hc hf
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz,
    hpz.continuousAt.preimage_mem_nhds ((chartAt (Model 4) b).open_source.mem_nhds hc),
    hpz.continuousAt.preimage_mem_nhds ((originalRegularFrameBase_open S b).mem_nhds hf)]
    with y hy hyc hyf
  apply ContinuousMultilinearMap.ext
  intro v
  exact pullback_all_slots S hS b a p y (hp.contMDiffAt (hU.mem_nhds hy)) hyc hyf v

theorem pullback_smooth {q : ℕ} (a : OriginalPhysicalTensor.Core S q)
    (p : Model 4 → Complement S.completion)
    (hp : ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ p) :
    ContDiff ℝ ∞ (pullback S hS a p) := by
  rw [← contDiffOn_univ]
  exact pullback_smoothOn S hS a p Set.univ isOpen_univ hp.contMDiffOn

#print axioms fromGlobal_read
#print axioms fromGlobal_smooth
#print axioms toGlobal_smooth
#print axioms coordinates_metric
#print axioms fromGlobal_connection
#print axioms pullback_all_slots
#print axioms inFixedChart_smoothAt
#print axioms pullback_smoothOn
#print axioms pullback_smooth
end P053.OriginalRegularTensorPullback
