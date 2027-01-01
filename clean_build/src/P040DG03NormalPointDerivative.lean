import P040DG03NormalLogDerivative
import P040ProductPositiveCharts

universe uRaw36

/-! The derivative of the literal clamped positive normal fibre at zero
is invertible and positive in the same corrected native point chart. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG07 PD07Reentry1056

lemma clamped4_eventually_id : (PD06.clamped4 : E4 → E4) =ᶠ[𝓝 (0:E4)] id := by
  have h : ∀ᶠ v : E4 in 𝓝 0, ∀ i : Fin 4, v i ∈ Ioo (-1:ℝ) 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).continuousAt.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [h] with v hv
  apply WithLp.ofLp_injective 2
  funext i
  change max (-1:ℝ) (min 1 (v i)) = v i
  rw [min_eq_right (le_of_lt (hv i).2),max_eq_right (le_of_lt (hv i).1)]

lemma clamped4_hasFDerivAt : HasFDerivAt (PD06.clamped4 : E4 → E4)
    (ContinuousLinearMap.id ℝ E4) 0 :=
  (hasFDerivAt_id (0:E4)).congr_of_eventuallyEq clamped4_eventually_id

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance normalPointDerivAtlas : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance normalPointDerivManifold : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance normalPointDerivCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance normalPointDerivT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

def originalChartAtIndex (p : doubleTop x d n hn) : ActualDoubleGenerator x d n hn :=
  Classical.choose (PD11.originalPhysicalOrientation x d n hn).1 p

theorem originalChartAtIndex_spec (p : doubleTop x d n hn) :
    PD11.originalPhysicalGenerators x d n hn (originalChartAtIndex x d n hn p) =
      chartAt DoubleCoordinates p :=
  Classical.choose_spec (PD11.originalPhysicalOrientation x d n hn).1 p

def originalChartAtCorrection (p : doubleTop x d n hn) : DoubleCoordinates ≃L[ℝ] DoubleCoordinates :=
  PD05.actualPointOrientationCorrectionIso
    (actualDoubleGeneratorCalibration x d n hn (originalChartAtIndex x d n hn p)
      (PD11.originalPhysicalGenerators x d n hn (originalChartAtIndex x d n hn p) p))
    ((PD11.originalPhysicalOrientation x d n hn).2.1 _ _)

def originalChartAtPositiveLinear (p : doubleTop x d n hn) : DoubleCoordinates ≃L[ℝ] E4 :=
  (originalChartAtCorrection x d n hn p).trans tangentNormalSplit4.symm

def originalChartAtCorrected (p : doubleTop x d n hn) : OpenPartialHomeomorph (doubleTop x d n hn) E4 :=
  SC25.correctedGeneratorChart x d n hn (PD11.originalPhysicalGenerators x d n hn)
    (PD11.originalPhysicalOrientation x d n hn) (originalChartAtIndex x d n hn p) p

theorem originalChartAtCorrected_apply (p q : doubleTop x d n hn) :
    originalChartAtCorrected x d n hn p q =
      originalChartAtPositiveLinear x d n hn p (chartAt DoubleCoordinates p q) := by
  rw [←originalChartAtIndex_spec x d n hn p]
  rfl

lemma originalChartAt_inverse_derivative (p : doubleTop x d n hn) :
    HasMFDerivAt 𝓘(ℝ,DoubleCoordinates) DoubleModel (chartAt DoubleCoordinates p).symm
      (chartAt DoubleCoordinates p p) (ContinuousLinearMap.id ℝ DoubleCoordinates) := by
  have h := (mdifferentiableWithinAt_extChartAt_symm (I:=DoubleModel)
    ((extChartAt DoubleModel p).map_source (mem_extChartAt_source p))).hasMFDerivWithinAt
  rw [mfderivWithin_range_extChartAt_symm] at h
  have hh := h.hasMFDerivAt (by simp [DoubleModel])
  simpa [DoubleModel,extChartAt,OpenPartialHomeomorph.extend,
    ModelWithCorners.toPartialEquiv] using! hh

variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))

theorem originalNormalPoint_positive_derivative (p : doubleTop x d n hn) :
    ∃ L : E4 ≃L[ℝ] DoubleCoordinates,
      HasMFDerivAt 𝓘(ℝ,E4) DoubleModel
        (originalNormalPoint x d n hn p (G.radius p)) 0 L.toContinuousLinearMap ∧
      0 < (L.trans (originalChartAtPositiveLinear x d n hn p)).toContinuousLinearMap.det := by
  let C := originalPositiveChart x d n hn p
  let J := originalChartAtCorrected x d n hn p
  let a := originalChartAtPositiveLinear x d n hn p
  let H : E4 → E4 := PD05.actualRelativeChartOverlap C J
  have hi : p ∈ (PD11.originalPhysicalGenerators x d n hn
      (PD11.originalPhysicalChartIndex x d n hn p)).source := by
    simpa [originalPositiveChart,SC25.correctedGeneratorChart,
      PD05.signedNativePointChart,PD05.convertChartModel] using originalPositiveChart_mem x d n hn p
  have hj : p ∈ (PD11.originalPhysicalGenerators x d n hn (originalChartAtIndex x d n hn p)).source := by
    rw [originalChartAtIndex_spec]
    exact mem_chart_source DoubleCoordinates p
  have hH : DifferentiableAt ℝ H (C p) ∧ 0 < (fderiv ℝ H (C p)).det :=
    P040DG06Product.correctedGeneratorChart_positive_overlap x d n hn
      (PD11.originalPhysicalGenerators x d n hn) (PD11.originalPhysicalOrientation x d n hn)
      (PD11.originalPhysicalChartIndex x d n hn p) (originalChartAtIndex x d n hn p) p hi hj
  let B : E4 →L[ℝ] E4 := G.radius p • fderiv ℝ H (C p)
  have hBpos : 0 < B.det := by
    change 0 < LinearMap.det (G.radius p • (fderiv ℝ H (C p)).toLinearMap)
    rw [LinearMap.det_smul]
    exact mul_pos (pow_pos (G.radius_pos p) _) hH.2
  let B' : E4 ≃L[ℝ] E4 := B.toContinuousLinearEquivOfDetNeZero (ne_of_gt hBpos)
  have hB' : B'.toContinuousLinearMap = B :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero B (ne_of_gt hBpos)
  let L : E4 ≃L[ℝ] DoubleCoordinates := B'.trans a.symm
  have hL : L.toContinuousLinearMap = a.symm.toContinuousLinearMap.comp B := by
    change a.symm.toContinuousLinearMap.comp B'.toContinuousLinearMap = _
    rw [hB']
  refine ⟨L,?_,?_⟩
  · let γ := originalNormalPoint x d n hn p (G.radius p)
    let c := originalNormalCoordinate x d n hn p (G.radius p)
    have c0 : c 0 = C p := by
      change C p + G.radius p • PD06.clamped4 0 = C p
      rw [(clamped4_eq_zero_iff 0).mpr rfl,smul_zero,add_zero]
    have hc : HasFDerivAt c (G.radius p • ContinuousLinearMap.id ℝ E4) 0 :=
      (clamped4_hasFDerivAt.const_smul (G.radius p)).const_add (C p)
    have hh : HasFDerivAt (H ∘ c) B 0 := by
      have h : HasFDerivAt H (fderiv ℝ H (C p)) (c 0) := by
        rw [c0]
        exact hH.1.hasFDerivAt
      have hb : (fderiv ℝ H (C p)).comp (G.radius p • ContinuousLinearMap.id ℝ E4) = B := by
        apply ContinuousLinearMap.ext
        intro v
        simp [B]
      simpa only [hb] using h.comp 0 hc
    let κ : E4 → DoubleCoordinates := fun v => a.symm (H (c v))
    have hκ : HasFDerivAt κ L.toContinuousLinearMap 0 := by
      rw [hL]
      exact a.symm.hasFDerivAt.comp 0 hh
    have κeq (v : E4) : κ v = chartAt DoubleCoordinates p (γ v) := by
      change a.symm (J (C.symm (c v))) = _
      rw [originalChartAtCorrected_apply]
      exact a.symm_apply_apply _
    have γ0 : γ 0 = p := congrArg Prod.snd (originalNormalFiber_zero x d n hn G p)
    have κ0 : κ 0 = chartAt DoubleCoordinates p p := by rw [κeq,γ0]
    have hi : HasMFDerivAt 𝓘(ℝ,DoubleCoordinates) DoubleModel
        (chartAt DoubleCoordinates p).symm (κ 0) (ContinuousLinearMap.id ℝ DoubleCoordinates) := by
      rw [κ0]
      exact originalChartAt_inverse_derivative x d n hn p
    have ht := hi.comp 0 hκ.hasMFDerivAt
    have γc : Continuous γ := continuous_snd.comp (continuous_subtype_val.comp
      (originalNormalFiber x d n hn G p).continuous)
    have he : γ =ᶠ[𝓝 (0:E4)] (chartAt DoubleCoordinates p).symm ∘ κ := by
      have hsrc : ∀ᶠ v : E4 in 𝓝 0, γ v ∈ (chartAt DoubleCoordinates p).source := by
        apply γc.continuousAt.eventually
        rw [γ0]
        exact (chartAt DoubleCoordinates p).open_source.mem_nhds (mem_chart_source DoubleCoordinates p)
      filter_upwards [hsrc] with v hv
      rw [Function.comp_apply,κeq]
      exact ((chartAt DoubleCoordinates p).left_inv hv).symm
    simpa only [ContinuousLinearMap.id_comp] using! ht.congr_of_eventuallyEq_abuse he
  · have he : L.trans a = B' := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact a.apply_symm_apply _
    rw [he,hB']
    exact hBpos

#print axioms clamped4_hasFDerivAt
#print axioms originalChartAt_inverse_derivative
#print axioms originalNormalPoint_positive_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
