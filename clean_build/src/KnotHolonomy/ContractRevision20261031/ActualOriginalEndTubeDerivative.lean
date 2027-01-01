import KnotHolonomy.FullContracts20261013.ASDNormalConventions
import KnotHolonomy.ContractRevision20261020.PositiveWeightEndLogMetricBound
import KnotHolonomy.ContractRevision20261029.ActualSurfaceEndTubeDerivative
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
The actual original end tube is parametrized by its literal circle phase,
normal vector and positive exponential time. At the axis the full four
coordinate derivative is injective, using only the proved tube-map
zero-section differential, actual open-end immersion and genuine adapted
chart inverse. No selected actualBoundaryRaw chart, positive-orthogonal
frame comparison, metric assumption or new geometric Input is used.
The normal block and its axis relation are separate downstream consumers.
SOURCE_ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

abbrev EndTubeVariables := Model 2 × Model 2

private def phaseCoordinate : EndTubeVariables →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2))

private def timeCoordinate : EndTubeVariables →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2))

/-- The time is positive for every parameter, and equals the original
literal time on the fiber with fixed base z. G is not an input here. -/
def originalEndTubeParameter {K : Representative} (side : Bool)
    (z : Model 2) (hz : 0<z 1) (w : EndTubeVariables) :
    UnitS3 × Completion.PositiveTime :=
  (tubeMap (endKnot (K:=K) side) (Circle.exp (w.1 0),w.2),
    actualPositiveExponentialTime ⟨z 1,hz⟩ (w.1 1-z 1))

private theorem tubePhase_contMDiff :
    ContMDiff 𝓘(ℝ,EndTubeVariables) sourceModel ∞
      (fun w : EndTubeVariables => (Circle.exp (w.1 0),w.2)) := by
  have hc : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 1) ∞
      (fun w : EndTubeVariables => Circle.exp (w.1 0)) :=
    contMDiff_circleExp.comp phaseCoordinate.contMDiff
  exact hc.prodMk (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).contMDiff

/-- Global smoothness of the actual end parameter. Its positive time
uses the existing exponential-time function, not a max across the seam. -/
theorem originalEndTubeParameter_contMDiff {K : Representative} (side : Bool)
    (z : Model 2) (hz : 0<z 1) :
    ContMDiff 𝓘(ℝ,EndTubeVariables) Completion.ambientEndModel ∞
      (originalEndTubeParameter (K:=K) side z hz) := by
  have hs : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 3) ∞
      (fun w : EndTubeVariables => tubeMap (endKnot (K:=K) side)
        (Circle.exp (w.1 0),w.2)) :=
    (tubeMap_contMDiff (endKnot (K:=K) side)).comp tubePhase_contMDiff
  have ht : ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) ∞
      (fun w : EndTubeVariables => actualPositiveExponentialTime ⟨z 1,hz⟩ (w.1 1-z 1)) :=
    (actualPositiveExponentialTime_contMDiff ⟨z 1,hz⟩).comp
      (timeCoordinate.contDiff.sub contDiff_const).contMDiff
  exact hs.prodMk ht

private theorem parameter_fiber {K : Representative} {d : ImmersedDisk K}
    (side : Bool) (z : Model 2) (hz : 0<z 1) (v : Model 2) :
    openEndMap (d:=d) side (originalEndTubeParameter (K:=K) side z hz (z,v))=
      originalEndTube (d:=d) side z v := by
  have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by
        change (0 : ℝ) ≤ max (z 1) 0
        exact le_max_right _ _⟩ : Completion.EndTime) := by
    apply Subtype.ext
    exact (max_eq_left (le_of_lt hz)).symm
  simp only [originalEndTubeParameter,sub_self,actualPositiveExponentialTime_zero]
  cases side <;>
    simp only [openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
      Completion.outerOpenEnd,Completion.innerOpenEnd,ht]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- Base coordinates first, normal coordinates second. -/
def originalEndTubeChartMap (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1) (w : EndTubeVariables) : Model 4 :=
  C.chart.symm (openEndMap (d:=d) side (originalEndTubeParameter (K:=K) side z hz w))

/-- The entire normal fiber is the literal original end tube. -/
theorem originalEndTubeChartMap_fiber (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1) (v : Model 2) :
    originalEndTubeChartMap G C side z hz (z,v)=
      C.chart.symm (originalEndTube (d:=d) side z v) :=
  congrArg C.chart.symm (parameter_fiber side z hz v)

/-- Smoothness at the original axis point only requires its membership
in the given adapted chart; the chart need not be a selected B-chart. -/
theorem originalEndTubeChartMap_contDiffAt (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d) side z 0∈C.chart.target) :
    ContDiffAt ℝ ∞ (originalEndTubeChartMap G C side z hz) (z,0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := originalEndTubeParameter (K:=K) side z hz
  have hP := originalEndTubeParameter_contMDiff (K:=K) side z hz
  have hO := (actualOpenEnd_isImmersion G side).contMDiff
  have hpoint : openEndMap (d:=d) side (P (z,0))∈C.chart.target := by
    change openEndMap (d:=d) side
      (originalEndTubeParameter (K:=K) side z hz (z,0)) ∈ C.chart.target
    rwa [parameter_fiber side z hz (0 : Model 2)]
  exact ((C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hpoint)).comp (z,0)
    ((hO.comp hP).contMDiffAt)).contDiffAt

private theorem parameter_mfderiv_injective {K : Representative}
    (side : Bool) (z : Model 2) (hz : 0<z 1) :
    Injective (mfderiv 𝓘(ℝ,EndTubeVariables) Completion.ambientEndModel
      (originalEndTubeParameter (K:=K) side z hz) (z,0)) := by
  let w0 : EndTubeVariables := (z,0)
  let Q : EndTubeVariables → Source := fun w => (Circle.exp (w.1 0),w.2)
  let T : EndTubeVariables → Completion.PositiveTime := fun w =>
    actualPositiveExponentialTime ⟨z 1,hz⟩ (w.1 1-z 1)
  let X : EndTubeVariables → UnitS3 := tubeMap (endKnot (K:=K) side) ∘ Q
  let l0 := phaseCoordinate
  let l1 := timeCoordinate
  have hQ : ContMDiff 𝓘(ℝ,EndTubeVariables) sourceModel ∞ Q := tubePhase_contMDiff
  have hX : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 3) ∞ X :=
    (tubeMap_contMDiff (endKnot (K:=K) side)).comp hQ
  have hT : ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) ∞ T :=
    (actualPositiveExponentialTime_contMDiff ⟨z 1,hz⟩).comp
      (l1.contDiff.sub contDiff_const).contMDiff
  have hphase : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 1) ∞
      (fun w : EndTubeVariables => Circle.exp (l0 w)) := contMDiff_circleExp.comp l0.contMDiff
  have hnormal : ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 2) ∞
      (fun w : EndTubeVariables => w.2) :=
    (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).contMDiff
  have hval : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (fun t : Completion.PositiveTime => t.val) :=
    contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (U:=Completion.positiveTimeOpen) (n:=∞)
  have ht0 : l1 w0-z 1=0 := sub_self _
  have hdtime : fderiv ℝ (fun w => (T w).val) w0=(z 1) • l1 := by
    change fderiv ℝ (fun w : EndTubeVariables => z 1 * Real.exp (l1 w - z 1)) w0 = _
    have ht : HasFDerivAt (fun w : EndTubeVariables => z 1*Real.exp (l1 w-z 1))
        ((z 1) • (Real.exp (l1 w0-z 1) • l1)) w0 :=
      ((l1.hasFDerivAt.sub_const (z 1)).exp).const_mul (z 1)
    simpa only [ht0,Real.exp_zero,one_smul] using ht.fderiv
  have htime (v : TangentSpace 𝓘(ℝ,EndTubeVariables) w0) :
      mvfderiv 𝓘(ℝ,ℝ) (fun t : Completion.PositiveTime => t.val) (T w0)
        (mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) T w0 v)=
        z 1*l1 (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0 v) := by
    have h := mvfderiv_comp_apply (f:=T) (g:=fun t : Completion.PositiveTime => t.val)
      w0 ((hval _).mdifferentiableAt (by simp)) ((hT _).mdifferentiableAt (by simp)) v
    rw [mvfderiv_eq_fderiv] at h
    change (fderiv ℝ (fun w => (T w).val) w0)
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0) v) = _ at h
    rw [hdtime] at h
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using h.symm
  intro v v' hv
  have hprod :
      (mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 3) X w0 v,
        mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) T w0 v)=
      (mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 3) X w0 v',
        mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) T w0 v') := by
    change (mfderiv 𝓘(ℝ,EndTubeVariables) Completion.ambientEndModel
      (fun w => (X w,T w)) w0) v=
      (mfderiv 𝓘(ℝ,EndTubeVariables) Completion.ambientEndModel
        (fun w => (X w,T w)) w0) v' at hv
    rw [mfderiv_prodMk ((hX _).mdifferentiableAt (by simp))
      ((hT _).mdifferentiableAt (by simp))] at hv
    exact hv
  have hx := congrArg Prod.fst hprod
  have ht := congrArg Prod.snd hprod
  have hxcomp := mfderiv_comp w0
    (((tubeMap_contMDiff (endKnot (K:=K) side)) _).mdifferentiableAt (by simp))
    ((hQ _).mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 3)
    (tubeMap (endKnot (K:=K) side) ∘ Q) w0) v=
    (mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 3)
      (tubeMap (endKnot (K:=K) side) ∘ Q) w0) v' at hx
  rw [hxcomp] at hx
  have hq := (tubeMap_mfderiv_zero_bijective (endKnot (K:=K) side) (Circle.exp (z 0))).1 hx
  change (mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel Q w0) v=
    (mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel Q w0) v' at hq
  change (mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel
    (fun w => (Circle.exp (l0 w),w.2)) w0) v=
    (mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel
      (fun w => (Circle.exp (l0 w),w.2)) w0) v' at hq
  rw [mfderiv_prodMk ((hphase _).mdifferentiableAt (by simp))
    ((hnormal _).mdifferentiableAt (by simp))] at hq
  have hc := congrArg Prod.fst hq
  have hn := congrArg Prod.snd hq
  have hzero : l0 (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0 v)=
      l0 (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0 v') := by
    rw [←circleNativeAngularForm_linear_exp l0 w0 v,
      ←circleNativeAngularForm_linear_exp l0 w0 v']
    exact congrArg (circleNativeAngularForm (Circle.exp (l0 w0))) hc
  have htimeeq := congrArg
    (mvfderiv 𝓘(ℝ,ℝ) (fun t : Completion.PositiveTime => t.val) (T w0)) ht
  rw [htime v,htime v'] at htimeeq
  have hone : l1 (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0 v)=
      l1 (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0 v') :=
    mul_left_cancel₀ (ne_of_gt hz) htimeeq
  change (mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 2)
    (fun w : EndTubeVariables => w.2) w0) v=
    (mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 2)
      (fun w : EndTubeVariables => w.2) w0) v' at hn
  have hdsnd : fderiv ℝ (fun w : EndTubeVariables => w.2) w0 =
      ContinuousLinearMap.snd ℝ (Model 2) (Model 2) :=
    (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv,hdsnd] at hn
  have hnormalEq := congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : Model 2)) hn
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.apply_symm_apply] at hnormalEq
  apply (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).injective
  apply Prod.ext
  · ext i
    fin_cases i
    · exact hzero
    · exact hone
  · exact hnormalEq

/-- Injectivity of the FULL actual four-dimensional parameter derivative.
The chart inverse, open end and original tube each supply their own
proved differential; no normal-block property is supplied as an input. -/
theorem originalEndTubeChartMap_fderiv_injective (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d) side z 0∈C.chart.target) :
    Injective (fderiv ℝ (originalEndTubeChartMap G C side z hz) (z,0)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let w0 : EndTubeVariables := (z,0)
  let P := originalEndTubeParameter (K:=K) side z hz
  let O := openEndMap (d:=d) side
  let F := originalEndTubeChartMap G C side z hz
  have hP := originalEndTubeParameter_contMDiff (K:=K) side z hz
  have hO := (actualOpenEnd_isImmersion G side).contMDiff
  have hpoint : O (P w0)∈C.chart.target := by
    change openEndMap (d:=d) side
      (originalEndTubeParameter (K:=K) side z hz (z,0)) ∈ C.chart.target
    rwa [parameter_fiber side z hz (0 : Model 2)]
  have hchart : C.chart.MDifferentiable 𝓘(ℝ,Model 4) (𝓡 4) :=
    ⟨C.smooth.mdifferentiableOn (by simp),C.smooth_inverse.mdifferentiableOn (by simp)⟩
  have hd : mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 4) F w0=
      (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm (O (P w0))).comp
        ((mfderiv Completion.ambientEndModel (𝓡 4) O (P w0)).comp
          (mfderiv 𝓘(ℝ,EndTubeVariables) Completion.ambientEndModel P w0)) := by
    change mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 4) (C.chart.symm ∘ (O ∘ P)) w0=_
    rw [mfderiv_comp w0 (hchart.mdifferentiableAt_symm hpoint)
      ((hO.comp hP).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp w0 ((hO _).mdifferentiableAt (by simp)) ((hP _).mdifferentiableAt (by simp))]
    rfl
  have hi : Injective (mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 4) F w0) := by
    rw [hd]
    exact (hchart.symm.mfderiv_injective hpoint).comp
      ((actualOpenEnd_mfderiv_bijective G side (P w0)).1.comp
        (parameter_mfderiv_injective side z hz))
  intro v v' hv
  have hm : mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 4) F w0
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).symm v)=
      mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 4) F w0
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).symm v') := by
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (F w0)).symm
        ((fderiv ℝ F w0) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0)
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).symm v))) =
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (F w0)).symm
        ((fderiv ℝ F w0) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0)
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).symm v')))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) (F w0)).symm hv
  exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) w0).symm.injective (hi hm)

#print axioms originalEndTubeParameter_contMDiff
#print axioms originalEndTubeChartMap_fiber
#print axioms originalEndTubeChartMap_contDiffAt
#print axioms originalEndTubeChartMap_fderiv_injective
end KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
end
