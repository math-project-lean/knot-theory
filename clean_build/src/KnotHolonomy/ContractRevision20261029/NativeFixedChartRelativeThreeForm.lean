import KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
import KnotHolonomy.ContractRevision20261029.NativeRealTensorMetricNorm
import KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeFormPullback

/-!
The same relative trace form in original fixed ordinary bundle charts.
The actual chart isometry preserves trace and the original commutator.
Continuous zero-order chart tensors therefore give continuous intrinsic
scalar norm, with no preferred-frame selector regularity assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.NativeFixedChartRelativeThreeForm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
open KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.ContractRevision20261029.NativeRealTensorMetricNorm
open KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeForm
open KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeFormPullback

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def physicalCurvatureRelativeThreeForm
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact curvatureRelativeThreeForm (E.Fiber q) (a q) (F q) (Fref q)

def fixedChartRelativeThreeForm
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E)
    (b x : ASDGeometry.Complement G) : Model 4 [⋀^Fin 3]→L[ℝ] ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact curvatureRelativeThreeForm SU2Model
    (nativeFixedChartModelTensor AdjointModel b a x)
    (nativeAlternatingProjection (nativeFixedChartModelTensor AdjointModel b
      (fun q => (F q).toContinuousMultilinearMap) x))
    (nativeAlternatingProjection (nativeFixedChartModelTensor AdjointModel b
      (fun q => (Fref q).toContinuousMultilinearMap) x))

theorem fixedChartRelativeThreeForm_pullback
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E)
    (b x : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hx : x ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) b)
      (w : Fin 3 → Model 4),
      fixedChartRelativeThreeForm E J a F Fref b x w =
        physicalCurvatureRelativeThreeForm E a F Fref x
          (fun i => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) b).symmL ℝ x (w i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hx w
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let I := chartIsometry E J b x hx.2
  let L := (trivializationAt (Model 4) (TangentSpace (𝓡 4)) b).symmL ℝ x
  have hT {p : ℕ} (T : CovariantTensor E p) (v : Fin p → Model 4) :
      nativeFixedChartModelTensor AdjointModel b T x v = I (T x (fun i => L (v i))) := by
    change (trivializationAt AdjointModel (Fiber E) b).continuousLinearMapAt ℝ x
      (T x (fun i => L (v i))) = I (T x (fun i => L (v i)))
    simp only [I, chartIsometry_apply, Trivialization.coe_continuousLinearEquivAt_eq]
  apply curvatureRelativeThreeForm_pullback (E.Fiber x) SU2Model I L
    (chart_actualCommutator E J b x hx.2)
  · intro X
    rw [hT]
    exact congrArg (fun v => I (a x v)) (by funext i; fin_cases i; rfl)
  · intro X Y
    rw [nativeAlternatingProjection_pullback_eval I.toContinuousLinearMap L (F x) _
      (hT (fun q => (F q).toContinuousMultilinearMap))]
    exact congrArg (fun v => I (F x v)) (by funext i; fin_cases i <;> rfl)
  · intro X Y
    rw [nativeAlternatingProjection_pullback_eval I.toContinuousLinearMap L (Fref x) _
      (hT (fun q => (Fref q).toContinuousMultilinearMap))]
    exact congrArg (fun v => I (Fref x v)) (by funext i; fin_cases i <;> rfl)

theorem fixedChartRelativeThreeForm_continuousOn
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E)
    (b : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let U := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) b
    ContinuousOn (nativeFixedChartModelTensor AdjointModel b a) U →
    ContinuousOn (nativeFixedChartModelTensor AdjointModel b
      (fun q => (F q).toContinuousMultilinearMap)) U →
    ContinuousOn (nativeFixedChartModelTensor AdjointModel b
      (fun q => (Fref q).toContinuousMultilinearMap)) U →
    ContinuousOn (fixedChartRelativeThreeForm E J a F Fref b) U := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  intro ha hF hR
  have hFp := nativeAlternatingProjection_continuous.comp_continuousOn hF
  have hRp := nativeAlternatingProjection_continuous.comp_continuousOn hR
  exact ((traceOneTwoWedge_continuous SU2Model).comp_continuousOn
    (ha.prodMk (hFp.add hRp))).sub
    (((traceOneTwoWedge_continuous SU2Model).comp_continuousOn
      (ha.prodMk ((connectionCommutator_continuous SU2Model).comp_continuousOn ha))).const_smul
        (1 / 3 : ℝ))

theorem physicalRelativeThreeForm_chartCoefficient_continuousOn
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E)
    (b : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousOn (fixedChartRelativeThreeForm E J a F Fref b)
      (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) b) →
    ∀ index : Fin 3 → Fin 4, ContinuousOn
      (fun z => physicalCurvatureRelativeThreeForm E a F Fref ((extChartAt (𝓡 4) b).symm z)
        (fun j => chartFrame b z (index j)))
      (chartDomain AdjointModel (V := Fiber E) b) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro h index
  have hm := h.comp ((continuousOn_extChartAt_symm (I := 𝓡 4) b).mono (fun _ hz => hz.1))
    (fun z hz => nativeTensorChartBase_inverse_mem (n := 4) AdjointModel b z hz)
  have hc := (continuous_eval_const
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))).comp_continuousOn hm
  apply hc.congr
  intro z hz
  dsimp only [Function.comp_def]
  rw [fixedChartRelativeThreeForm_pullback E J a F Fref b _
    (nativeTensorChartBase_inverse_mem (n := 4) AdjointModel b z hz)]
  congr 1
  funext j
  exact chartFrame_eq_native_symmL b z hz.1 (index j)

theorem physicalRelativeThreeForm_metricNorm_continuous
    (g : ASDGeometry.Metric G)
    (a : CovariantTensor E 1) (F Fref : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    (∀ b, ContinuousOn (fixedChartRelativeThreeForm E J a F Fref b)
      (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) b)) →
    Continuous (realTensorMetricNorm g
      (fun q => (physicalCurvatureRelativeThreeForm E a F Fref q).toContinuousMultilinearMap)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro h
  apply continuous_iff_continuousAt.mpr
  intro b
  let U := chartDomain (n := 4) AdjointModel (V := Fiber E) b
  have hb : extChartAt (𝓡 4) b b ∈ U :=
    nativeTensorChartBase_chart_mem (n := 4) AdjointModel b b
      (nativeTensorChartBase_self (n := 4) AdjointModel b)
  apply realTensorMetricNorm_continuousAt g _ b U
    ((nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber E) b).mem_nhds hb)
    (fun _ hz => hz.1)
  exact physicalRelativeThreeForm_chartCoefficient_continuousOn E J a F Fref b (h b)

/-- The original smooth reference tensor has continuous fixed-chart model
values by the already proved coefficient smoothness and exact assembly. -/
theorem nativeFixedChartModelTensor_continuousOn_of_smooth {p : ℕ}
    (T : CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel T → ∀ b : ASDGeometry.Complement G,
      ContinuousOn (nativeFixedChartModelTensor AdjointModel b T)
        (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) b) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hT b
  let c := tensorCoefficient AdjointModel ASDDomains.coefficientBasis T b
  have hc := nativeScalarChartModel_continuousOn AdjointModel ASDDomains.coefficientBasis c
    (chartDomain AdjointModel (V := Fiber E) b)
    (fun index out => (nativeSmoothTensorCoefficient_contDiffOn AdjointModel
      ASDDomains.coefficientBasis T hT b index out).continuousOn)
  apply (hc.comp ((continuousOn_extChartAt b).mono (fun x hx => hx.1))
    (fun x hx => nativeTensorChartBase_chart_mem (n := 4) AdjointModel b x hx)).congr
  intro x hx
  have heq := nativeFixedChartModelTensor_eq_scalarModel (n := 4) AdjointModel
    ASDDomains.coefficientBasis b T c (extChartAt (𝓡 4) b x)
      (nativeTensorChartBase_chart_mem (n := 4) AdjointModel b x hx)
      (fun _ _ => rfl)
  rw [(extChartAt (𝓡 4) b).left_inv hx.1] at heq
  exact heq

#print axioms fixedChartRelativeThreeForm_pullback
#print axioms physicalRelativeThreeForm_metricNorm_continuous
end KnotHolonomy.ContractRevision20261029.NativeFixedChartRelativeThreeForm
end
