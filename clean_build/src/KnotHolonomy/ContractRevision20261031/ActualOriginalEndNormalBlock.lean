import KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
import KnotHolonomy.ContractRevision20261031.FixedNormalBlockInjectivity
import KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit

/-!
The normal two-dimensional block of the literal original end tube is
injective in any adapted chart containing the axis point. The full
four-dimensional derivative comes from the actual end/tube/chart maps.
The zero normal derivative in tangential directions is derived here from
the actual surface and the defining surface_iff of the same chart.

The final caller keeps arbitrary original S and its GeometryConditions.
It does not specialize S to actualBoundaryRaw or assume a positive
orthogonal comparison. No orientation sign is fixed. SOURCE_ONLY until
matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open ActualOriginalEndTubeDerivative FixedNormalBlockInjectivity

private theorem originalEndTube_zero_surface {K : Representative} {d : ImmersedDisk K}
    (side : Bool) (z : Model 2) :
    originalEndTube (d:=d) side z 0=Completion.surfaceMap d (surfaceEndPoint side z) := by
  cases side <;>
    simp only [originalEndTube,surfaceEndPoint,Bool.false_eq_true,ite_false,ite_true,
      tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The literal axis remains in the actual surface. Its normal derivative
vanishes without a normal-frame or determinant-sign hypothesis. -/
theorem originalEndTubeChartMap_axis_derivative
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d) side z 0∈C.chart.target) (v : Model 2) :
    normalProjection (fderiv ℝ (originalEndTubeChartMap G C side z hz) (z,0) (v,0))=0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := originalEndTubeParameter (K:=K) side z hz
  let Q : Model 2 → Completion.Ambient d := fun u =>
    openEndMap (d:=d) side (P (u,0))
  let F := originalEndTubeChartMap G C side z hz
  have hP := originalEndTubeParameter_contMDiff (K:=K) side z hz
  have hQ : Continuous Q :=
    (actualOpenEnd_isImmersion G side).contMDiff.continuous.comp
      (hP.continuous.comp (continuous_id.prodMk continuous_const))
  have htime : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by
        change (0 : ℝ) ≤ max (z 1) 0
        exact le_max_right _ _⟩ : Completion.EndTime) := by
    apply Subtype.ext
    exact (max_eq_left (le_of_lt hz)).symm
  have hQz : Q z=originalEndTube (d:=d) side z 0 := by
    dsimp only [Q,P,originalEndTubeParameter]
    rw [sub_self,actualPositiveExponentialTime_zero]
    cases side <;>
      simp only [openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
        Completion.outerOpenEnd,Completion.innerOpenEnd,htime]
  have hsurface (u : Model 2) : Q u∈range (Completion.surfaceMap d) := by
    refine ⟨actualOpenSurfaceEnd d side
      (Circle.exp (u 0),actualPositiveExponentialTime ⟨z 1,hz⟩ (u 1-z 1)),?_⟩
    rw [actualOpenSurfaceEnd_ambient]
    dsimp only [Q,P,originalEndTubeParameter]
    rw [tubeMap_zero]
    cases side <;> rfl
  have hnear : ∀ᶠ u in 𝓝 z, Q u∈C.chart.target :=
    hQ.continuousAt.eventually (C.chart.open_target.mem_nhds (hQz.symm ▸ hp))
  have hnormal : (fun u : Model 2 => normalProjection (F (u,0))) =ᶠ[𝓝 z]
      (fun _ => (0 : Model 2)) := by
    filter_upwards [hnear] with u hu
    apply actualNormalProjection_eq_zero_of_coords
    apply (C.surface_iff (F (u,0)) (C.chart.map_target hu)).mp
    change C.chart (C.chart.symm (Q u))∈range (Completion.surfaceMap d)
    rw [C.chart.right_inv hu]
    exact hsurface u
  have hfd : DifferentiableAt ℝ F (z,0) :=
    (originalEndTubeChartMap_contDiffAt G C side z hz hp).differentiableAt (by simp)
  have haxis := hfd.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) z (0 : Model 2))
  have hN := normalProjection.hasFDerivAt.comp z haxis
  have hzero := (hasFDerivAt_const (𝕜:=ℝ) (0 : Model 2) z).congr_of_eventuallyEq hnormal
  have he := hN.unique hzero
  exact congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v) he

/-- The SAME original normal transition is injective. Only block
triangularity and finite-dimensional tangential injectivity are used. -/
theorem originalEndNormalTransitionInFrame_injective
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d) side z 0∈C.chart.target) :
    Injective (endNormalTransitionInFrame G C (originalEndTube (d:=d)) side z) := by
  let F := originalEndTubeChartMap G C side z hz
  let D := fderiv ℝ F (z,0)
  let split : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
    normalFirstSplit.trans (ContinuousLinearEquiv.prodComm ℝ (Model 2) (Model 2))
  have hsplit (w : Model 4) : split w=(baseCoordinates w,normalProjection w) := by
    change (normalFirstSplit w).swap=_
    rw [normalFirstSplit_apply]
    rfl
  let L : Model 2 × Model 2 →L[ℝ] Model 2 × Model 2 := split.toContinuousLinearMap.comp D
  have hL : Injective L := split.injective.comp
    (originalEndTubeChartMap_fderiv_injective G C side z hz hp)
  have haxis (v : Model 2) : (L (v,0)).2=0 := by
    change (split (D (v,0))).2=0
    rw [hsplit]
    exact originalEndTubeChartMap_axis_derivative G C side z hz hp v
  have hN := normalBlock_injective L hL haxis
  have hfd : DifferentiableAt ℝ F (z,0) :=
    (originalEndTubeChartMap_contDiffAt G C side z hz hp).differentiableAt (by simp)
  have hfiber : fderiv ℝ (fun v : Model 2 => C.chart.symm (originalEndTube side z v)) 0=
      D.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2)) := by
    have hcomp := hfd.hasFDerivAt.comp (0 : Model 2)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z (0 : Model 2))
    change HasFDerivAt (fun v : Model 2 => F (z,v))
      (D.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))) 0 at hcomp
    have heq : (fun v : Model 2 => F (z,v))=
        (fun v : Model 2 => C.chart.symm (originalEndTube side z v)) :=
      funext (originalEndTubeChartMap_fiber G C side z hz)
    rw [heq] at hcomp
    exact hcomp.fderiv
  have hread : endNormalTransitionInFrame G C (originalEndTube (d:=d)) side z=
      (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).comp
        (L.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))) := by
    apply ContinuousLinearMap.ext
    intro v
    change normalProjection
      (fderiv ℝ (fun v : Model 2 => C.chart.symm (originalEndTube side z v)) 0 v)=
      (split (D (0,v))).2
    rw [hfiber,hsplit]
    rfl
  rw [hread]
  exact hN

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- The chosen original normal chart of arbitrary S automatically
contains this axis point. The stronger actualBoundaryRaw construction
and its positive-orthogonal comparison are not inputs. -/
theorem actualOriginalEndNormalTransition_injective (side : Bool)
    (z : Model 2) (hz : 0<z 1) :
    Injective (endNormalTransitionInFrame S.completion
      (S.metricData.normalCharts (surfaceEndPoint side z))
      (originalEndTube (d:=d)) side z) := by
  apply originalEndNormalTransitionInFrame_injective S.completion
    (S.metricData.normalCharts (surfaceEndPoint side z)) side z hz
  rw [originalEndTube_zero_surface]
  exact hS.metric.2.1.1 (surfaceEndPoint side z)

#print axioms originalEndTubeChartMap_axis_derivative
#print axioms originalEndNormalTransitionInFrame_injective
#print axioms actualOriginalEndNormalTransition_injective
end KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
end
