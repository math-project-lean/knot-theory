import KnotHolonomy.ProofExecution20261113.OriginalAngularDerivativeReadsTheNormalCurvatureOnTheUnitCutoffRegion
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open KnotHolonomy.ProofExecution20261113.OriginalAngularDerivativeReadsTheNormalCurvatureOnTheUnitCutoffRegion
open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureReadsTheNormalCurvatureOnTheUnitCutoffRegion

universe u

theorem reference_curvature_reads_the_normal_curvature_on_the_unit_cutoff_region :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = F) ∧
      ∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (∀ᶠ r in 𝓝 (ASDGeometry.normalRadius z), S.cutoff r = 1) →
          let q := ASDGeometry.normalChartPoint G C z hz hn
          ∀ (hR : q.val ∈ R.neighborhood) (u v : Model 4) (e : E.AmbientFiber q.val),
            let du := ASDGeometry.normalChartVector G C z hz hn u
            let dv := ASDGeometry.normalChartVector G C z hz hn v
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
            (show E.AmbientFiber q.val from
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) =
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val -
              ((omega * (normalCurvatureRead (S.metricData.normalConnections s)
                (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0))) • ASDReference.residueAction E R ⟨q.val,hR⟩ e) := by
  classical
  intro K disk ν omega S G E R
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := E.bundle.normedFiber; let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber; let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology; let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle; let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hS
  obtain ⟨F, hF, hU, hLocal⟩ :=
    the_original_native_angular_reference_has_its_actual_relative_curvature_matrix S hS
  refine ⟨F, hF, hU, ?_⟩
  intro s C z hz hn hχ q hR u v e du dv uA vA
  obtain ⟨η, hη, hAction, _⟩ := hLocal s
  have h2 : Continuous (fun x : Model 4 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  have h3 : Continuous (fun x : Model 4 => x 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  have hAxis : IsClosed {x : Model 4 | x 2 = 0 ∧ x 3 = 0} :=
    (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)
  have hr : Continuous ASDGeometry.normalRadius :=
    Real.continuous_sqrt.comp ((h2.pow 2).add (h3.pow 2))
  have hloc : ∀ᶠ y in 𝓝 z, ∀ w : Model 4, η y w = ASDGeometry.angularCoefficient y w +
      S.metricData.normalConnections s (ASDGeometry.baseCoordinates y)
        (ASDGeometry.baseCoordinates w) := by
    filter_upwards [C.chart.open_source.mem_nhds hz, hAxis.isOpen_compl.mem_nhds (x := z) hn,
      (hr.tendsto z).eventually hχ] with y hy hny hc
    intro w
    rw [(hη y hy hny).2 w, hS.angular.2.2.2.2.2 s y hy hny w, hc, one_mul]
  have hd := angular_derivative_reads_the_normal_curvature_on_the_unit_cutoff_region
    (S.metricData.normalConnections s) η z hn
    ((hS.metric.2.1.2.1 s).differentiable (by simp) _)
    ((hη z hz hn).1.differentiableAt (by simp)) hloc u v
  rw [← hd]
  exact hAction z hz hn hR u v e

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = F) ∧
      ∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (∀ᶠ r in 𝓝 (ASDGeometry.normalRadius z), S.cutoff r = 1) →
          let q := ASDGeometry.normalChartPoint G C z hz hn
          ∀ (hR : q.val ∈ R.neighborhood) (u v : Model 4) (e : E.AmbientFiber q.val),
            let du := ASDGeometry.normalChartVector G C z hz hn u
            let dv := ASDGeometry.normalChartVector G C z hz hn v
            let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
            let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
            (show E.AmbientFiber q.val from
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) =
              ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                (FiberBundle.extend SU2Model e) q.val -
              ((omega * (normalCurvatureRead (S.metricData.normalConnections s)
                (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0))) • ASDReference.residueAction E R ⟨q.val,hR⟩ e) := reference_curvature_reads_the_normal_curvature_on_the_unit_cutoff_region.{u}

end KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureReadsTheNormalCurvatureOnTheUnitCutoffRegion
