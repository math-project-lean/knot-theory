import KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureReadsTheNormalCurvatureOnTheUnitCutoffRegion
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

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
set_option maxHeartbeats 10000000
open KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureReadsTheNormalCurvatureOnTheUnitCutoffRegion

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureUsesItsActualResidueEndomorphism

universe u

open private residueCLM residueCLM_involution_negative from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

private theorem collectResidue {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (H : V →L[ℂ] V) (k r a d : ℝ)
    (e x : V) (hx : x = ((k * d) • H) e) :
    x - (a * (r * d)) • H e = (((k - a * r) * d) • H) e := by
  rw [hx, sub_mul, mul_assoc a r d, sub_smul]
  rfl

theorem reference_curvature_uses_its_actual_residue_endomorphism :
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
          ∀ (hR : q.val ∈ R.neighborhood),
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            ∀ (K₀ : ℝ) (u v : Model 4),
              let du := ASDGeometry.normalChartVector G C z hz hn u
              let dv := ASDGeometry.normalChartVector G C z hz hn v
              let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              (∀ e : E.AmbientFiber q.val,
                ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                  (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                  (FiberBundle.extend SU2Model e) q.val =
                  ((K₀ * (u 0 * v 1 - u 1 * v 0)) • H₀) e) →
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) =
                ((K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
                  (ASDGeometry.baseCoordinates z)) * (u 0 * v 1 - u 1 * v 0)) • H₀ := by
  classical
  intro K disk ν omega S G E R
  let := G.ambientCharts; let := G.ambientManifold
  let := E.bundle.normedFiber; let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber; let := E.bundle.scalarTower
  let := E.bundle.totalTopology; let := E.bundle.fiberBundle
  let := E.bundle.complexVectorBundle; let := E.bundle.realVectorBundle
  let := E.bundle.smoothVectorBundle
  intro hS
  obtain ⟨F, hF, hU, hLocal⟩ :=
    reference_curvature_reads_the_normal_curvature_on_the_unit_cutoff_region S hS
  refine ⟨F, hF, hU, ?_⟩
  intro s C z hz hn hcut q hR
  let P := R.projection ⟨q.val,hR⟩
  let H₀ : E.Fiber q →L[ℂ] E.Fiber q := residueCLM P
  refine ⟨H₀, ?_, fun _ => rfl, ?_⟩
  · rw [pow_two]
    apply ContinuousLinearMap.ext
    intro e
    exact residueCLM_involution_negative P (R.idempotent ⟨q.val,hR⟩) e
  intro K₀ u v du dv uA vA hA
  apply ContinuousLinearMap.ext
  intro e
  exact (hLocal s z hz hn hcut hR u v e).trans
    (collectResidue H₀ K₀ (normalCurvatureRead (S.metricData.normalConnections s)
      (ASDGeometry.baseCoordinates z)) omega (u 0 * v 1 - u 1 * v 0) e _ (hA e))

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
          ∀ (hR : q.val ∈ R.neighborhood),
          ∃ H₀ : E.Fiber q →L[ℂ] E.Fiber q,
            H₀ ^ 2 = -1 ∧
            (∀ e : E.Fiber q, H₀ e = ASDReference.residueAction E R ⟨q.val,hR⟩ e) ∧
            ∀ (K₀ : ℝ) (u v : Model 4),
              let du := ASDGeometry.normalChartVector G C z hz hn u
              let dv := ASDGeometry.normalChartVector G C z hz hn v
              let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              (∀ e : E.AmbientFiber q.val,
                ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                  (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                  (FiberBundle.extend SU2Model e) q.val =
                  ((K₀ * (u 0 * v 1 - u 1 * v 0)) • H₀) e) →
              ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) =
                ((K₀ - omega * normalCurvatureRead (S.metricData.normalConnections s)
                  (ASDGeometry.baseCoordinates z)) * (u 0 * v 1 - u 1 * v 0)) • H₀ := reference_curvature_uses_its_actual_residue_endomorphism.{u}

end KnotHolonomy.ProofExecution20261113.OriginalReferenceCurvatureUsesItsActualResidueEndomorphism
