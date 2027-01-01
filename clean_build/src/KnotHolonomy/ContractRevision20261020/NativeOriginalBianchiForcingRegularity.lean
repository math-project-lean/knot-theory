import KnotHolonomy.ContractRevision20261020.NativeCurvatureLowerRegularity
import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureFourier
import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureBianchi

/-! Unconditional H² forcing for the SAME original solution's Bianchi
system at the exact minimal admissible order. The cubic terms cancel by
the actual Jacobi identity; all remaining terms are the same canonical
zero/first tensors and the same recovered reference curvature. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeOriginalCanonicalWeakFamily NativeWeakCurvatureConstruction
open NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature NativeReferenceCurvatureSmoothness
open NativeSmoothBianchi

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 4 ≤ m)

theorem canonicalOriginalSolutionCurvature_lowerCyclic_localFourier_two
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (i j k : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      let a := originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val
      let F := canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m (by omega) u
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
        (fun z => nativeCurvatureLowerCoefficient E J Aref Dref ASDDomains.coefficientBasis
          a F q i j k out z -
          nativeCurvatureLowerCoefficient E J Aref Dref ASDDomains.coefficientBasis
            a F q j i k out z +
          nativeCurvatureLowerCoefficient E J Aref Dref ASDDomains.coefficientBasis
            a F q k i j out z) 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro i j k out
  dsimp only
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ 1 (m-1) u.val
  let a := originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val
  let da := canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m (by omega) u.val
  let Fref := referenceCurvature E J atlas g μ Aref Dref m u
  have ha : a = W.val 0 := rfl
  have hda : da = W.val ⟨1,by omega⟩ := rfl
  have hF := canonicalOriginalSolutionCurvature_coefficient_localFourier_two
    E J atlas g μ Aref Dref hμ m hm u q
  have haHs : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis a q index out) 2 := by
    rw [ha]
    exact originalSobolev_canonical_coefficient_localFourierSobolev E J atlas g μ Aref.val.val Dref
      hμ 1 (m-1) u.val q 2 0 (by dsimp; omega)
  have hFrefSmooth : SmoothTensor ASDAdjoint.AdjointModel
      (fun x => (Fref x).toContinuousMultilinearMap) :=
    originalReferenceCurvature_smoothTensor E J Aref Dref Fref
      (referenceCurvature_represents E J atlas g μ Aref Dref m u)
  have hR : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q index out) 2 :=
    nativeTensorCommutator_localFourier_smooth_right E J ASDDomains.coefficientBasis
      a (fun x => (Fref x).toContinuousMultilinearMap) q 2 haHs
      (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        _ hFrefSmooth q)
  have hD : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (nativeTensorCommutator E a da) q index out) 2 := by
    rw [ha,hda]
    exact originalSobolev_canonical_bracket_localFourier_two E J atlas g μ Aref Dref
      hμ 1 (m-1) (by omega) u.val ⟨0,by omega⟩ ⟨1,by omega⟩ (by dsimp; omega) q
  exact nativeActualCurvature_lowerCyclic_localFourier E J Aref Dref ASDDomains.coefficientBasis
    a da Fref q 2 hF hR hD i j k out

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
