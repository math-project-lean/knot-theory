import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalBracketRegularity
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureFourier
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureTensor
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSmoothAdmission
import KnotHolonomy.ContractRevision20261020.NativeCanonicalSolutionCurvature

/-! The SAME actual original canonical curvature has two local Fourier
orders at the exact minimal admissible connection order. Its reference
curvature is the same native Fref already recovered from the same original
solution; no regularity or replacement-curvature witness is supplied. -/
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

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 4 ≤ m)

theorem canonicalOriginalSolutionCurvature_coefficient_localFourier_two
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (index : Fin 2 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
            (by omega) u x).toContinuousMultilinearMap) q index out) 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ 1 (m-1) u.val
  let a := originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val
  let da := canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m (by omega) u.val
  let Fref := referenceCurvature E J atlas g μ Aref Dref m u
  have ha : a = W.val 0 := rfl
  have hda : da = W.val ⟨1,by omega⟩ := rfl
  have hFrefSmooth : SmoothTensor ASDAdjoint.AdjointModel
      (fun x => (Fref x).toContinuousMultilinearMap) :=
    originalReferenceCurvature_smoothTensor E J Aref Dref Fref
      (referenceCurvature_represents E J atlas g μ Aref Dref m u)
  have hFref : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (fun x => (Fref x).toContinuousMultilinearMap) q index out) 2 := by
    intro index out
    exact nativeLocalFourierSobolev_of_contDiffOn _
      (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q) _
      (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        _ hFrefSmooth q index out) 2
  have hd : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis da q index out) 2 := by
    rw [hda]
    exact originalSobolev_canonical_coefficient_localFourierSobolev E J atlas g μ Aref.val.val Dref
      hμ 1 (m-1) u.val q 2 ⟨1,by omega⟩ (by dsimp; omega)
  have hb : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (nativeTensorCommutator E a a) q index out) 2 := by
    rw [ha]
    exact originalSobolev_canonical_bracket_localFourier_two E J atlas g μ Aref Dref
      hμ 1 (m-1) (by omega) u.val ⟨0,by omega⟩ ⟨0,by omega⟩ (by dsimp; omega) q
  exact actualWeakCurvature_localFourierSobolev E J ASDDomains.coefficientBasis
    a da Fref q 2 hFref hd hb

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
