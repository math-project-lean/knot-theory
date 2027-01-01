import KnotHolonomy.ContractRevision20261021.ChartTensorTestConvergence
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureFourier

/-! SOURCE CANDIDATE. The literal SAME physical alternating curvature
Fref + Alt(da) + [a,a] has compact-test convergence in an ordinary actual
chart. The reference is one fixed tensor; the only nonlinear premise is
compact-test convergence of the SAME quadratic bracket. No convergence
in a nonlinear global Lp norm is presumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

private theorem actualWeakCurvature_fixedChart_polynomial
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (index : Fin 2 → Fin 4) (out : Fin r),
      tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q index out z =
        (tensorCoefficient AdjointModel b (fun x => (Fref x).toContinuousMultilinearMap) q index out z +
          (tensorCoefficient AdjointModel b da q index out z -
            tensorCoefficient AdjointModel b da q (index ∘ Equiv.swap (0 : Fin 2) 1) out z)) +
          tensorCoefficient AdjointModel b (nativeTensorCommutator E a a) q index out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz index out
  rw [actualWeakCurvature_toTensor E a da Fref,
    actualTensorCoefficient_add AdjointModel b q z hz,
    actualTensorCoefficient_add AdjointModel b q z hz,
    actualTensorCoefficient_sub AdjointModel b q z hz]
  rfl

theorem actualWeakCurvature_compactTestConvergence
    (aN : ℕ → ASDAdjoint.CovariantTensor E 1)
    (daN : ℕ → ASDAdjoint.CovariantTensor E 2)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hFref : ∀ index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (fun x => (Fref x).toContinuousMultilinearMap) q index out))
      (hda : ∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b (daN N) q index out)
        (tensorCoefficient AdjointModel b da q index out))
      (haa : ∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b (nativeTensorCommutator E (aN N) (aN N)) q index out)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator E a a) q index out))
      (index : Fin 2 → Fin 4) (out : Fin r),
      nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E (aN N) (daN N) Fref x).toContinuousMultilinearMap) q index out)
        (tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hFref hda haa index out
  have h := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_add
      (nativeCompactTestConvergence_const (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (fun x => (Fref x).toContinuousMultilinearMap) q index out)
        (hFref index out))
      (nativeCompactTestConvergence_sub (hda index out)
        (hda (index ∘ Equiv.swap (0 : Fin 2) 1) out))) (haa index out)
  exact nativeCompactTestConvergence_congr_on h
    (fun N z hz => (actualWeakCurvature_fixedChart_polynomial E J b
      (aN N) (daN N) Fref q z hz index out).symm)
    (fun z hz => (actualWeakCurvature_fixedChart_polynomial E J b a da Fref q z hz index out).symm)

#print axioms actualWeakCurvature_compactTestConvergence
end KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence
