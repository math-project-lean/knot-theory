import KnotHolonomy.ContractRevision20261021.ChartCurvatureTestConvergence
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCyclicChart

/-! SOURCE CANDIDATE. Compact-test convergence of the SAME actual
cyclic Bianchi lower term uses genuine Jacobi before taking limits.
The remaining factors are the fixed reference curvature, the SAME
physical a/da, and the SAME full curvature. No cubic-limit hypothesis,
old vector membership or nonlinear global norm convergence is used. -/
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
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

private theorem actualLower_cyclic_expansion
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
    let F := actualWeakCurvature E a da Fref
    let c := fun t v w => ∑ input : Fin r,
      connectionCoefficient AdjointModel Dref.val b q t out input z *
        tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![v,w] input z
    let rcoef := fun t v w => tensorCoefficient AdjointModel b
      (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q ![t,v,w] out z
    let dcoef := fun t v w => tensorCoefficient AdjointModel b
      (nativeTensorCommutator E a da) q ![t,v,w] out z
    nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z -
      nativeCurvatureLowerCoefficient E J Aref Dref b a F q j i k out z +
      nativeCurvatureLowerCoefficient E J Aref Dref b a F q k i j out z =
      ((c i j k-c j i k+c k i j)+(rcoef i j k-rcoef j i k+rcoef k i j))+
        ((dcoef i j k-dcoef i k j)-(dcoef j i k-dcoef j k i)+(dcoef k i j-dcoef k j i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  dsimp only
  have hl1 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a
    (actualWeakCurvature E a da Fref) q z hz i j k out
  have hl2 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a
    (actualWeakCurvature E a da Fref) q z hz j i k out
  have hl3 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a
    (actualWeakCurvature E a da Fref) q z hz k i j out
  have hcancel := nativeActualCurvature_cyclicBracket_coefficient E J b a da Fref q z hz i j k out
  dsimp only at hcancel
  rw [hl1, hl2, hl3]
  linarith

theorem actualCurvature_lowerCyclic_compactTestConvergence
    (aN : ℕ → ASDAdjoint.CovariantTensor E 1)
    (daN : ℕ → ASDAdjoint.CovariantTensor E 2)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : ∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E (aN N) (daN N) Fref x).toContinuousMultilinearMap) q index out)
        (tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q index out))
      (hR : ∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b
          (nativeTensorCommutator E (aN N) (fun x => (Fref x).toContinuousMultilinearMap)) q index out)
        (tensorCoefficient AdjointModel b
          (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q index out))
      (hD : ∀ index out, nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel b (nativeTensorCommutator E (aN N) (daN N)) q index out)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator E a da) q index out))
      (i j k : Fin 4) (out : Fin r),
      nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N z =>
          nativeCurvatureLowerCoefficient E J Aref Dref b (aN N)
            (actualWeakCurvature E (aN N) (daN N) Fref) q i j k out z -
          nativeCurvatureLowerCoefficient E J Aref Dref b (aN N)
            (actualWeakCurvature E (aN N) (daN N) Fref) q j i k out z +
          nativeCurvatureLowerCoefficient E J Aref Dref b (aN N)
            (actualWeakCurvature E (aN N) (daN N) Fref) q k i j out z)
        (fun z => nativeCurvatureLowerCoefficient E J Aref Dref b a
            (actualWeakCurvature E a da Fref) q i j k out z -
          nativeCurvatureLowerCoefficient E J Aref Dref b a
            (actualWeakCurvature E a da Fref) q j i k out z +
          nativeCurvatureLowerCoefficient E J Aref Dref b a
            (actualWeakCurvature E a da Fref) q k i j out z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF hR hD i j k out
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber E) q
  let cN : ℕ → Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun N t v w z =>
    ∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q t out input z *
      tensorCoefficient AdjointModel b
        (fun x => (actualWeakCurvature E (aN N) (daN N) Fref x).toContinuousMultilinearMap) q ![v,w] input z
  let c : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w z =>
    ∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q t out input z *
      tensorCoefficient AdjointModel b
        (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q ![v,w] input z
  have hc (t v w : Fin 4) : nativeCompactTestConvergence U
      (fun N => cN N t v w) (c t v w) := by
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro input hi
    exact nativeCompactTestConvergence_mul_continuousOn (hF ![v,w] input)
      (connectionCoefficient AdjointModel Dref.val b q t out input)
      (nativeConnectionCoefficient_continuousOn AdjointModel Dref.val b Dref.property.1 q t out input)
  have hcc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub (hc i j k) (hc j i k)) (hc k i j)
  have hrc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub (hR ![i,j,k] out) (hR ![j,i,k] out)) (hR ![k,i,j] out)
  have hdc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub
      (nativeCompactTestConvergence_sub (hD ![i,j,k] out) (hD ![i,k,j] out))
      (nativeCompactTestConvergence_sub (hD ![j,i,k] out) (hD ![j,k,i] out)))
    (nativeCompactTestConvergence_sub (hD ![k,i,j] out) (hD ![k,j,i] out))
  have hsum := nativeCompactTestConvergence_add (nativeCompactTestConvergence_add hcc hrc) hdc
  apply nativeCompactTestConvergence_congr_on hsum
  · intro N z hz
    exact (actualLower_cyclic_expansion E J Aref Dref b (aN N) (daN N) Fref q z hz i j k out).symm
  · intro z hz
    exact (actualLower_cyclic_expansion E J Aref Dref b a da Fref q z hz i j k out).symm

#print axioms actualCurvature_lowerCyclic_compactTestConvergence
end KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence
