import KnotHolonomy.ContractRevision20261020.NativeCurvatureCyclicChart
import KnotHolonomy.ContractRevision20261020.NativeTensorFourierSmoothFactor
import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientSmoothness

/-! Local Fourier regularity of the actual cyclic lower Bianchi term.
The curvature is the same Fref+Alt(da)+[a,a], and cubic cancellation is
used before estimating the right side. Every required factor is an
explicit original tensor coefficient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

theorem nativeActualCurvature_lowerCyclic_localFourier
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (s : ℝ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : ∀ index out, nativeLocalFourierSobolev
        (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap) q index out) s)
      (hR : ∀ index out, nativeLocalFourierSobolev
        (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b
          (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q index out) s)
      (hD : ∀ index out, nativeLocalFourierSobolev
        (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (nativeTensorCommutator E a da) q index out) s)
      (i j k : Fin 4) (out : Fin r),
      nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (fun z => nativeCurvatureLowerCoefficient E J Aref Dref b a
          (actualWeakCurvature E a da Fref) q i j k out z -
          nativeCurvatureLowerCoefficient E J Aref Dref b a
            (actualWeakCurvature E a da Fref) q j i k out z +
          nativeCurvatureLowerCoefficient E J Aref Dref b a
            (actualWeakCurvature E a da Fref) q k i j out z) s := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF hR hD i j k out
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber E) q
  let F := actualWeakCurvature E a da Fref
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber E) q
  let c : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w z =>
    ∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q t out input z *
      tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![v,w] input z
  let rcoef : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    tensorCoefficient AdjointModel b
      (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q ![t,v,w] out
  let dcoef : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    tensorCoefficient AdjointModel b (nativeTensorCommutator E a da) q ![t,v,w] out
  have hc (t v w : Fin 4) : nativeLocalFourierSobolev U (c t v w) s := by
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro input
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (hF ![v,w] input)
      (nativeConnectionCoefficient_contDiffOn AdjointModel Dref.val b Dref.property.1
        q t out input)
  have hr (t v w : Fin 4) : nativeLocalFourierSobolev U (rcoef t v w) s := hR ![t,v,w] out
  have hd (t v w : Fin 4) : nativeLocalFourierSobolev U (dcoef t v w) s := hD ![t,v,w] out
  have hcc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hc i j k) (hc j i k)) (hc k i j)
  have hrc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hr i j k) (hr j i k)) (hr k i j)
  have hdc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub
      (nativeLocalFourierSobolev_sub (hd i j k) (hd i k j))
      (nativeLocalFourierSobolev_sub (hd j i k) (hd j k i)))
    (nativeLocalFourierSobolev_sub (hd k i j) (hd k j i))
  have hsum := nativeLocalFourierSobolev_add (nativeLocalFourierSobolev_add hcc hrc) hdc
  apply nativeLocalFourierSobolev_of_ae_eq hsum
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have hl1 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz i j k out
  have hl2 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz j i k out
  have hl3 := nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz k i j out
  have hcancel := nativeActualCurvature_cyclicBracket_coefficient E J b a da Fref q z hz i j k out
  dsimp only [Pi.add_apply,Pi.sub_apply,c,rcoef,dcoef]
  dsimp only at hcancel
  rw [hl1,hl2,hl3]
  dsimp only [F] at *
  linarith

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
