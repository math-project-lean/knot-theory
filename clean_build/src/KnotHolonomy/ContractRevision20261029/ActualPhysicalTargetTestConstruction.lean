import KnotHolonomy.ContractRevision20261029.ActualParallelTimeTargetTestJet

/-! The target-dual one-form is constructed in the original physical
bundle, with the literal factor two on the alternating two-form. Its
smoothness and support follow from those of the tests. No property of
the rough maximal-domain unknown is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTestConstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualParallelTimeTargetTestJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

def actualTargetDualTestOneForm (Z : ASDConfiguration.VectorField (G := G))
    (f : Section E) (F : ASDClosedGraph.TwoForm E) : CovariantTensor E 1 :=
  fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) q) (Fiber E q)
    (0 : Fin 1) ((g.tensor q (Z q)).smulRight (f q) +
      (2 : ℝ) • (F q).toContinuousLinearMap ![Z q,0] (1 : Fin 2))

theorem actualTargetDualTestOneForm_apply (Z : ASDConfiguration.VectorField (G := G))
    (f : Section E) (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (v : Fin 1 → TangentSpace (𝓡 4) q) :
    actualTargetDualTestOneForm E g Z f F q v =
      g.tensor q (Z q) (v 0) • f q + (2 : ℝ) • F q ![Z q,v 0] := by
  classical
  have hup : Function.update ![Z q,(0 : TangentSpace (𝓡 4) q)] (1 : Fin 2) (v 0) =
      ![Z q,v 0] := by
    funext i
    fin_cases i <;> simp
  simp only [actualTargetDualTestOneForm,ContinuousMultilinearMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousAlternatingMap.toContinuousLinearMap_apply,hup]

theorem actualTargetDualTestOneForm_smooth (Z : ASDConfiguration.VectorField (G := G))
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Z q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))))
    (f : Section E) (hf : SmoothSection E J f) (F : ASDClosedGraph.TwoForm E)
    (hF : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel (actualTargetDualTestOneForm E g Z f F) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro Y hY q
  have hm := nativeMetricPair_contMDiffAt g Z (Y 0) q (hZ q) (hY 0 q)
  have hZY (i : Fin 2) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,(![Z,Y 0] i) x⟩ : TangentBundle (𝓡 4) _)) q := by
    fin_cases i
    · exact hZ q
    · exact hY 0 q
  have hs := smoothTensor_contraction_contMDiffAt AdjointModel
    (fun x => (F x).toContinuousMultilinearMap) hF q ![Z,Y 0] hZY
  have heval (x : ASDGeometry.Complement G) :
      (fun i : Fin 2 => (![Z,Y 0] i) x) = ![Z x,Y 0 x] := by
    funext i
    fin_cases i <;> rfl
  change ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun x => (⟨x,F x (fun i : Fin 2 => (![Z,Y 0] i) x)⟩ :
      TotalSpace AdjointModel (Fiber E))) q at hs
  simp only [heval] at hs
  have h2s := hs.const_smul_section (a := (2 : ℝ))
  have hsum := (hm.smul_section (hf q)).add_section h2s
  simpa only [actualTargetDualTestOneForm_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply'] using hsum

theorem actualTargetDualTestOneForm_zero_of (Z : ASDConfiguration.VectorField (G := G))
    (f : Section E) (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (hf : f q = 0) (hF : F q = 0) :
    actualTargetDualTestOneForm E g Z f F q = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [actualTargetDualTestOneForm_apply,hf,hF]
  change g.tensor q (Z q) (v 0) • (0 : Fiber E q) + (2 : ℝ) • (0 : Fiber E q) = 0
  simp only [smul_zero,add_zero]

theorem actualTargetDualTestOneForm_support (Z : ASDConfiguration.VectorField (G := G))
    (f : Section E) (F : ASDClosedGraph.TwoForm E) (C : Set (ASDGeometry.Complement G))
    (hf : ∀ q ∉ C, f q = 0) (hF : ∀ q ∉ C, F q = 0) :
    ∀ q ∉ C, actualTargetDualTestOneForm E g Z f F q = 0 := by
  intro q hq
  exact actualTargetDualTestOneForm_zero_of E g Z f F q (hf q hq) (hF q hq)

#print axioms actualTargetDualTestOneForm_apply
#print axioms actualTargetDualTestOneForm_smooth
#print axioms actualTargetDualTestOneForm_support
end KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTestConstruction
end
