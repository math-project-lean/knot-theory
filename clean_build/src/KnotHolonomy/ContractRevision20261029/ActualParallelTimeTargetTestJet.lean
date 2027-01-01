import KnotHolonomy.ContractRevision20261029.ActualEndTestTransposeFirstJet

set_option maxHeartbeats 8000000

/-! Differentiate the literal target-dual test one-form
g(T,.) f + 2 F(T,.). Original metric compatibility and parallelness of
the SAME time field cancel its derivative terms. Only the smooth tests
are differentiated. The local equality of the test is an explicit
construction identity, not a regularity hypothesis on a rough unknown. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualParallelTimeTargetTestJet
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

section TwoTensor
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
  [ContMDiffVectorBundle ∞ W V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) W V)

theorem actualTwoTensorCovariant_on_three_fields
    (F : Tensor (n := n) (V := V) 2) (hF : SmoothTensor W F)
    (X T Y : VectorField (n := n) (M := M)) (q : M)
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 n) M)) q)
    (hT : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,T x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 n) M)) q) :
    nativeCovariantTensor W g A F hF q ![X q,T q,Y q] =
      A (fun x => F x ![T x,Y x]) q (X q) -
        (F q ![leviCivitaFormula g T X q,Y q] + F q ![T q,leviCivitaFormula g Y X q]) := by
  let Z : Fin 3 → VectorField (n := n) (M := M) := ![X,T,Y]
  have hZ (i : Fin 3) : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,Z i x⟩ : TangentBundle (𝓡 n) M)) q := by
    fin_cases i
    · exact hX
    · exact hT
    · exact hY
  have hv : (fun i => Z i q) = ![X q,T q,Y q] := by
    funext i
    fin_cases i <;> rfl
  have h := nativeCovariantTensor_on_differentiable_fields W g A F hF Z q hZ
  rw [hv] at h
  simp only [covariantStep,Fin.sum_univ_two] at h
  have heval (x : M) : (fun i : Fin 2 => (![T,Y] i) x) = ![T x,Y x] := by
    funext i
    fin_cases i <;> rfl
  have hup0 : (fun j : Fin 2 => (Function.update ![T,Y] 0 (leviCivitaFormula g T X) j) q) =
      ![leviCivitaFormula g T X q,Y q] := by
    funext j
    fin_cases j <;> simp
  have hup1 : (fun j : Fin 2 => (Function.update ![T,Y] 1 (leviCivitaFormula g Y X) j) q) =
      ![T q,leviCivitaFormula g Y X q] := by
    funext j
    fin_cases j <;> simp
  change nativeCovariantTensor W g A F hF q ![X q,T q,Y q] =
    A (fun x => F x (fun i : Fin 2 => (![T,Y] i) x)) q (X q) -
      (F q (fun j : Fin 2 => (Function.update ![T,Y] 0 (leviCivitaFormula g T X) j) q) +
        F q (fun j : Fin 2 => (Function.update ![T,Y] 1 (leviCivitaFormula g Y X) j) q)) at h
  simpa only [heval,hup0,hup1] using h
end TwoTensor

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

theorem actualParallelTargetTest_firstJet
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (f : Section E) (hf : SmoothSection E J f) (F : ASDClosedGraph.TwoForm E)
    (hF : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (X T Y : ASDConfiguration.VectorField (G := G)) (q : ASDGeometry.Complement G)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 4) _)) q)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,T x⟩ : TangentBundle (𝓡 4) _)) q)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 4) _)) q)
    (hpar : leviCivitaFormula g T X q = 0)
    (haform : ∀ᶠ x in 𝓝 q, ∀ v : TangentSpace (𝓡 4) x,
      a x (fun _ : Fin 1 => v) = g.tensor x (T x) v • f x + (2 : ℝ) • F x ![T x,v]) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualFirstJetTensor AdjointModel g Dref.val ASDDomains.coefficientBasis a q ![X q,Y q] =
      g.tensor q (T q) (Y q) • Dref.val f q (X q) + (2 : ℝ) •
        nativeCovariantTensor AdjointModel g Dref.val (fun x => (F x).toContinuousMultilinearMap)
          hF q ![X q,T q,Y q] := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let phi : ASDGeometry.Complement G → ℝ := fun x => g.tensor x (T x) (Y x)
  let sF : Section E := fun x => F x ![T x,Y x]
  let sa : Section E := fun x => a x (fun _ : Fin 1 => Y x)
  have hf' := (hf q).mdifferentiableAt (by simp)
  have hphi := (nativeMetricPair_contMDiffAt g T Y q hT hY).mdifferentiableAt (by simp)
  have hTY (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,(![T,Y] i) x⟩ : TangentBundle (𝓡 4) _)) q := by
    fin_cases i
    · exact hT.mdifferentiableAt (by simp)
    · exact hY.mdifferentiableAt (by simp)
  have hsF := smoothTensor_contraction_mdifferentiableAt AdjointModel
    (fun x => (F x).toContinuousMultilinearMap) hF q ![T,Y] hTY
  have heval (x : ASDGeometry.Complement G) : (fun i : Fin 2 => (![T,Y] i) x) = ![T x,Y x] := by
    funext i
    fin_cases i <;> rfl
  change MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
    (fun x => (⟨x,(F x) (fun i : Fin 2 => (![T,Y] i) x)⟩ : TotalSpace AdjointModel (Fiber E))) q at hsF
  simp only [heval] at hsF
  have hsa := smoothTensor_contraction_mdifferentiableAt AdjointModel a ha q
    (fun _ : Fin 1 => Y) (fun _ => hY.mdifferentiableAt (by simp))
  have h2sF : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
      (fun x => (⟨x,(2 : ℝ) • sF x⟩ : TotalSpace AdjointModel (Fiber E))) q :=
    (mdifferentiableAt_const : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ)
      (fun _ : ASDGeometry.Complement G => (2 : ℝ)) q).smul_section hsF
  have hsum := mdifferentiableAt_add_section (hphi.smul_section hf') h2sF
  have hform : ∀ᶠ x in 𝓝 q, sa x = phi x • f x + (2 : ℝ) • sF x := by
    filter_upwards [haform] with x hx
    exact hx (Y x)
  have hcongr := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsa hsum (by simp) hform
  have hadd := Dref.val.isCovariantDerivativeOnUniv.add (hphi.smul_section hf') h2sF
  have hleib := Dref.val.isCovariantDerivativeOnUniv.leibniz hf' hphi
  have hsmul := Dref.val.isCovariantDerivativeOnUniv.smul_const (2 : ℝ) hsF
  have hD : Dref.val sa q (X q) = phi q • Dref.val f q (X q) +
      mvfderiv (𝓡 4) phi q (X q) • f q + (2 : ℝ) • Dref.val sF q (X q) := by
    erw [hcongr,hadd,hleib,hsmul]
    rfl
  have hm : mvfderiv (𝓡 4) phi q (X q) = g.tensor q (T q) (leviCivitaFormula g Y X q) := by
    have h := nativeLeviCivita_metricCompatibility g q X T Y hT hY
    simpa only [phi,hpar,map_zero,ContinuousLinearMap.zero_apply,zero_add] using h
  have hJ := actualTwoTensorCovariant_on_three_fields AdjointModel g Dref.val
    (fun x => (F x).toContinuousMultilinearMap) hF X T Y q
    (hX.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hz : F q ![(0 : TangentSpace (𝓡 4) q),Y q] = 0 :=
    (F q).map_coord_zero 0 rfl
  change nativeCovariantTensor AdjointModel g Dref.val (fun x => (F x).toContinuousMultilinearMap)
      hF q ![X q,T q,Y q] = Dref.val sF q (X q) -
    (F q ![leviCivitaFormula g T X q,Y q] + F q ![T q,leviCivitaFormula g Y X q]) at hJ
  simp only [hpar,hz,zero_add] at hJ
  rw [actualFirstJetTensor_on_fields AdjointModel g Dref.val ASDDomains.coefficientBasis a ha X Y q
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)),hJ]
  change Dref.val sa q (X q) - a q (fun _ : Fin 1 => leviCivitaFormula g Y X q) = _
  rw [hD,hm,haform.self_of_nhds (leviCivitaFormula g Y X q)]
  simp only [phi,smul_sub]
  abel

#print axioms actualTwoTensorCovariant_on_three_fields
#print axioms actualParallelTargetTest_firstJet
end KnotHolonomy.ContractRevision20261029.ActualParallelTimeTargetTestJet
end
