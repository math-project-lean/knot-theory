import KnotHolonomy.ContractRevision20261020.NativeSmoothCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativePerturbedCurvatureTensor
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-! Actual tensor Bianchi for the same original native curvature.
The LC corrections are retained and cancel against the original Lie
brackets by the proved torsion identity. Consequently its covariant
tensor form can be pulled through the actual normal-cover jet map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section AlternatingAlgebra
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

theorem nativeAlternatingPair_swap (F : T [⋀^Fin 2]→L[ℝ] W) (X Y : T) :
    F ![X,Y] = -F ![Y,X] := by
  have hv : (![Y,X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X,Y] := by
    funext i
    fin_cases i <;> rfl
  have h := F.toAlternatingMap.map_swap ![Y,X] (i := (0 : Fin 2)) (j := 1) (by decide)
  rw [hv] at h
  exact h

/-- The exact alternating correction identity, before using torsion. -/
theorem nativeAlternatingPair_cyclicCorrection (F : T [⋀^Fin 2]→L[ℝ] W)
    (X Y Z Cxy Cyx Cxz Czx Cyz Czy : T) :
    (F ![Cxy,Z]+F ![Y,Cxz])-(F ![Cyx,Z]+F ![X,Cyz])+
      (F ![Czx,Y]+F ![X,Czy]) =
      F ![Cxy-Cyx,Z]-F ![Cxz-Czx,Y]+F ![Cyz-Czy,X] := by
  simp only [ContinuousAlternatingMap.map_vecCons_sub]
  rw [nativeAlternatingPair_swap F Y Cxz,nativeAlternatingPair_swap F X Cyz,
    nativeAlternatingPair_swap F X Czy]
  abel

end AlternatingAlgebra

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeSmoothBianchi NativeWeakCurvatureConstruction NativeGlobalTangentValues

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)

/-- Evaluation of the SAME native two-form derivative on one common
genuine field family, including both actual LC correction terms. -/
theorem nativeCovariantTwoForm_on_smooth_fields
    (A : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantDerivative (𝓡 4) AdjointModel (Fiber E))
    (F : ASDClosedGraph.TwoForm E)
    (hFT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
    (X Y Z : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hZ : ASDConfiguration.SmoothVectorField Z) (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    nativeCovariantTensor AdjointModel g A (fun q => (F q).toContinuousMultilinearMap) hFT q
      ![X q,Y q,Z q] =
      A (fun p => F p ![Y p,Z p]) q (X q)-
        F q ![leviCivitaFormula g Y X q,Z q]-F q ![Y q,leviCivitaFormula g Z X q] := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let fields : Fin 3 → ASDConfiguration.VectorField (G := G) := ![X,Y,Z]
  have hfields (j : Fin 3) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4))
      (fun p => (⟨p,fields j p⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) q := by
    fin_cases j
    · exact (hX q).mdifferentiableAt (by simp)
    · exact (hY q).mdifferentiableAt (by simp)
    · exact (hZ q).mdifferentiableAt (by simp)
  have hv : (fun j => fields j q) = ![X q,Y q,Z q] := by
    funext j
    fin_cases j <;> rfl
  have htail : (fun j : Fin 2 => fields j.succ) = ![Y,Z] := by
    funext j
    fin_cases j <;> rfl
  have hp (p : ASDGeometry.Complement G) :
      (fun j : Fin 2 => (![Y,Z] : Fin 2 → ASDConfiguration.VectorField (G := G)) j p) =
        ![Y p,Z p] := by
    funext j
    fin_cases j <;> rfl
  have hu0 (V : TangentSpace (𝓡 4) q) : Function.update ![Y q,Z q] 0 V = ![V,Z q] := by
    funext j
    fin_cases j <;> simp
  have hu1 (V : TangentSpace (𝓡 4) q) : Function.update ![Y q,Z q] 1 V = ![Y q,V] := by
    funext j
    fin_cases j <;> simp
  have h := nativeCovariantTensor_on_differentiable_fields AdjointModel g A
    (fun q => (F q).toContinuousMultilinearMap) hFT fields q hfields
  rw [hv,nativeCovariantStep_eq_action,htail] at h
  simp only [nativeTensorStepAction,hp,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,hu0,hu1] at h
  change nativeCovariantTensor AdjointModel g A (fun q => (F q).toContinuousMultilinearMap) hFT q
      ![X q,Y q,Z q] =
      A (fun p => F p ![Y p,Z p]) q (X q)-
        (F q ![leviCivitaFormula g Y X q,Z q]+F q ![Y q,leviCivitaFormula g Z X q]) at h
  exact h.trans (by abel)

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

theorem nativePerturbedCurvature_covariant_bianchi_fields
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (hFT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
    (X Y Z : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hZ : ASDConfiguration.SmoothVectorField Z) (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let DF := nativeCovariantTensor AdjointModel g Dref.val (fun q => (F q).toContinuousMultilinearMap) hFT
    (DF q ![X q,Y q,Z q]+actualCommutator (E.Fiber q) (a q (fun _ => X q)) (F q ![Y q,Z q]))-
      (DF q ![Y q,X q,Z q]+actualCommutator (E.Fiber q) (a q (fun _ => Y q)) (F q ![X q,Z q]))+
      (DF q ![Z q,X q,Y q]+actualCommutator (E.Fiber q) (a q (fun _ => Z q)) (F q ![X q,Y q])) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  rw [nativeCovariantTwoForm_on_smooth_fields E J g Dref.val F hFT X Y Z hX hY hZ q,
    nativeCovariantTwoForm_on_smooth_fields E J g Dref.val F hFT Y X Z hY hX hZ q,
    nativeCovariantTwoForm_on_smooth_fields E J g Dref.val F hFT Z X Y hZ hX hY q]
  have hcorr := nativeAlternatingPair_cyclicCorrection (F q) (X q) (Y q) (Z q)
    (leviCivitaFormula g Y X q) (leviCivitaFormula g X Y q)
    (leviCivitaFormula g Z X q) (leviCivitaFormula g X Z q)
    (leviCivitaFormula g Z Y q) (leviCivitaFormula g Y Z q)
  rw [nativeLeviCivita_torsion g X Y q,nativeLeviCivita_torsion g X Z q,
    nativeLeviCivita_torsion g Y Z q] at hcorr
  have hB := nativePerturbedCurvature_bianchi E J Aref Dref a ha Fref F hFref hF
    X Y Z hX hY hZ q
  calc
    _ = ((Dref.val (fun p => F p ![Y p,Z p]) q (X q)+
        actualCommutator (E.Fiber q) (a q (fun _ => X q)) (F q ![Y q,Z q]))-
      (Dref.val (fun p => F p ![X p,Z p]) q (Y q)+
        actualCommutator (E.Fiber q) (a q (fun _ => Y q)) (F q ![X q,Z q]))+
      (Dref.val (fun p => F p ![X p,Y p]) q (Z q)+
        actualCommutator (E.Fiber q) (a q (fun _ => Z q)) (F q ![X q,Y q])))-
      ((F q ![leviCivitaFormula g Y X q,Z q]+F q ![Y q,leviCivitaFormula g Z X q])-
       (F q ![leviCivitaFormula g X Y q,Z q]+F q ![X q,leviCivitaFormula g Z Y q])+
       (F q ![leviCivitaFormula g X Z q,Y q]+F q ![X q,leviCivitaFormula g Y Z q])) := by abel
    _ = 0 := by
      rw [hcorr]
      convert hB using 1 <;> abel

/-- Every actual tangent triple is tested by one common genuine smooth
field family; the resulting tensor identity has no field-choice input. -/
theorem nativePerturbedCurvature_covariant_bianchi
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hFT := originalPerturbedCurvature_smoothTensor E J Aref Dref a ha Fref F hFref hF
    let DF := nativeCovariantTensor AdjointModel g Dref.val (fun q => (F q).toContinuousMultilinearMap) hFT
    ∀ v : Fin 3 → TangentSpace (𝓡 4) q,
      (DF q ![v 0,v 1,v 2]+actualCommutator (E.Fiber q) (a q (fun _ => v 0)) (F q ![v 1,v 2]))-
      (DF q ![v 1,v 0,v 2]+actualCommutator (E.Fiber q) (a q (fun _ => v 1)) (F q ![v 0,v 2]))+
      (DF q ![v 2,v 0,v 1]+actualCommutator (E.Fiber q) (a q (fun _ => v 2)) (F q ![v 0,v 1])) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  intro v
  obtain ⟨X,hX,hvalue⟩ := exists_globalSmoothTangentValues q v
  have h := nativePerturbedCurvature_covariant_bianchi_fields E J g Aref Dref a ha Fref F hFref hF
    (originalPerturbedCurvature_smoothTensor E J Aref Dref a ha Fref F hFref hF)
    (X 0) (X 1) (X 2) (hX 0) (hX 1) (hX 2) q
  simpa only [hvalue] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
