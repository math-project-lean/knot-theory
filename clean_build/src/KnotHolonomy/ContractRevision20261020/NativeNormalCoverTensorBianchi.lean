import KnotHolonomy.ContractRevision20261020.NativeCovariantTwoFormBianchi
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

/-! The same smooth original curvature, pulled through the actual
normal covariant tensor map. Its full-source tensor Bianchi identity
follows by continuity from the actual dense off-axis source, without
assuming an additional connection or derivative lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeCovariantCalculus NativeNormalCoverCovariantTensor NativeAxisCurvatureUniqueness
open NativeWeakCurvatureConstruction NativeOrbifoldCommutator NativeSmoothBianchi

universe u

/-- Continuity of the finite model residual is checked before inserting
the actual geometric derivative. This keeps the same residual while
avoiding recursive elaboration through the entire setup. -/
private theorem modelBianchiResidual_continuousOn
    (U : Set (Model 4))
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (df : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) AdjointModel)
    (ha : ContinuousOn a U) (hf : ContinuousOn f U) (hd : ContinuousOn df U)
    (X Y Z : Model 4) : ContinuousOn (fun w =>
      (df w ![X,Y,Z]+actualCommutator SU2Model (a w ![X]) (f w ![Y,Z]))-
        (df w ![Y,X,Z]+actualCommutator SU2Model (a w ![Y]) (f w ![X,Z]))+
        (df w ![Z,X,Y]+actualCommutator SU2Model (a w ![Z]) (f w ![X,Y]))) U := by
  have hc (V W Q : Model 4) : ContinuousOn
      (fun w => actualCommutator SU2Model (a w ![V]) (f w ![W,Q])) U :=
    ((commutatorContinuous SU2Model).continuous.comp_continuousOn
      (ha.eval_const ![V])).clm_apply (hf.eval_const ![W,Q])
  have h1 : ContinuousOn
      (fun w => df w ![X,Y,Z]+actualCommutator SU2Model (a w ![X]) (f w ![Y,Z])) U :=
    (hd.eval_const ![X,Y,Z]).add (hc X Y Z)
  have h2 : ContinuousOn
      (fun w => df w ![Y,X,Z]+actualCommutator SU2Model (a w ![Y]) (f w ![X,Z])) U :=
    (hd.eval_const ![Y,X,Z]).add (hc Y X Z)
  have h3 : ContinuousOn
      (fun w => df w ![Z,X,Y]+actualCommutator SU2Model (a w ![Z]) (f w ![X,Y])) U :=
    (hd.eval_const ![Z,X,Y]).add (hc Z X Y)
  exact (h1.sub h2).add h3

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Alternation of one actual continuous lift holds on the full source,
including the normal axis, by uniqueness of the same continuous lift. -/
theorem actualContinuousCoverTwoForm_swap
    (s : Completion.Surface d) (F : ASDClosedGraph.TwoForm S.bundle)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hf : ContinuousOn f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin 2 → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
      (F (coverPoint nu (S.atlas.charts s).chart z)
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X Y : Model 4) : f z ![X,Y] = -f z ![Y,X] := by
  apply actualContinuousExtension_unique S.completion nu (S.atlas.charts s).chart
    (fun w => f w ![X,Y]) (fun w => -f w ![Y,X])
    (hf.eval_const ![X,Y]) (hf.eval_const ![Y,X]).neg ?_ hz
  intro w hw
  let z' : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨w,hw⟩
  have hp (A B : Model 4) : f w ![A,B] = (S.atlas.charts s).fiberIsometry z'
      (F (coverPoint nu (S.atlas.charts s).chart z')
        ![coverTangent nu (S.atlas.charts s).chart z' A,
          coverTangent nu (S.atlas.charts s).chart z' B]) := by
    rw [heq z']
    congr 1
    apply congrArg (F (coverPoint nu (S.atlas.charts s).chart z'))
    funext j
    fin_cases j <;> rfl
  change f w ![X,Y] = -f w ![Y,X]
  rw [hp,hp,nativeAlternatingPair_swap,map_neg]

variable (hS : S.GeometryConditions)

/-- The literal covariant Bianchi residual of the same actual full-cover
zero tensor and same full-cover curvature vanishes throughout the full
source. All LC corrections remain inside the native derivative here. -/
theorem actualReferenceCoverTensor_bianchi
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle; SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle
      (addToConnection S.bundle S.reference.val.val a) F)
    (aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (haC : ContDiffOn ℝ ∞ aC (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (haeq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin 1 → Model 4), aC z.val v = (S.atlas.charts s).fiberIsometry z
      (a (coverPoint nu (S.atlas.charts s).chart z)
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (hfeq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin 2 → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
      (F (coverPoint nu (S.atlas.charts s).chart z)
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X Y Z : Model 4) :
    let df := actualReferenceCoverCovariantTensor S hS s f
    (df z ![X,Y,Z]+actualCommutator SU2Model (aC z ![X]) (f z ![Y,Z]))-
      (df z ![Y,X,Z]+actualCommutator SU2Model (aC z ![Y]) (f z ![X,Z]))+
      (df z ![Z,X,Y]+actualCommutator SU2Model (aC z ![Z]) (f z ![X,Y])) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let df : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) AdjointModel :=
    actualReferenceCoverCovariantTensor S hS s f
  let residual : Model 4 → AdjointModel := fun w =>
    (df w ![X,Y,Z]+actualCommutator SU2Model (aC w ![X]) (f w ![Y,Z]))-
      (df w ![Y,X,Z]+actualCommutator SU2Model (aC w ![Y]) (f w ![X,Z]))+
      (df w ![Z,X,Y]+actualCommutator SU2Model (aC w ![Z]) (f w ![X,Y]))
  have hd : ContinuousOn df U :=
    (actualReferenceCoverCovariantTensor_contDiffOn S hS s f hf).continuousOn
  have hres : ContinuousOn residual U :=
    modelBianchiResidual_continuousOn U aC f df haC.continuousOn hf.continuousOn hd X Y Z
  have heq : EqOn residual (fun _ => 0)
      (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
    intro w hw
    let z' : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨w,hw⟩
    let q := coverPoint nu (S.atlas.charts s).chart z'
    let I := (S.atlas.charts s).fiberIsometry z'
    let V := coverTangent nu (S.atlas.charts s).chart z'
    let hFT := originalPerturbedCurvature_smoothTensor S.bundle S.adjoint S.reference
      S.nativeAdjoint a ha Fref F hFref hF
    let DF := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun q => (F q).toContinuousMultilinearMap) hFT
    have hdf (A B C : Model 4) : df w ![A,B,C] = I (DF q ![V A,V B,V C]) := by
      have h := actualReferenceCoverCovariantTensor_eq S hS s q₀
        (fun q => (F q).toContinuousMultilinearMap) f hf hfeq hFT z' ![A,B,C]
      have ht : (fun j => V ((![A,B,C] : Fin 3 → Model 4) j)) = ![V A,V B,V C] := by
        funext j
        fin_cases j <;> rfl
      change df w ![A,B,C] = I (DF q (fun j => V ((![A,B,C] : Fin 3 → Model 4) j))) at h
      rw [ht] at h
      exact h
    have hap (A : Model 4) : aC w ![A] = I (a q (fun _ => V A)) := by
      have h := haeq z' ![A]
      have ht : (fun j : Fin 1 => V ((![A] : Fin 1 → Model 4) j)) = (fun _ => V A) := by
        funext j
        fin_cases j <;> rfl
      change aC w ![A] = I (a q (fun j : Fin 1 => V ((![A] : Fin 1 → Model 4) j))) at h
      rw [ht] at h
      exact h
    have hfp (A B : Model 4) : f w ![A,B] = I (F q ![V A,V B]) := by
      have h := hfeq z' ![A,B]
      have ht : (fun j => V ((![A,B] : Fin 2 → Model 4) j)) = ![V A,V B] := by
        funext j
        fin_cases j <;> rfl
      change f w ![A,B] = I (F q (fun j => V ((![A,B] : Fin 2 → Model 4) j))) at h
      rw [ht] at h
      exact h
    have hB := nativePerturbedCurvature_covariant_bianchi S.bundle S.adjoint
      S.metricData.metric S.reference S.nativeAdjoint a ha Fref F hFref hF q ![V X,V Y,V Z]
    change (DF q ![V X,V Y,V Z]+
      actualCommutator (S.bundle.Fiber q) (a q (fun _ => V X)) (F q ![V Y,V Z]))-
      (DF q ![V Y,V X,V Z]+
        actualCommutator (S.bundle.Fiber q) (a q (fun _ => V Y)) (F q ![V X,V Z]))+
      (DF q ![V Z,V X,V Y]+
        actualCommutator (S.bundle.Fiber q) (a q (fun _ => V Z)) (F q ![V X,V Y])) = 0 at hB
    have hcomm (A C : AdjointFiber (S.bundle.Fiber q)) :
        I (actualCommutator (S.bundle.Fiber q) A C) = actualCommutator SU2Model (I A) (I C) :=
      orbifold_actualCommutator S.bundle (S.atlas.charts s) z' A C
    change residual w = 0
    dsimp only [residual]
    rw [hdf,hdf,hdf,hap,hap,hap,hfp,hfp,hfp]
    rw [← hcomm,← hcomm,← hcomm]
    simpa only [map_add,map_sub,map_zero] using congrArg I hB
  exact actualContinuousExtension_unique S.completion nu (S.atlas.charts s).chart
    residual (fun _ => 0) hres continuousOn_const heq hz

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorBianchi
