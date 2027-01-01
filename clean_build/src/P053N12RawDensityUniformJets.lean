import P053N12RawDensityCutoffSupport
import P053E29RawOriginalNativePhysicalCore
import KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality
import KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
open KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
open KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality

universe u v w

private theorem bilinear_pullback_eq_of_basis
    {E : Type v} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {F : Type v} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (C : F →L[ℝ] F →L[ℝ] ℝ)
    (D : Model 4 →L[ℝ] E) (J : Model 4 →L[ℝ] F)
    (h : ∀ i j : Fin 4, B (D ((EuclideanSpace.basisFun (Fin 4) ℝ) i))
      (D ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) =
      C (J ((EuclideanSpace.basisFun (Fin 4) ℝ) i))
        (J ((EuclideanSpace.basisFun (Fin 4) ℝ) j))) (a b : Model 4) :
    B (D a) (D b) = C (J a) (J b) := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have expand (G : Type v) [TopologicalSpace G] [AddCommGroup G] [Module ℝ G]
      (A : G →L[ℝ] G →L[ℝ] ℝ) (L : Model 4 →L[ℝ] G) :
      A (L a) (L b) = ∑ i : Fin 4, ∑ j : Fin 4,
        e.repr b i * (e.repr a j * A (L (e j)) (L (e i))) := by
    conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [expand E B D, expand F C J]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show B (D (e j)) (D (e i)) = C (J (e j)) (J (e i)) from h j i]

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The fixed cutoff at a shifted threshold is the pullback of the same
baseline cutoff by the original end translation. -/
theorem originalTimeCutoff_translation (side : Bool) (anchor : ↥(endSource side))
    (c : ℝ) (hc : 0 ≤ c) (R : ℝ) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) :
    originalTimeCutoffScalar S R q = originalTimeCutoffScalar S (R+c)
      (nativePhysicalEndTranslation S.completion side anchor c hc q) := by
  have htime := nativePhysicalEndTranslation_time S.completion side anchor c hc q hq
  have ht' : 1 < actualAttachedTime d
      (nativePhysicalEndTranslation S.completion side anchor c hc q).val := by
    rw [htime]
    linarith
  unfold originalTimeCutoffScalar originalTimeCutoff
  rw [originalTimeProfile_eq_time S q.val ht,
    originalTimeProfile_eq_time S _ ht', htime]
  congr 2
  ring

/-- Parameter tangents are the unchanged original preferred chart
tangents, with the original fromTangentSpace conversion. -/
theorem originalParameterTangent_regular (q : ASDGeometry.Complement S.completion)
    (z : Model 4) :
    actualParameterTangent S.completion (originalRegularPoint S q) z =
      originalPreferredChartTangentMap S q z := by
  rfl

/-- The original parameter-Gram translation theorem gives the physical
metric equality on all tangent vectors, not only the coordinate basis. -/
theorem originalEndTranslation_metric (hS : S.GeometryConditions)
    (side : Bool) (anchor : ↥(endSource side)) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val)
    (v w : TangentSpace (𝓡 4) q) :
    S.metricData.metric.tensor q v w =
      S.metricData.metric.tensor (nativePhysicalEndTranslation S.completion side anchor c hc q)
        (mfderiv (𝓡 4) (𝓡 4)
          (nativePhysicalEndTranslation S.completion side anchor c hc) q v)
        (mfderiv (𝓡 4) (𝓡 4)
          (nativePhysicalEndTranslation S.completion side anchor c hc) q w) := by
  let f := originalRegularPoint S q
  let z := regularCenter S q
  let F : ASDGeometry.Complement S.completion → ASDGeometry.Complement S.completion :=
    nativePhysicalEndTranslation S.completion side anchor c hc
  have hpoint : f z = q := originalRegularPoint_self S q
  have hf : MDifferentiableAt (modelWithCornersSelf ℝ (Model 4)) (𝓡 4) f z :=
    (originalRegularPoint_contMDiffAt S q z (regularCenter_mem S q)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 4) (𝓡 4) F (f z) := by
    rw [hpoint]
    exact (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc q hq).mdifferentiableAt (by simp)
  have hgram := nativePhysicalEndTranslation_parameterGram_eq S.completion nu
    S.metricData hS.metric side anchor c hc f z hf
      (by simpa only [hpoint] using hq) (by simpa only [hpoint] using ht)
  have hbil (a b : Model 4) :
      S.metricData.metric.tensor (F (f z))
        (actualParameterTangent S.completion (F ∘ f) z a)
        (actualParameterTangent S.completion (F ∘ f) z b) =
      S.metricData.metric.tensor (f z)
        (actualParameterTangent S.completion f z a)
        (actualParameterTangent S.completion f z b) := by
    apply bilinear_pullback_eq_of_basis
      (S.metricData.metric.tensor (F (f z))) (S.metricData.metric.tensor (f z))
      (actualParameterTangent S.completion (F ∘ f) z)
      (actualParameterTangent S.completion f z) _ a b
    intro i j
    exact congrFun (congrFun hgram i) j
  have htangent (a : Model 4) :
      actualParameterTangent S.completion (F ∘ f) z a =
        mfderiv (𝓡 4) (𝓡 4) F (f z)
          (actualParameterTangent S.completion f z a) := by
    unfold actualParameterTangent
    rw [mfderiv_comp z hF hf]
    rfl
  let e := regularTangentEquiv S q z (regularCenter_mem S q)
  have he (a : TangentSpace (𝓡 4) (f z)) :
      actualParameterTangent S.completion f z (e.symm a) = a := by
    change e (e.symm a) = a
    exact e.apply_symm_apply a
  have h := hbil (e.symm v) (e.symm w)
  rw [htangent, htangent] at h
  simp only [he] at h
  exact Eq.mp (congrArg (fun p : ASDGeometry.Complement S.completion =>
    S.metricData.metric.tensor p v w =
      S.metricData.metric.tensor (F p)
        (mfderiv (𝓡 4) (𝓡 4) F p v)
        (mfderiv (𝓡 4) (𝓡 4) F p w)) hpoint) h.symm

#print axioms originalTimeCutoff_translation
#print axioms originalEndTranslation_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
