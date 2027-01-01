import GeometryNativeAdjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
open Set Function
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : LocalConnectionCoefficients A V)

theorem nativeDivergenceContraction_apply (i : A.Chart) (z : A.Model)
    (T : NativeOrdered A.dimension 3 (V i)) (v : Fin 1 → A.Model) :
    nativeDivergenceContraction g i z T v =
      ∑ j : Fin A.dimension,
        T ![actualTangentFrame g i z j, actualTangentFrame g i z j, v 0] := by
  unfold nativeDivergenceContraction
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryFin1_symm_apply]
  apply Finset.sum_congr rfl
  intro j _
  change T.curryRight ![actualTangentFrame g i z j, actualTangentFrame g i z j] (v 0) = _
  rw [ContinuousMultilinearMap.curryRight_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Exact leading expression of the normalized original adjoint. -/
theorem nativeAdjointFirstJet_rankOne (i : A.Chart) (z : A.Model)
    (ξ : A.Model →L[ℝ] ℝ) (p : V i × NativeAlternating A.dimension 2 (V i))
    (v : Fin 1 → A.Model) :
    nativeAdjointFirstJet g i z (ξ.smulRight p) v =
      ξ (v 0) • p.1 - Real.sqrt 2 •
        ∑ j : Fin A.dimension, ξ (actualTangentFrame g i z j) •
          p.2 ![actualTangentFrame g i z j, v 0] := by
  change -((normalizedScalarLift (A:=A) (V:=V) i).comp (ξ.smulRight p)).uncurryLeft v -
    nativeDivergenceContraction g i z
      (((normalizedFormLift (A:=A) (V:=V) i).comp (ξ.smulRight p)).uncurryLeft) v = _
  have hs : ((normalizedScalarLift (A:=A) (V:=V) i).comp (ξ.smulRight p)).uncurryLeft v =
      -(ξ (v 0) • p.1) := rfl
  rw [hs,neg_neg,nativeDivergenceContraction_apply]
  have hf (j : Fin A.dimension) :
      (((normalizedFormLift (A:=A) (V:=V) i).comp (ξ.smulRight p)).uncurryLeft)
        ![actualTangentFrame g i z j, actualTangentFrame g i z j,v 0] =
      Real.sqrt 2 • (ξ (actualTangentFrame g i z j) •
        p.2 ![actualTangentFrame g i z j,v 0]) := rfl
  simp_rw [hf]
  rw [Finset.smul_sum]


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
