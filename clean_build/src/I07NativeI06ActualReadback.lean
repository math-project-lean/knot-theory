import I07NativeI06Coefficients

/-!
Separate application of the coefficient body to accepted I06.actual,
its literal two supplied frames, and the literal native covariant operator.
The remaining ASDSetup.Raw-to-full-uniformizer dictionary is deliberately
not replaced by an assumed coefficient identity. This application is a
verified native-data readback, not a claim that that missing dictionary has
been constructed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeI06ActualReadback
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport I07NativeI06Coefficients

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (ns nt : A.Chart → ℕ)
  (sourceFrame : ∀ i, ∀ _x : A.domain i,
    NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin (ns i)))
  (targetFrame : ∀ i, ∀ x : A.domain i,
    genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin (nt i)))

/-- Direct application to the two actual supplied I06 frames. The raw
native contraction, weight pullback and metric density appear literally. -/
theorem supplied_I06_native_contraction
    (C : LocalConnectionCoefficients A V) (w : M → ℝ) (i : A.Chart)
    (u : A.Model → EuclideanSpace ℝ (Fin (nt i))) (x : A.domain i)
    (hw : DifferentiableAt ℝ (weightOnChart w i) x)
    (hwne : w (A.projection i x) ≠ 0)
    (hR : DifferentiableAt ℝ
      (I07I06FibreMaps.targetInverse (I06.actual ns nt sourceFrame targetFrame) i) x)
    (hu : DifferentiableAt ℝ u x) :
    Real.sqrt (NativeChartWeakJets.nativeMetricDensity g i x) •
      sourceFrame i x
        (w (A.projection i x) •
          I07NativeCovariantCoefficients.nativeContraction B C g i
            (fun y => (w (A.projection i y))⁻¹ •
              I07I06FibreMaps.targetInverse (I06.actual ns nt sourceFrame targetFrame) i y
                (u y)) x) =
      differential
        (I07NativeI06Coefficients.leading (I06.actual ns nt sourceFrame targetFrame) w i)
        (I07NativeI06Coefficients.zeroOrder (I06.actual ns nt sourceFrame targetFrame) C w i)
        u x := by
  have h := localizedNativeContraction_eq_coefficients
    (I06.actual ns nt sourceFrame targetFrame) C w i u x hw hwne hR hu
  unfold localizedNativeContraction at h
  rw [I07I06FibreMaps.source_on_chart, I07I06FibreMaps.sourceAt_apply] at h
  dsimp only [localizeFibre, weightOnChart, I06.actual, I06.density,
    I06956.metricDensity] at h
  exact h

/-- Both scalar and alternating tensor components of the SAME genuine target
are recovered; the original target dimension is retained without reindexing. -/
theorem supplied_target_inverse
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (i : A.Chart) (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    I07I06FibreMaps.targetInverseAt (I06.actual ns nt sourceFrame targetFrame) i x
      (targetCoreLocalization R0 Ra H g i (NativeChartWeakJets.nativeMetricDensity g i)
        (targetFrame i) s x) = ((s.1.val i x) Fin.elim0, s.2.val.val i x) :=
  I07I06FibreMaps.targetInverseAt_core (I06.actual ns nt sourceFrame targetFrame) R0 Ra i s x

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeI06ActualReadback
