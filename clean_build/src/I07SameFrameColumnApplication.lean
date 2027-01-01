import I07SameTargetFrameInverse
import I07NativeI06ActualReadback

/-! Separate application to the accepted I06 constructor.  The remaining
finite original readout-column derivatives are explicit; this is not yet an
ASDSetup.Raw producer application.  Inverse-frame differentiability is proved
by the preceding module, not supplied as a hypothesis here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameFrameColumnApplication
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport
open I07NativeI06Coefficients I07SameTargetFrameInverse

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

/-- The CP5 native coefficient expression now consumes finitely many original
frame readout derivatives; the derivative of the same inverse map is derived.
Independent source and target ranks and the full original C0 are unchanged. -/
theorem supplied_I06_native_contraction_of_columns
    (C : LocalConnectionCoefficients A V) (w : M → ℝ) (i : A.Chart)
    (u : A.Model → EuclideanSpace ℝ (Fin (nt i))) (x : A.domain i)
    (hw : DifferentiableAt ℝ (weightOnChart w i) x)
    (hwne : w (A.projection i x) ≠ 0)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout (I06.actual ns nt sourceFrame targetFrame) i x y
        (coordinateVector (nt i) j)) x)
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
        u x :=
  I07NativeI06ActualReadback.supplied_I06_native_contraction ns nt sourceFrame targetFrame
    C w i u x hw hwne
      (targetInverse_differentiableAt_of_readout_columns
        (I06.actual ns nt sourceFrame targetFrame) i x hcolumns) hu

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07SameFrameColumnApplication
