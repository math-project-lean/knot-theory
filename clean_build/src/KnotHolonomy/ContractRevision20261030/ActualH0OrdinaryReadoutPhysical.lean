import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadouts
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original H0 ordinary value/source readouts equal every supplied
physical representative almost everywhere on the same original chart.
This is used only to identify the dense original core and is not a new
pointwise regularity assertion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadoutPhysical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualCanonicalChartLinear ActualOrdinaryMaximalL2
open KnotHolonomy.ContractRevision20261030
open ActualH0OrdinaryReadouts ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualH0OrdinaryFrozenValue_physical_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v : OriginalTensorSobolevModule S 1 0) (T : CovariantTensor S.bundle 1)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v T) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        ∀ (j : Fin 4) (out : Fin coefficientDimension),
          actualH0OrdinaryFrozenValue S hS q z0 v j out z =
            actualOrdinaryFrozenScalarValue S q z0 T j out z := by
  have he := ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr
    (fun out : Fin coefficientDimension =>
      actualCanonicalH0_chart_eq_physical_ae S hS 1 v T hT q (fun _ => i) out))
  filter_upwards [he] with z hz
  intro hzU j out
  change (∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
      actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z) = _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg
    (fun a : ℝ => nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j * a)
    (hz i out hzU)

theorem actualH0OrdinarySourceRows_physical_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (A : CovariantTensor S.bundle 0) (B : CovariantTensor S.bundle 2)
    (hA : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) v0 A)
    (hB : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2 B) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        ∀ (r : Fin 4) (out : Fin coefficientDimension),
          actualH0OrdinarySourceRows S hS q z0 v0 v2 r out z =
            actualOrdinaryScalarSourceRows S q z0 A B r out z := by
  have he0 := ae_all_iff.mpr (fun out : Fin coefficientDimension =>
    actualCanonicalH0_chart_eq_physical_ae S hS 0 v0 A hA q Fin.elim0 out)
  have he2 := ae_all_iff.mpr (fun index : Fin 2 → Fin 4 => ae_all_iff.mpr
    (fun out : Fin coefficientDimension =>
      actualCanonicalH0_chart_eq_physical_ae S hS 2 v2 B hB q index out))
  filter_upwards [he0,he2] with z hz0 hz2
  intro hzU r out
  refine Fin.cases ?_ (fun k => ?_) r
  · exact congrArg Neg.neg (hz0 out hzU)
  · change 2*(∑ i : Fin 4, ∑ j : Fin 4,
      (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i
          (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 j
          (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) *
      actualCanonicalChartScalar S hS q 2 0 0 ![i,j] out v2 z) = _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hz2 ![i,j] out hzU]

#print axioms actualH0OrdinaryFrozenValue_physical_ae
#print axioms actualH0OrdinarySourceRows_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadoutPhysical
end
