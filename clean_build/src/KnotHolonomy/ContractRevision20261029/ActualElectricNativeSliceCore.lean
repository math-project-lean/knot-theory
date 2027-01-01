import KnotHolonomy.ContractRevision20261029.ActualWeakElectricFullHessianCore
import KnotHolonomy.ContractRevision20261029.ActualWeakElectricTimeEvolution
import KnotHolonomy.ContractRevision20261029.ProductL2SliceConvergence

/-! Original electric curvature and BOTH original native Hessian outputs
have a common original-core approximation on almost every actual time
slice. The finite index below merely records three electric values,
one scalar Hessian output, and three one-form Hessian outputs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeSliceCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualWeakCurvatureTimeDerivative ActualWeakEndFirstJetL2 ActualWeakEndBandTime
open ActualWeakElectricHessianCore ActualWeakElectricFullHessianCore ActualWeakElectricTimeEvolution
open ProductL2SliceConvergence

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- `inl i` is the electric value; `inr none` is the scalar OUTPUT;
`inr (some i)` is the original one-form Hessian OUTPUT. -/
def actualElectricCoreReadout
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) :
    Fin 3 ⊕ Option (Fin 3) → NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  Sum.elim (fun i => actualEndTensorComponent S b.val.val z0 side ![0,i.succ])
    (fun a => Option.elim a (actualCoreElectricHessianScalar S hS b z0 side)
      (fun i => actualCoreElectricHessianComponent S hS b z0 side i))

/-- Actual SAME electric field, weak divergence and weak curl; no scalar
constraint and no maximal-domain conclusion is inserted by this readout. -/
def actualWeakElectricNativeReadout
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Fin 3 ⊕ Option (Fin 3) → NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  Sum.elim (fun i => actualWeakElectricComponent S hS u z0 side i)
    (fun a => Option.elim a (actualWeakElectricDivergence S hS hAbelian u z0 side)
      (fun i => actualWeakElectricCurlComponent S hS hAbelian u z0 side i))

theorem actualElectricCoreReadout_memLp_two
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (a : Fin 3 ⊕ Option (Fin 3)) :
    MemLp (actualElectricCoreReadout S hS b z0 side a) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  rcases a with i | (_ | i)
  · exact originalCore_endTensorComponent_memLp_two S hS 2 2 b z0 side ![0,i.succ]
  · exact actualCoreElectricHessianScalar_memLp_two S hS b z0 side
  · exact actualCoreElectricHessianComponent_memLp_two S hS b z0 side i

theorem actualWeakElectricNativeReadout_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (a : Fin 3 ⊕ Option (Fin 3)) :
    MemLp (actualWeakElectricNativeReadout S hS hAbelian u z0 side a) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  rcases a with i | (_ | i)
  · exact actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side ![0,i.succ]
  · exact actualWeakElectricDivergence_memLp_two S hS hAbelian u z0 side
  · exact actualWeakElectricCurlComponent_memLp_two S hS hAbelian u z0 side i

set_option maxHeartbeats 400000 in
/-- ONE original curvature core is fixed before all end/frame choices.
For each original frame and end, ONE common subsequence gives genuine
slice L2 convergence of electric values and both native Hessian outputs.
All seven components and all approximants share the SAME full-measure
set of original positive-time slices. -/
theorem actualWeakCurvature_exists_same_electric_slice_native_core
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 2,
      ∀ (z0 : Circle) (side : Bool), ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val ∧ ∀ a : Fin 3 ⊕ Option (Fin 3),
        MemLp (fun x => actualWeakElectricNativeReadout S hS hAbelian u z0 side a (x,t)) 2
          (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
        (∀ N, MemLp (fun x => actualElectricCoreReadout S hS (b (s N)) z0 side a (x,t)) 2
          (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))) ∧
        Tendsto (fun N => eLpNorm
          ((fun x => actualElectricCoreReadout S hS (b (s N)) z0 side a (x,t))-
            (fun x => actualWeakElectricNativeReadout S hS hAbelian u z0 side a (x,t))) 2
          (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := actualWeakCurvature_exists_same_electric_full_native_core S hS hAbelian u
  refine ⟨b,?_⟩
  intro z0 side
  have hlim (a : Fin 3 ⊕ Option (Fin 3)) : Tendsto (fun N => eLpNorm
      (actualElectricCoreReadout S hS (b N) z0 side a-
        actualWeakElectricNativeReadout S hS hAbelian u z0 side a) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) := by
    rcases a with i | (_ | i)
    · exact ((hb z0 side).1 i).1
    · exact (hb z0 side).2
    · exact ((hb z0 side).1 i).2
  obtain ⟨s,hs,hseq⟩ := productL2_exists_common_slice_subsequence
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (fun N => actualElectricCoreReadout S hS (b N) z0 side)
    (actualWeakElectricNativeReadout S hS hAbelian u z0 side)
    (fun N a => actualElectricCoreReadout_memLp_two S hS (b N) z0 side a)
    (fun a => actualWeakElectricNativeReadout_memLp_two S hS hAbelian u z0 side a)
    hlim
  refine ⟨s,hs,?_⟩
  filter_upwards [nativeEndTailTime_gt_one,hseq] with t ht htime
  exact ⟨ht,htime⟩

#print axioms actualElectricCoreReadout_memLp_two
#print axioms actualWeakElectricNativeReadout_memLp_two
#print axioms actualWeakCurvature_exists_same_electric_slice_native_core
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeSliceCore
end
