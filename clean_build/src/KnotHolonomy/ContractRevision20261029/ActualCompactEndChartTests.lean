import KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
import KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
import KnotHolonomy.ContractRevision20261029.ActualEndCompactTestExtension

/-! Genuine compact physical tests with arbitrary smooth fixed-chart
coefficients near each actual end point. One constructed cutoff works for
all coefficient arrays and stays inside any prescribed physical open test
patch. Smoothness, compactness and the exact native product test are outputs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeProductEndSmoothOneForm
open NativeEndParameterGeometry NativeProductEndInverse
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension ActualEndSmoothTestReadout ActualEndCompactTestExtension

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualPhysicalTailSet_isOpen (side : Bool) : IsOpen (actualPhysicalTailSet S side) := by
  have ho : IsOpen (nativeProductEndTail K side) :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  exact (nativeProductEndPoint_isOpenEmbedding S.completion side).isOpenMap _ ho

theorem actualPhysicalTailSet_subset_end (side : Bool) :
    actualPhysicalTailSet S side ⊆ physicalEndOpen S.completion side := by
  rintro q ⟨p,hp,rfl⟩
  exact ⟨(p.1.val,p.2),rfl⟩

include hS in
/-- A physical cutoff exists before any coefficient array is chosen.
Every resulting global tensor is a genuine compact smooth end test in the
same original bundle and has the literal supplied chart coefficients. -/
theorem exists_actualCompactEndChartTests (c : ℝ) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (O : Set (ASDGeometry.Complement S.completion)) (hO : IsOpen O) (hqO : q ∈ O) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ psi : ASDGeometry.Complement S.completion → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi ∧ HasCompactSupport psi ∧
      tsupport psi ⊆ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∩
        actualPhysicalTailSet S side ∩ O ∧
      (∀ᶠ x in 𝓝 q, psi x = 1) ∧
      ∀ coef : (Fin 1 → Fin 4) → Fin ASDDomains.coefficientDimension → Model 4 → ℝ,
        (∀ index out, ContDiff ℝ ∞ (coef index out)) →
        let a := cutoffFixedChartScalarTensor AdjointModel (V := Fiber S.bundle)
          ASDDomains.coefficientBasis q coef psi
        SmoothTensor AdjointModel a ∧
          (∀ x, x ∉ tsupport psi → a x = 0) ∧
          ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2OneForm.RealForm) ∞
            (actualEndRealTimeTest S.bundle nu z₀ c side a) ∧
          HasCompactSupport (actualEndRealTimeTest S.bundle nu z₀ c side a) ∧
          ∀ (z : Model 4), z ∈ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain
              AdjointModel (V := Fiber S.bundle) q →
            ∀ index out,
              KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient
                AdjointModel ASDDomains.coefficientBasis a q index out z =
                  psi ((extChartAt (𝓡 4) q).symm z) * coef index out z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∩
    actualPhysicalTailSet S side ∩ O
  have hU : IsOpen U := ((nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).inter
    (actualPhysicalTailSet_isOpen S side)).inter hO
  have hqU : q ∈ U := ⟨⟨nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q,hq⟩,hqO⟩
  obtain ⟨psi,_,hpsiU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hU.mem_nhds hqU)
  refine ⟨psi,psi.contMDiff,psi.hasCompactSupport,hpsiU,psi.eventuallyEq_one,?_⟩
  intro coef hcoef
  let a := cutoffFixedChartScalarTensor AdjointModel (V := Fiber S.bundle)
    ASDDomains.coefficientBasis q coef psi
  have hbase : tsupport (fun x => psi x) ⊆ nativeTensorChartBase AdjointModel (V := Fiber S.bundle) q :=
    fun x hx => (hpsiU hx).1.1
  have hend : tsupport (fun x => psi x) ⊆ physicalEndOpen S.completion side :=
    fun x hx => actualPhysicalTailSet_subset_end S side (hpsiU hx).1.2
  have ha : SmoothTensor AdjointModel a := cutoffFixedChartScalarTensor_smooth AdjointModel
    ASDDomains.coefficientBasis q coef hcoef psi psi.contMDiff hbase
  have hs : ∀ x, x ∉ tsupport (fun x => psi x) → a x = 0 := fun x hx =>
    cutoffFixedChartScalarTensor_zero_of_notMem_tsupport AdjointModel ASDDomains.coefficientBasis
      q x coef psi hx
  refine ⟨ha,hs,?_,?_,?_⟩
  · exact actualEndRealTimeTest_contMDiff S.bundle nu z₀ S.adjoint S.metricData hS.metric
      c side anchor a ha (tsupport (fun x => psi x)) psi.hasCompactSupport hend hs
  · exact actualEndRealTimeTest_hasCompactSupport S.bundle nu z₀ c side anchor a
      (tsupport (fun x => psi x)) psi.hasCompactSupport hend hs
  · intro z hz index out
    exact cutoffFixedChartScalarTensor_coefficient AdjointModel ASDDomains.coefficientBasis
      q coef psi z hz index out

#print axioms exists_actualCompactEndChartTests
end KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests
end
