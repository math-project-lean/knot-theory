import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartHodgeGain

/-! SOURCE CANDIDATE. The derived H3 class of the SAME physical E21
curvature supplies a single fixed family of continuous scalar chart
representatives. Equality with the canonical arbitrary representative is
AE; pointwise uniqueness is asserted only between continuous members of
that same class. Actual tensor reconstruction follows separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentatives

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

theorem actualCurvature_coefficient_continuous_representative
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q
    let f := tensorCoefficient ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out
    ∃ R : Model 4 → ℝ, ContinuousOn R U ∧ f =ᵐ[volume.restrict U] R := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  apply nativeContinuousRepresentative_glue volume
  intro x
  obtain ⟨Q,hQ,hxQ,hQU,hreg⟩ :=
    actualCurvature_localFourier_three_neighborhood S hS u q x.val out x.property
  obtain ⟨V,hV,hxV,hVQ,R,hR,heq,hbound⟩ :=
    nativeLocalFourierSobolev_neighborhood_continuous_representative Q hQ _ 3 (by norm_num)
      (hreg index) x.val hxQ
  exact ⟨V,hV,hxV,hVQ.trans hQU,R,hR,heq⟩

def actualCurvatureContinuousChartCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) : Model 4 → ℝ :=
  Classical.choose (actualCurvature_coefficient_continuous_representative S hS u q index out)

theorem actualCurvatureContinuousChartCoefficient_spec
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q
    ContinuousOn (actualCurvatureContinuousChartCoefficient S hS u q index out) U ∧
    tensorCoefficient ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out =ᵐ[volume.restrict U]
      actualCurvatureContinuousChartCoefficient S hS u q index out :=
  Classical.choose_spec (actualCurvature_coefficient_continuous_representative S hS u q index out)

theorem actualCurvatureContinuousChartCoefficient_unique
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (R : Model 4 → ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q
    ContinuousOn R U →
    tensorCoefficient ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out =ᵐ[volume.restrict U] R →
    EqOn (actualCurvatureContinuousChartCoefficient S hS u q index out) R U := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  intro hR hAE
  have h := actualCurvatureContinuousChartCoefficient_spec S hS u q index out
  exact nativeContinuousRepresentative_unique volume _
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
    _ _ _ h.1 hR h.2 hAE

#print axioms actualCurvature_coefficient_continuous_representative
#print axioms actualCurvatureContinuousChartCoefficient_spec
#print axioms actualCurvatureContinuousChartCoefficient_unique
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
