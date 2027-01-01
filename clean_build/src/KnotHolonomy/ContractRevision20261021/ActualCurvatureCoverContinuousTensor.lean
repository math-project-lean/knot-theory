import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverHodgeGain
import KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor

/-! SOURCE CANDIDATE. A single full-source continuous model tensor is
assembled from the derived H3 scalar representatives of the SAME actual
physical E21 curvature. Its equality with the physical normal pullback is
AE on each compact full-source set. Pointwise off-axis equality and the
original axis relation require the SAME global continuous F separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverHodgeGain
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualCoverContinuousMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualCoverContinuousBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualCoverContinuousCoefficient
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) : Model 4 → ℝ :=
  Classical.choose (actualCoverCurvature_coefficient_continuous_representative
    S hS q₀ s u index out)

theorem actualCoverContinuousCoefficient_spec
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
    ContinuousOn (actualCoverContinuousCoefficient S hS q₀ s u index out) U ∧
      nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (actualCoverCurvature S hS s u) index out =ᵐ[volume.restrict U]
          actualCoverContinuousCoefficient S hS q₀ s u index out :=
  Classical.choose_spec (actualCoverCurvature_coefficient_continuous_representative
    S hS q₀ s u index out)

def actualCoverContinuousTensor
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  nativeScalarChartModel AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualCoverContinuousCoefficient S hS q₀ s u) z

theorem actualCoverContinuousTensor_continuousOn
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ContinuousOn (actualCoverContinuousTensor S hS q₀ s u)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact nativeScalarChartModel_continuousOn AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis _ _
    (fun index out => (actualCoverContinuousCoefficient_spec S hS q₀ s u index out).1)

theorem actualCoverContinuousTensor_ae
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    actualCoverCurvature S hS s u =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)]
        actualCoverContinuousTensor S hS q₀ s u := by
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      nativeModelScalarTensorCoefficient b (actualCoverCurvature S hS s u) index out z =
        actualCoverContinuousCoefficient S hS q₀ s u index out z :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (fun out =>
      (actualCoverContinuousCoefficient_spec S hS q₀ s u index out).2))
  filter_upwards [hall] with z hz
  apply actualModelTensor_ext_basis
  intro index
  apply b.repr.injective
  ext out
  change nativeModelScalarTensorCoefficient b (actualCoverCurvature S hS s u) index out z =
    b.repr (nativeScalarChartModel AdjointModel b
      (actualCoverContinuousCoefficient S hS q₀ s u) z
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out
  rw [nativeScalarChartModel_coefficient]
  exact hz index out

theorem actualCoverContinuousTensor_ae_physicalPullback
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualCoverContinuousTensor S hS q₀ s u =ᵐ[volume.restrict P]
      nativeNormalTensorPullback S s
        (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hAE := ae_restrict_of_ae_restrict_of_subset hsub
    (actualCoverContinuousTensor_ae S hS q₀ s u)
  have hOff := nativeNormalCover_ae_compact S hS q₀ s P hP hsub (fun _ => True)
    (Eventually.of_forall (fun _ => True.intro))
  filter_upwards [hAE,hOff] with z hz hzo
  obtain ⟨hzo,_⟩ := hzo
  rw [← hz]
  apply ContinuousMultilinearMap.ext
  intro v
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzo⟩
  rw [actualCoverCurvature_offAxis S hS s u zz,
    nativeNormalTensorPullback_offAxis S s _ zz]
  rfl

def actualNormalCurvature
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (s : Completion.Surface d) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  actualCoverContinuousTensor S hS (nativeOriginalComplementAnchor S.completion) s u

#print axioms actualCoverContinuousCoefficient_spec
#print axioms actualCoverContinuousTensor_continuousOn
#print axioms actualCoverContinuousTensor_ae
#print axioms actualCoverContinuousTensor_ae_physicalPullback
#print axioms actualNormalCurvature
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
