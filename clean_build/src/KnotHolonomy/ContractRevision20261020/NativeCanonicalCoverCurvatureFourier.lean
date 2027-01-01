import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverProductRegularity
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSmoothAdmission

/-! The SAME original curvature, on the FULL normal cover, has two
local Fourier orders at the literal minimal original connection order.
Its reference is the actual recovered reference-cover tensor; its other
terms are the same canonical zero and first jets already identified. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeCovariantCalculus NativeModelScalarCoordinates

theorem nativeModelWeakCurvature_localFourier {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model 4))
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (s : ℝ)
    (hFref : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b Fref index out) s)
    (hda : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b da index out) s)
    (hbracket : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a a) index out) s)
    (index : Fin 2 → Fin 4) (out : Fin t) :
    nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da Fref) index out) s := by
  have h := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_add (hFref index out)
      (nativeLocalFourierSobolev_sub (hda index out)
        (hda (index ∘ Equiv.swap (0 : Fin 2) 1) out)))
    (hbracket index out)
  apply nativeLocalFourierSobolev_of_ae_eq h
  apply Eventually.of_forall
  intro z
  exact (nativeModelWeakCurvature_scalarCoefficient b a da Fref index out z).symm

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeModelScalarCoordinates
open NativeModelCurvaturePolynomial NativeCoverCoefficientCurvature NativeCanonicalCoverWeakPartials

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverCurvatureFourierMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverCurvatureFourierBorel :
    BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Original membership supplies the full-cover H² statement, including
the axis. There is no assumed covering weak jet or regularity input. -/
theorem nativeCanonicalCoverCurvature_localFourier_two
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (m : ℕ) (hm : 4 ≤ m)
    (u : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m)
    (index : Fin 2 → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
        (nativeCanonicalCoverCurvature S hS s m (by omega) u) index out) 2 := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let a := nativeCanonicalCoverJet S s 1 (m-1) u.val.val 0
  let da := nativeCanonicalCoverJet S s 1 (m-1) u.val.val ⟨1,by omega⟩
  let Fref := recoveredCoverTensor (referenceCoverCoefficients S hS s)
  have hFref : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis Fref index out) 2 := by
    intro index out
    exact nativeLocalFourierSobolev_of_contDiffOn U hU _
      (nativeModelScalarTensorCoefficient_contDiffOn ASDDomains.coefficientBasis U Fref
        (referenceCoverTensor_contDiffOn S hS s) index out) 2
  have hda : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis da index out) 2 := by
    intro index out
    exact originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s 1 (m-1) u.val
      2 ⟨1,by omega⟩ (by dsimp; omega) index out
  have hproducts : ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
      (index' : Fin 1 → Fin 4) (out' : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U
        (fun z => nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis a index out z*
          nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis a index' out' z) 2 := by
    intro index out index' out'
    exact originalSobolev_canonicalCoverScalar_product_localFourierSobolev S hS q₀ s
      1 (m-1) (by omega) u.val 2 0 0 (by simp; omega) index out index' out'
  have hbracket := nativeModelTensorCommutator_localFourier ASDDomains.coefficientBasis
    U hU a a 2 hproducts
  exact nativeModelWeakCurvature_localFourier ASDDomains.coefficientBasis U a da Fref 2
    hFref hda hbracket index out

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
