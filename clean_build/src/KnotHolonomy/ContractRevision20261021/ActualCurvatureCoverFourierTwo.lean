import KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverProductRegularity
import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvatureFourier

/-!
Local H2 of the SAME full physical curvature's full-cover polynomial.
The actual Raw order supplies a in H3 and its first tensor in H2 at the
minimal order four. The scalar product bounds are proved for the SAME
canonical family; they are not new assumptions. SOURCE CANDIDATE.
This does not assert continuity from H2 in dimension four.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverFourierTwo
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCoverCurvature_localFourier_two
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeModelScalarTensorCoefficient
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (actualCoverCurvature S hS s u) index out) 2 := by
  have hm : 4 ≤ S.order := hS.order_admissible
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let a := canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0
  let da := canonicalCoverTensor S hS s 1 (S.order - 1) u.val ⟨1, by omega⟩
  let R := recoveredCoverTensor (referenceCoverCoefficients S hS s)
  have hR : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b R index out) 2 := by
    intro index out
    exact nativeLocalFourierSobolev_of_contDiffOn U hU _
      (nativeModelScalarTensorCoefficient_contDiffOn b U R
        (referenceCoverTensor_contDiffOn S hS s) index out) 2
  have hd : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b da index out) 2 := by
    intro index out
    exact originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s
      1 (S.order - 1) u.val 2 ⟨1, by omega⟩ (by dsimp; omega) index out
  have hproducts : ∀ (index : Fin 1 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      (index' : Fin 1 → Fin 4)
      (out' : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U
        (fun z => nativeModelScalarTensorCoefficient b a index out z *
          nativeModelScalarTensorCoefficient b a index' out' z) 2 := by
    intro index out index' out'
    exact originalSobolev_canonicalCoverScalar_product_localFourierSobolev S hS q₀ s
      1 (S.order - 1) (by omega) u.val 2 0 0 (by simp; omega) index out index' out'
  have hbracket := nativeModelTensorCommutator_localFourier b U hU a a 2 hproducts
  rw [actualCoverCurvature_eq_canonical_polynomial]
  exact nativeModelWeakCurvature_localFourier b U a da R 2 hR hd hbracket index out

#print axioms actualCoverCurvature_localFourier_two
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverFourierTwo
