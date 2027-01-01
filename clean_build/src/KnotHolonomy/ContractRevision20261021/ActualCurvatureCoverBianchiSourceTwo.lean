import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverFourierTwo
import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureLowerFourier

/-!
H2 of the literal cyclic lower Bianchi source of the SAME actual full
curvature. Exact Jacobi cancellation is used before the regularity bound:
the remaining terms involve only F, a*Fref and a*da from the SAME family.
The original Raw order four supplies the required derivative budgets.
SOURCE CANDIDATE; the actual weak Bianchi equation is a separate theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchiSourceTwo
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverFourierTwo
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

theorem actualCoverBianchiSource_localFourier_two
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j k : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualCoverBianchiSource S hS s u i j k out) 2 := by
  have hm : 4 ≤ S.order := hS.order_admissible
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let a := canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0
  let da := canonicalCoverTensor S hS s 1 (S.order - 1) u.val ⟨1, by omega⟩
  let R := recoveredCoverTensor (referenceCoverCoefficients S hS s)
  have hF : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da R) index out) 2 := by
    intro index out
    have h := actualCoverCurvature_localFourier_two S hS q₀ s u index out
    simpa only [actualCoverCurvature_eq_canonical_polynomial] using h
  have ha : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b a index out) 2 := by
    intro index out
    exact originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s
      1 (S.order - 1) u.val 2 0 (by simp; omega) index out
  have hR : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a R) index out) 2 := by
    apply nativeModelTensorCommutator_localFourier b U hU a R 2
    intro index out index' out'
    have hc := nativeModelScalarTensorCoefficient_contDiffOn b U R
      (referenceCoverTensor_contDiffOn S hS s) index' out'
    have h := nativeLocalFourierSobolev_mul_contDiffOn hU (ha index out) hc
    apply nativeLocalFourierSobolev_of_ae_eq h
    exact Eventually.of_forall (fun z => mul_comm _ _)
  have hD : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) index out) 2 := by
    apply nativeModelTensorCommutator_localFourier b U hU a da 2
    intro index out index' out'
    exact originalSobolev_canonicalCoverScalar_product_localFourierSobolev S hS q₀ s
      1 (S.order - 1) (by omega) u.val 2 0 ⟨1, by omega⟩
      (by dsimp; omega) index out index' out'
  have h := nativeLocalFourierSobolev_neg
    (nativeModelCurvatureLower_cyclic_localFourier b U hU
      (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s).1
      a da R 2 hF hR hD i j k out)
  have hsource : actualCoverBianchiSource S hS s u i j k out =
      -(fun z =>
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s)
            a (nativeModelWeakCurvature a da R) i j k out z -
          nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s)
            a (nativeModelWeakCurvature a da R) j i k out z +
        nativeModelCurvatureLowerCoefficient b (referenceCoverCoefficients S hS s)
            a (nativeModelWeakCurvature a da R) k i j out z) := by
    funext z
    rfl
  rw [hsource]
  exact h

#print axioms actualCoverBianchiSource_localFourier_two
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchiSourceTwo
