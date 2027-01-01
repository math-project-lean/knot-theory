import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
import KnotHolonomy.ContractRevision20261020.NativeModelWeakFourierSobolev

/-! Every member of the SAME canonical full-cover jet family has the
entire remaining Fourier order in the E21 coefficient carrier. All weak equations come from the actual
original core limit, including compact tests crossing the axis. Thus no
full-cover regularity or weak lift is added to the domain. This is only
forward regularity of a given completion element, not reverse density.
SOURCE CANDIDATE; not yet compiled or audited. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance e21CanonicalCoverFourierMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CanonicalCoverFourierBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The actual original Sobolev condition supplies all remaining
orders for the SAME full-cover coefficient, through the actual next jet. -/
theorem originalSobolev_canonicalCoverScalar_localFourierSobolev
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (ell : ℕ) :
    ∀ (j : Fin (k+1)), j.val+ell ≤ k →
      ∀ (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
        nativeLocalFourierSobolev
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
          (canonicalCoverScalarCoefficient S hS s degree k u j index out) (ell : ℝ) := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hB := (referenceCoverCoefficients_condition S hS s).1
  induction ell with
  | zero =>
      intro j hj index out
      simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero _ _
        (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j index out)
  | succ ell ih =>
      intro j hj
      let i : Fin k := ⟨j.val,by omega⟩
      have ha := ih i.castSucc (by dsimp [i]; omega)
      have hda := ih i.succ (by dsimp [i]; omega)
      have hgain := nativeModelWeakTensor_localFourier_gain KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) U hU hB
        (canonicalCoverTensor S hS s degree k u i.castSucc)
        (canonicalCoverTensor S hS s degree k u i.succ) (ell : ℝ) ha hda
        (fun direction index out test htest hcompact hsub =>
          originalSobolev_canonicalCoverScalar_test_identity S hS q₀ s degree k u
            i direction index out test htest hcompact hsub)
      have hell : ((ell+1 : ℕ) : ℝ) = (ell : ℝ)+1 := by simp
      rw [hell]
      convert hgain using 1 <;> rfl

include hS in
theorem originalSobolev_canonicalCoverZero_localFourierSobolev
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (index : Fin degree → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (canonicalCoverScalarCoefficient S hS s degree k u 0 index out) (k : ℝ) :=
  originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s degree k u k
    0 (by simp) index out

#print axioms originalSobolev_canonicalCoverScalar_localFourierSobolev
#print axioms originalSobolev_canonicalCoverZero_localFourierSobolev
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
