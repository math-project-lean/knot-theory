import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverProductMembership
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverScalarLimits
import KnotHolonomy.ContractRevision20261020.NativeModelPartialProductRegularity
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierCongruence

/-! Local Fourier orders of products of the SAME full-cover canonical
jets. The induction expands each actual ordinary partial using the same
next tensor and the actual smooth B/Gamma. It therefore retains all
connection and metric terms without assuming a new derivation rule. -/
/-! E21 SOURCE CANDIDATE. Compact L4 for nonterminal jets, H3-to-local-
L-infinity for the SAME zero jet at the terminal budget, and the SAME
actual B/Gamma weak product equation are used. No L-infinity convergence
of the approximants or global L4 condition is assumed. -/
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

local instance e21CoverProductRegularityMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CoverProductRegularityBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The complete original derivative budget controls the actual product
of these two specified canonical cover coefficients. -/
theorem originalSobolev_canonicalCoverScalar_product_localFourierSobolev
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ) (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (ell : ℕ) :
    ∀ (j l : Fin (k+1)), j.val+l.val+ell ≤ k →
      ∀ (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
        (index' : Fin (tensorRank degree l.val) → Fin 4) (out' : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
        nativeLocalFourierSobolev
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
          (fun z => canonicalCoverScalarCoefficient S hS s degree k u j index out z*
            canonicalCoverScalarCoefficient S hS s degree k u l index' out' z) (ell : ℝ) := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hB := (referenceCoverCoefficients_condition S hS s).1
  induction ell with
  | zero =>
      intro j l hjl index out index' out'
      simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero _ _
        (originalSobolev_canonicalCoverScalar_product_locallyL2 S hS q₀ s degree k hk u
          j l (by omega) index out index' out')
  | succ ell ih =>
      intro j l hjl index out index' out'
      let j' : Fin k := ⟨j.val,by omega⟩
      let l' : Fin k := ⟨l.val,by omega⟩
      have hbase := ih j'.castSucc l'.castSucc (by dsimp [j',l']; omega)
      have hnext := ih j'.succ l'.castSucc (by dsimp [j',l']; omega)
      have hbaseSwap := ih l'.castSucc j'.castSucc (by dsimp [j',l']; omega)
      have hnextSwap := ih l'.succ j'.castSucc (by dsimp [j',l']; omega)
      have hleft (i : Fin 4) : nativeLocalFourierSobolev U
          (fun z => canonicalCoverScalarPartial S hS s degree k u j' i index out z*
            canonicalCoverScalarCoefficient S hS s degree k u l'.castSucc index' out' z) (ell : ℝ) :=
        nativeModelScalarPartial_mul_localFourierSobolev KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) U hU hB
          (canonicalCoverTensor S hS s degree k u j'.castSucc)
          (canonicalCoverTensor S hS s degree k u j'.succ)
          (canonicalCoverTensor S hS s degree k u l'.castSucc)
          (ell : ℝ) hbase hnext i index out index' out'
      have hright (i : Fin 4) : nativeLocalFourierSobolev U
          (fun z => canonicalCoverScalarCoefficient S hS s degree k u j'.castSucc index out z*
            canonicalCoverScalarPartial S hS s degree k u l' i index' out' z) (ell : ℝ) := by
        have h : nativeLocalFourierSobolev U
            (fun z => canonicalCoverScalarPartial S hS s degree k u l' i index' out' z*
              canonicalCoverScalarCoefficient S hS s degree k u j'.castSucc index out z) (ell : ℝ) :=
          nativeModelScalarPartial_mul_localFourierSobolev KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) U hU hB
            (canonicalCoverTensor S hS s degree k u l'.castSucc)
            (canonicalCoverTensor S hS s degree k u l'.succ)
            (canonicalCoverTensor S hS s degree k u j'.castSucc)
            (ell : ℝ) hbaseSwap hnextSwap i index' out' index out
        apply nativeLocalFourierSobolev_of_ae_eq h
        exact Eventually.of_forall (fun z => mul_comm _ _)
      have hgain := nativeLocalFourierSobolev_gain_of_weakPartials U
        (fun z => canonicalCoverScalarCoefficient S hS s degree k u j'.castSucc index out z*
          canonicalCoverScalarCoefficient S hS s degree k u l'.castSucc index' out' z)
        (fun i z => canonicalCoverScalarPartial S hS s degree k u j' i index out z*
            canonicalCoverScalarCoefficient S hS s degree k u l'.castSucc index' out' z+
          canonicalCoverScalarCoefficient S hS s degree k u j'.castSucc index out z*
            canonicalCoverScalarPartial S hS s degree k u l' i index' out' z)
        (ell : ℝ) (hbase index out index' out')
        (fun i => nativeLocalFourierSobolev_add (hleft i) (hright i))
        (fun i => originalSobolev_canonicalCoverScalar_product_test_identity S hS q₀ s degree k u
          j' l' i index out index' out')
      have hell : ((ell+1 : ℕ) : ℝ) = (ell : ℝ)+1 := by simp
      rw [hell]
      exact hgain

#print axioms originalSobolev_canonicalCoverScalar_product_localFourierSobolev
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
