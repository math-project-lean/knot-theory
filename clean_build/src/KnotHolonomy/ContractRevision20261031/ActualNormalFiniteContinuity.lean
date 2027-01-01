import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing
import KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftBounds

/-!
Only three finite gains in the original Model4 are used to obtain the
continuous representatives needed at an actual normal-cover fixed point.
The original weak partials and original smooth coefficients are retained.
This is not an all-orders regularity or index theorem.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualNormalFiniteContinuity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

/-- Three actual derivative gains suffice for C0 in dimension four. -/
theorem local_linearWeak_four_continuous
    {ι : Type*} [Fintype ι]
    (U : Set (Model 4)) (hU : IsOpen U)
    (f : ι → Model 4 → ℝ) (a : ι → Fin 4 → ι → Model 4 → ℝ)
    (hf : ∀ j, LocallyL2 U (f j))
    (ha : ∀ j d k, ContDiffOn ℝ ∞ (a j d k) U)
    (hw : ∀ j d, ∀ test : Model 4 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, (∑ k, a j d k x * f k x) * test x) =
        -(∫ x, f j x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 4) ℝ d))) :
    ∀ j, ∃ g : Model 4 → ℝ, ContinuousOn g U ∧ f j =ᵐ[volume.restrict U] g := by
  classical
  let df : ι → Fin 4 → Model 4 → ℝ := fun j d x => ∑ k, a j d k x * f k x
  have hdf (s : ℝ) (hs : ∀ j, nativeLocalFourierSobolev U (f j) s) (j : ι) (d : Fin 4) :
      nativeLocalFourierSobolev U (df j d) s := by
    exact nativeLocalFourierSobolev_finsetSum Finset.univ U s _
      (fun k => nativeLocalFourierSobolev_mul_contDiffOn hU (hs k) (ha j d k))
  have gain (s : ℝ) (hs : ∀ j, nativeLocalFourierSobolev U (f j) s) :
      ∀ j, nativeLocalFourierSobolev U (f j) (s+1) := by
    intro j
    exact nativeLocalFourierSobolev_gain_of_weakPartials U (f j) (df j) s
      (hs j) (hdf s hs j) (hw j)
  have h0 : ∀ j, nativeLocalFourierSobolev U (f j) 0 :=
    fun j => nativeLocalFourierSobolev_order_zero U (f j) (hf j)
  have h3 := gain _ (gain _ (gain _ h0))
  intro j
  have hj : nativeLocalFourierSobolev U (f j) 3 := by convert h3 j using 1 <;> norm_num
  exact nativeLocalFourierSobolev_continuous_representative U hU (f j) 3 (by norm_num) hj

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeNormalCoverMetricRegularity NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalTimeLiftBounds

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

/-- Apply the finite gain directly to the existing literal time-lift
weak partials. No regularity on the normal axis is an input. -/
theorem actualNormalTimeLift_coordinate_continuous_representative
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∀ j : Fin 4, ∃ g : Model 4 → ℝ, ContinuousOn g U ∧
      (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 j)
        =ᵐ[volume.restrict U] g := by
  let X : Fin 4 → Model 4 → ℝ :=
    fun j z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 j
  let A : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ :=
    fun j d k z => -christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j d k
  apply local_linearWeak_four_continuous U hU X A
    (actualNormalTimeLift_coordinate_locallyL2 S hS s circle0 side anchor U hUc hUtail)
  · intro j d k
    have hh : ContDiffOn ℝ ∞
        (fun z => christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z j d k) univ := by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target] using
        nativeChristoffel_contDiffOn (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) j d k
    exact (hh.mono (subset_univ U)).neg
  · intro j d test ht hc hs
    simpa only [X, A, actualNormalTimeWeakPartial, neg_mul, Finset.sum_neg_distrib] using
      actualNormalTimeLift_weak_partial S hS s circle0 side anchor U hU hUc hUtail d j test ht hc hs

#print axioms local_linearWeak_four_continuous
#print axioms actualNormalTimeLift_coordinate_continuous_representative
end KnotHolonomy.ContractRevision20261031.ActualNormalFiniteContinuity
end
