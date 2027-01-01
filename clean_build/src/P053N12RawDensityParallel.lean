import KnotHolonomy.ContractRevision20261031.ActualNormalFiniteContinuity

/-! Finite-order regularity of the actual full-cover outward-time lift.
The original parallel equation and its original full-cover weak extension
are iterated to every finite order. There is no added parallel-field or
axis-smoothness hypothesis. This does not assert a smooth representative
or a global uniform cutoff estimate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
open KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftBounds
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension

universe u v
/-- Iteration of the actual native weak-partial gain. -/
theorem local_linearWeak_all_finite_orders
    {ι : Type v} [Fintype ι] (U : Set (Model 4)) (hU : IsOpen U)
    (f : ι → Model 4 → ℝ) (a : ι → Fin 4 → ι → Model 4 → ℝ)
    (hf : ∀ j, CovariantWeakSobolev.LocallyL2 U (f j))
    (ha : ∀ j d k, ContDiffOn ℝ ∞ (a j d k) U)
    (hw : ∀ j d test, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, (∑ k, a j d k x * f k x) * test x) =
        -(∫ x, f j x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 4) ℝ d))) :
    ∀ m : ℕ, ∀ j, nativeLocalFourierSobolev U (f j) (m:ℝ) := by
  intro m
  induction m with
  | zero =>
      intro j
      simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero U (f j) (hf j)
  | succ m ih =>
      intro j
      have hdf (d : Fin 4) : nativeLocalFourierSobolev U
          (fun x => ∑ k, a j d k x * f k x) (m:ℝ) :=
        nativeLocalFourierSobolev_finsetSum Finset.univ U (m:ℝ)
          (fun k x => a j d k x * f k x)
          (fun k => nativeLocalFourierSobolev_mul_contDiffOn hU (ih k) (ha j d k))
      simpa only [Nat.cast_add, Nat.cast_one] using
        nativeLocalFourierSobolev_gain_of_weakPartials U (f j)
          (fun d x => ∑ k, a j d k x * f k x) (m:ℝ) (ih j) hdf (hw j)

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The literal original time vector has arbitrary finite full-cover
Sobolev regularity on every actual tail patch, including its axis. -/
theorem actualNormalTimeLift_all_finite_orders
    (s : Completion.Surface d) (circle0 : Circle) (side : Bool)
    (anchor : ↥(physicalEndOpen S.completion side))
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
      z.val ∈ U → ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (m : ℕ) (j : Fin 4) :
    nativeLocalFourierSobolev U
      (fun z => (actualNormalEndFrameExtension S hS s circle0 side anchor z 0).ofLp j)
      (m:ℝ) := by
  let X : Fin 4 → Model 4 → ℝ := fun k z =>
    (actualNormalEndFrameExtension S hS s circle0 side anchor z 0).ofLp k
  let A : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun k a l z =>
    -CovariantSobolev.christoffel (actualAtlasCoverSmoothMetric S hS s) 0 z k a l
  apply local_linearWeak_all_finite_orders U hU X A
    (actualNormalTimeLift_coordinate_locallyL2 S hS s circle0 side anchor U hUc hUtail)
    _ _ m j
  · intro k a l
    have hh := nativeChristoffel_contDiffOn (actualAtlasCoverSmoothMetric S hS s) 0 k a l
    rw [extChartAt_model_space_eq_id] at hh
    exact (hh.mono (Set.subset_univ U)).neg
  · intro k a test ht hc hs
    have hw := actualNormalTimeLift_weak_partial S hS s circle0 side anchor U hU hUc hUtail a k test ht hc hs
    simpa only [A, X, actualNormalTimeWeakPartial, neg_mul, Finset.sum_neg_distrib] using hw

#print axioms local_linearWeak_all_finite_orders
#print axioms actualNormalTimeLift_all_finite_orders
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
