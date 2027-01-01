import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricCovariance

/-! The actual full-axis NativeMetricData of the original two boundaries.
It is the exact original patched metric off axis, with its proved smooth
true-speed extension on the original full charts. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryActualChartSelection BoundaryActualChartGeometry
open BoundaryMetricCovariance
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem actual_inner (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side)) (x : E3)
    (hx : x ∈ actualDomain S hS side i) :
    InnerAt (ASDGeometry.endKnot (K := K) side) i x := by
  cases i with
  | inl c => exact (nativeDomain_inner S hS side c hx).le
  | inr p => trivial

def deckArrow (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side))
    (g : ZMod (chartOrder n i)) : ActualArrow (ASDGeometry.endKnot (K := K) side) n where
  source := i
  target := i
  domain := actualDomain S hS side i
  domain_open := actualDomain_open S hS side i
  domain_subset := actualDomain_subset S hS side i
  toFun := chartDeck n hS.metric.1.ne' i g
  mapsTo := fun _ hx => actualDomain_subset S hS side i (actualDomain_deck S hS side i g hx)
  projection := fun x _ => chartDeck_projection _ n hS.metric.1.ne' i g x
  localDiffeomorph := fun x _ => PartialDiffeomorph.isLocalDiffeomorphAt
    𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞
      (chartDeck n hS.metric.1.ne' i g).toDiffeomorph.toPartialDiffeomorph (mem_univ x)

theorem deckArrow_derivative (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (i : BoundaryChart (ASDGeometry.endKnot (K := K) side))
    (g : ZMod (chartOrder n i)) (x : E3) (hx : x ∈ actualDomain S hS side i) :
    (arrowDerivative (deckArrow S hS side i g) x).toContinuousLinearMap =
      (chartDeck n hS.metric.1.ne' i g).toContinuousLinearMap := by
  rw [arrowDerivative_eq _ x hx]
  change fderivWithin ℝ (chartDeck n hS.metric.1.ne' i g) (actualDomain S hS side i) x = _
  rw [fderivWithin_of_isOpen (actualDomain_open S hS side i) hx]
  exact (chartDeck n hS.metric.1.ne' i g).hasFDerivAt.fderiv

def metric (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    NativeMetricData (BoundaryActualAtlas.atlas S hS side) where
  tensor := tensor (ASDGeometry.endKnot (K := K) side) n
  smooth := fun i => (tensor_smooth _ n i).mono (actualDomain_subset S hS side i)
  symmetric := by
    intro i x hx v w
    cases i with
    | inl c => exact BoundaryFullChartMetric.tensor_symmetric _ c x v w
    | inr p => exact BoundaryOriginalMetric.tensor_symmetric _ (n : ℝ) p x v w
  positive := by
    intro i x hx v hv
    cases i with
    | inl c =>
      exact BoundaryFullChartMetric.tensor_positive _ c x
        (nativeDomain_subset S hS side c hx).1 v hv
    | inr p =>
      exact BoundaryOriginalMetric.tensor_positive _ (Nat.cast_ne_zero.mpr hS.metric.1.ne')
        p x hx v hv
  deck_covariant := by
    intro i g x hx v w
    have h := covariance _ n hS.metric.1.ne' (deckArrow S hS side i g)
      (fun y hy => ⟨actual_inner S hS side i y hy,
        actual_inner S hS side i _ (actualDomain_deck S hS side i g hy)⟩) x hx v w
    have hd := deckArrow_derivative S hS side i g x hx
    have hv := congrArg (fun L : E3 →L[ℝ] E3 => L v) hd
    have hw := congrArg (fun L : E3 →L[ℝ] E3 => L w) hd
    change arrowDerivative (deckArrow S hS side i g) x v = chartDeck n hS.metric.1.ne' i g v at hv
    change arrowDerivative (deckArrow S hS side i g) x w = chartDeck n hS.metric.1.ne' i g w at hw
    rw [hv,hw] at h
    exact h
  arrow_covariant := by
    intro a x hx v w
    exact covariance _ n hS.metric.1.ne' (BoundaryActualAtlas.arrow S hS side a)
      (fun y hy => ⟨actual_inner S hS side _ y (BoundaryActualAtlas.arrow_source S hS side a hy),
        actual_inner S hS side _ _ (BoundaryActualAtlas.arrow_target S hS side a hy)⟩)
      x hx v w

@[simp] theorem metric_full (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x v w : E3) :
    (metric S hS side).tensor (.inl c) x v w =
      BoundaryFullChartMetric.tensor (ASDGeometry.endKnot (K := K) side) c x v w := rfl
@[simp] theorem metric_regular (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (p : Complement (ASDGeometry.endKnot (K := K) side)) (x v w : E3) :
    (metric S hS side).tensor (.inr p) x v w =
      BoundaryOriginalMetric.tensor (ASDGeometry.endKnot (K := K) side) (n : ℝ) p x v w := rfl

#print axioms metric
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric
