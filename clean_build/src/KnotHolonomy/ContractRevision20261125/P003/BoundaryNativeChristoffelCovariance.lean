import KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelCovariance
import KnotHolonomy.ContractRevision20261125.P003.BoundaryChristoffelKoszul
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric

/-! Covariance of the constructed literal inverse-Gram Christoffel formula.
The theorem applies to the actual original full-axis boundary metric below;
no connection transformation law is supplied as an additional hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffelCovariance
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryNativeChristoffel

universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

theorem derivative_eq_fderiv (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    (A.derivative a x).toContinuousLinearMap = fderiv ℝ (A.arrow a) x := by
  rw [A.derivative_eq a x hx,
    fderivWithin_of_isOpen (A.arrowDomain_open a) hx]

/-- The positive-convention Hessian correction is obtained from the actual
metric covariance and the literal inverse-Gram formula on both charts. -/
theorem christoffel_arrow (g : NativeMetricData A) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (v w : A.Model) :
    fderiv ℝ (A.arrow a) x (christoffel A g (A.sourceChart a) x v w) =
      fderiv ℝ (fderiv ℝ (A.arrow a)) x v w +
        christoffel A g (A.targetChart a) (A.arrow a x)
          (fderiv ℝ (A.arrow a) x v) (fderiv ℝ (A.arrow a) x w) := by
  have hs := A.arrowDomain_subset a hx
  have ht := A.arrow_mem a x hx
  have hg := ((g.smooth (A.sourceChart a)).contDiffAt
    ((A.domain_open _).mem_nhds hs)).differentiableAt (by simp)
  have hh := ((g.smooth (A.targetChart a)).contDiffAt
    ((A.domain_open _).mem_nhds ht)).differentiableAt (by simp)
  have hPhi : ContDiffAt ℝ 2 (A.arrow a) x :=
    ((A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hx)).of_le
      (by simp)
  have hJ : Surjective (fderiv ℝ (A.arrow a) x) := by
    rw [← derivative_eq_fderiv A a x hx]
    exact (A.derivative a x).surjective
  have hpull : ∀ᶠ y in 𝓝 x, ∀ v w,
      g.tensor (A.sourceChart a) y v w =
        g.tensor (A.targetChart a) (A.arrow a y)
          (fderiv ℝ (A.arrow a) y v) (fderiv ℝ (A.arrow a) y w) := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with y hy v w
    rw [← derivative_eq_fderiv A a y hy]
    exact (g.arrow_covariant a y hy v w).symm
  exact BoundaryChristoffelCovariance.christoffel_covariance
    (g.tensor (A.sourceChart a)) (g.tensor (A.targetChart a)) (A.arrow a) x
    (christoffel A g (A.sourceChart a) x)
    (christoffel A g (A.targetChart a) (A.arrow a x)) hg hh hPhi hJ
    (g.symmetric _ _ ht) (g.positive _ _ ht) hpull
    (BoundaryChristoffelKoszul.christoffel_koszul A g _ x hs)
    (BoundaryChristoffelKoszul.christoffel_koszul A g _ _ ht) v w

theorem christoffel_arrow_derivative (g : NativeMetricData A) (a : A.Arrow)
    (x : A.Model) (hx : x ∈ A.arrowDomain a) (v w : A.Model) :
    A.derivative a x (christoffel A g (A.sourceChart a) x v w) =
      fderiv ℝ (fderiv ℝ (A.arrow a)) x v w +
        christoffel A g (A.targetChart a) (A.arrow a x)
          (A.derivative a x v) (A.derivative a x w) := by
  have h := christoffel_arrow A g a x hx v w
  rw [← derivative_eq_fderiv A a x hx] at h
  exact h

section Actual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem actual_christoffel_arrow (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (a : (BoundaryActualAtlas.atlas S hS side).Arrow)
    (x : (BoundaryActualAtlas.atlas S hS side).Model)
    (hx : x ∈ (BoundaryActualAtlas.atlas S hS side).arrowDomain a)
    (v w : (BoundaryActualAtlas.atlas S hS side).Model) :
    (BoundaryActualAtlas.atlas S hS side).derivative a x
        (christoffel (BoundaryActualAtlas.atlas S hS side)
          (BoundaryActualMetric.metric S hS side)
          ((BoundaryActualAtlas.atlas S hS side).sourceChart a) x v w) =
      fderiv ℝ (fderiv ℝ ((BoundaryActualAtlas.atlas S hS side).arrow a)) x v w +
        christoffel (BoundaryActualAtlas.atlas S hS side)
          (BoundaryActualMetric.metric S hS side)
          ((BoundaryActualAtlas.atlas S hS side).targetChart a)
          ((BoundaryActualAtlas.atlas S hS side).arrow a x)
          ((BoundaryActualAtlas.atlas S hS side).derivative a x v)
          ((BoundaryActualAtlas.atlas S hS side).derivative a x w) :=
  christoffel_arrow_derivative (BoundaryActualAtlas.atlas S hS side)
    (BoundaryActualMetric.metric S hS side) a x hx v w

end Actual

#print axioms christoffel_arrow
#print axioms actual_christoffel_arrow

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffelCovariance
