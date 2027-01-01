import P026MetricLie
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An internal germs witness. Actual original overlap constructions supply it;
it is not an input to any original C0/C1 theorem. -/
structure LocalFibreExtension (U R : Set X) (raw : X → V →L[ℝ] W) (x : X) where
  domain : Set X
  open_domain : IsOpen domain
  mem_domain : x ∈ domain
  subset_domain : domain ⊆ U
  equiv : X → V ≃ₗᵢ[ℝ] W
  smooth : ContDiffOn ℝ ∞
    (fun y => (equiv y).toContinuousLinearEquiv.toContinuousLinearMap) domain
  regular_read : ∀ y ∈ domain, y ∈ R →
    (equiv y).toContinuousLinearEquiv.toContinuousLinearMap = raw y

namespace LocalFibreExtension
variable {U R : Set X} {raw : X → V →L[ℝ] W} {x x' : X}
  (G : LocalFibreExtension U R raw x) (H : LocalFibreExtension U R raw x')

/-- Two true smooth germs extensions coincide, including on the divisor,
because they coincide in the original ordinary fibre on a dense set. -/
theorem agree (density : U ⊆ closure R) (z : X)
    (hzG : z ∈ G.domain) (hzH : z ∈ H.domain) : G.equiv z = H.equiv z := by
  let D := G.domain ∩ H.domain
  have oD : IsOpen D := G.open_domain.inter H.open_domain
  have eqreg : EqOn
      (fun y => (G.equiv y).toContinuousLinearEquiv.toContinuousLinearMap)
      (fun y => (H.equiv y).toContinuousLinearEquiv.toContinuousLinearMap) (D ∩ R) := by
    intro y hy
    exact (G.regular_read y hy.1.1 hy.2).trans (H.regular_read y hy.1.2 hy.2).symm
  have hden : D ⊆ closure (D ∩ R) := by
    intro y hy
    exact oD.inter_closure ⟨hy, density (G.subset_domain hy.1)⟩
  have same := eqreg.of_subset_closure
    (G.smooth.continuousOn.mono inter_subset_left)
    (H.smooth.continuousOn.mono inter_subset_right) inter_subset_left hden ⟨hzG,hzH⟩
  apply LinearIsometryEquiv.ext
  intro a
  exact congrArg (fun f : V →L[ℝ] W => f a) same

end LocalFibreExtension

variable (U R : Set X) (raw : X → V →L[ℝ] W)
  (base : V ≃ₗᵢ[ℝ] W)
  (germs : ∀ x ∈ U, Nonempty (LocalFibreExtension U R raw x))

/-- Glue germs true fibre comparisons by their forced dense ordinary values. -/
def glueFibreExtension (x : X) : V ≃ₗᵢ[ℝ] W := by
  classical
  exact if hx : x ∈ U then (Classical.choice (germs x hx)).equiv x else base

theorem glueFibreExtension_eq_local (density : U ⊆ closure R)
    {x : X} (G : LocalFibreExtension U R raw x) (y : X) (hy : y ∈ G.domain) :
    glueFibreExtension U R raw base germs y = G.equiv y := by
  have hyU := G.subset_domain hy
  rw [glueFibreExtension, dite_eq_left hyU]
  exact (Classical.choice (germs y hyU)).agree G density y
    (Classical.choice (germs y hyU)).mem_domain hy

theorem glueFibreExtension_smooth (density : U ⊆ closure R) :
    ContDiffOn ℝ ∞
      (fun x => (glueFibreExtension U R raw base germs x).toContinuousLinearEquiv.toContinuousLinearMap) U := by
  intro x hx
  let G := Classical.choice (germs x hx)
  have eqnear :
      (fun y => (glueFibreExtension U R raw base germs y).toContinuousLinearEquiv.toContinuousLinearMap)
        =ᶠ[𝓝 x] (fun y => (G.equiv y).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [G.open_domain.mem_nhds G.mem_domain] with y hy
    rw [glueFibreExtension_eq_local U R raw base germs density G y hy]
  exact ((G.smooth.contDiffAt (G.open_domain.mem_nhds G.mem_domain)).congr_of_eventuallyEq
    eqnear).contDiffWithinAt

theorem glueFibreExtension_regular (x : X) (hx : x ∈ U) (hr : x ∈ R) :
    (glueFibreExtension U R raw base germs x).toContinuousLinearEquiv.toContinuousLinearMap = raw x := by
  rw [glueFibreExtension, dite_eq_left hx]
  exact (Classical.choice (germs x hx)).regular_read x (Classical.choice (germs x hx)).mem_domain hr

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction

