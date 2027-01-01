import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Basic

/-!
# Storage for the DR01 result

These records only factor the generation of structure projections away from
the large actual carrier expressions. The actual specialization supplies
SC01's unchanged form spaces, differentials, trace kernel and integral
readback predicate, and the unchanged GC12 cover and face.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

/-- Storage for the exact ordinary and relative contraction equations. -/
structure LocalDR01Storage
    (Geometry : Type*) (Forms Relative : ℕ → Type*)
    [∀ k, AddCommGroup (Forms k)] [∀ k, Module ℂ (Forms k)]
    [∀ k, AddCommGroup (Relative k)] [∀ k, Module ℂ (Relative k)]
    (d : ∀ k, Forms k →ₗ[ℂ] Forms (k + 1))
    (dRel : ∀ k, Relative k →ₗ[ℂ] Relative (k + 1))
    (underlying : ∀ k, Relative k →ₗ[ℂ] Forms k)
    (readback : Geometry → (∀ k, Forms (k + 1) →ₗ[ℂ] Forms k) → Prop)
    (endpoint : Geometry → ∀ k, Forms k →ₗ[ℂ] Forms k) where
  geometry : Geometry
  K : ∀ k, Forms (k + 1) →ₗ[ℂ] Forms k
  integral_readback : readback geometry K
  Krel : ∀ k, Relative (k + 1) →ₗ[ℂ] Relative k
  relative_underlying : ∀ k (a : Relative (k + 1)),
    underlying k (Krel k a) = K k (underlying (k + 1) a)
  absolute_positive : ∀ k (a : Forms (k + 1)),
    d k (K k a) + K (k + 1) (d (k + 1) a) = a - endpoint geometry (k + 1) a
  absolute_zero : ∀ a : Forms 0, K 0 (d 0 a) = a - endpoint geometry 0 a
  relative_positive : ∀ k (a : Relative (k + 1)),
    dRel k (Krel k a) + Krel (k + 1) (dRel (k + 1) a) = a
  relative_zero : ∀ a : Relative 0, Krel 0 (dRel 0 a) = a

/-- Storage for the original finite cover and its specified nonempty
boundary intersections; `Local` is specialized to the exact actual opens. -/
structure FiniteCoverDR01Storage
    {M : Type*} [TopologicalSpace M] (F U : Set M) (SC GC : Prop)
    (Local : (S : F → Set M) → (labels : Finset F) → (∀ p, IsOpen (S p)) →
      (J : Set F) → J ⊆ (↑labels : Set F) → Type*) where
  sc01 : SC
  gc12 : GC
  S : F → Set M
  labels : Finset F
  open_sets : ∀ p, IsOpen (S p)
  cover : F ⊆ ⋃ p ∈ labels, S p
  localData : ∀ J : Set F, J.Nonempty → ∀ hJ : J ⊆ (↑labels : Set F),
    (∀ p ∈ J, p.val ∉ U) → ((⋂ p ∈ J, S p) ∩ F).Nonempty →
    Local S labels open_sets J hJ

#print axioms LocalDR01Storage
#print axioms FiniteCoverDR01Storage

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
