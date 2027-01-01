import P023LocalComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
open SC20Actual SC22 P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (V : TopologicalSpace.Opens (SC01.Filled x d n))
local instance : ∀ k, AddCommGroup (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, AddCommGroup (DR01.localRelative x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localRelative x d n hn V k) := fun _ => inferInstance
variable (L : DR01.ActualLocalDR01Data x d n hn V)

def boundaryFaceLaw :
    ∀ (t : unitInterval) (y : V), y ∈ P023OriginalLocalIntegration.openFace x d n hn V →
      L.geometry.homotopy (t,y) ∈ P023OriginalLocalIntegration.openFace x d n hn V :=
  fun t y hy => L.geometry.preserves_boundary (t,y) hy

abbrev BoundaryCertificate :=
  P013Local.BoundaryCertificate x d n hn (P023OriginalLocalIntegration.openFace x d n hn V)
    (P023OriginalLocalIntegration.inclusion x d n V) L.geometry.point
    L.geometry.homotopy (boundaryFaceLaw x d n hn V L) L.geometry.point_boundary

variable (cert : BoundaryCertificate x d n hn V L)

/-- The relative primitive is the actual adopted DR01 Krel, with its literal
SC22 image on the original quotient chain complex. -/
theorem relative_integral_primitive (k : ℕ)
    (a : DR01.localRelative x d n hn V (k+1))
    (ha : DR01.localRelativeD x d n hn V (k+1) a = 0) :
    DR01.localRelativeD x d n hn V k (L.Krel k a) = a ∧
    relativeCochainD (P023OriginalLocalIntegration.pair x d n hn V) k
      (P023OriginalLocalIntegration.relative x d n hn V k (L.Krel k a)) =
      P023OriginalLocalIntegration.relative x d n hn V (k+1) a := by
  have he := P023Forms.relative_primitive V L k a ha
  exact ⟨he, P023OriginalLocalIntegration.relative_primitive x d n hn V k a (L.Krel k a) he⟩

include cert in
/-- The actual boundary endpoint lies in the original relative face.
Consequently every positive relative cocycle in all three original complexes
is exact; the ordinary/admissible proofs consume the same original H. -/
theorem boundary_positive_exact (k : ℕ) :
    (∀ a : DR01.localRelative x d n hn V (k+1),
      DR01.localRelativeD x d n hn V (k+1) a = 0 →
      ∃ eta, DR01.localRelativeD x d n hn V k eta = a) ∧
    (∀ a : RelativeCochain
      (P013Local.ordinarySSetPair (P023OriginalLocalIntegration.openFace x d n hn V)) (k+1),
      relativeCochainD
        (P013Local.ordinarySSetPair (P023OriginalLocalIntegration.openFace x d n hn V)) (k+1) a = 0 →
      ∃ eta, relativeCochainD
        (P013Local.ordinarySSetPair (P023OriginalLocalIntegration.openFace x d n hn V)) k eta = a) ∧
    (∀ a : RelativeCochain (P023OriginalLocalIntegration.pair x d n hn V) (k+1),
      relativeCochainD (P023OriginalLocalIntegration.pair x d n hn V) (k+1) a = 0 →
      ∃ eta, relativeCochainD (P023OriginalLocalIntegration.pair x d n hn V) k eta = a) := by
  refine ⟨?_, ordinary_relative_positive_exact
    (P023OriginalLocalIntegration.openFace x d n hn V) L.geometry.point L.geometry.homotopy
    (boundaryFaceLaw x d n hn V L) L.geometry.point_boundary k,
    admissible_relative_positive_exact x d n hn (P023OriginalLocalIntegration.inclusion x d n V)
      (P023OriginalLocalIntegration.openFace x d n hn V) L.geometry.point L.geometry.homotopy
      (boundaryFaceLaw x d n hn V L) L.geometry.point_boundary cert k⟩
  intro a ha
  exact ⟨L.Krel k a, P023Forms.relative_primitive V L k a ha⟩

include cert in
/-- Degree zero is zero on each original relative complex; this conclusion
is restricted to the genuine boundary contraction above. -/
theorem boundary_closed_zero :
    (∀ a : DR01.localRelative x d n hn V 0,
      DR01.localRelativeD x d n hn V 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain
      (P013Local.ordinarySSetPair (P023OriginalLocalIntegration.openFace x d n hn V)) 0,
      relativeCochainD
        (P013Local.ordinarySSetPair (P023OriginalLocalIntegration.openFace x d n hn V)) 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain (P023OriginalLocalIntegration.pair x d n hn V) 0,
      relativeCochainD (P023OriginalLocalIntegration.pair x d n hn V) 0 a = 0 → a = 0) :=
  ⟨P023Forms.relative_zero V L,
    ordinary_relative_closed_zero
      (P023OriginalLocalIntegration.openFace x d n hn V) L.geometry.point L.geometry.homotopy
      (boundaryFaceLaw x d n hn V L) L.geometry.point_boundary,
    admissible_relative_closed_zero x d n hn (P023OriginalLocalIntegration.inclusion x d n V)
      (P023OriginalLocalIntegration.openFace x d n hn V) L.geometry.point L.geometry.homotopy
      (boundaryFaceLaw x d n hn V L) L.geometry.point_boundary cert⟩

include L in
theorem boundary_zero_integral (a : DR01.localRelative x d n hn V 0)
    (ha : DR01.localRelativeD x d n hn V 0 a = 0) :
    a = 0 ∧ P023OriginalLocalIntegration.relative x d n hn V 0 a = 0 := by
  have he := P023Forms.relative_zero V L a ha
  refine ⟨he, ?_⟩
  rw [he]
  exact P023OriginalLocalIntegration.relative_zero x d n hn V 0

#print axioms relative_integral_primitive
#print axioms boundary_positive_exact
#print axioms boundary_closed_zero
#print axioms boundary_zero_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
