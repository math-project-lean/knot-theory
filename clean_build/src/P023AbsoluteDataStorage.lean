import P023LocalBoundaryComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set CategoryTheory Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- One point, one actual homotopy, and one cylinder map feed both the form
integral and the original ordinary/admissible prism. -/
structure LocalStorage (X : Type) [TopologicalSpace X] (E : Set X)
    (Forms : (b : X) → (ℝ × X → X) → Type)
    (Chains : ∀ (b : X) (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b)),
      (∀ (t : unitInterval) (y : X), y ∈ E → H (t,y) ∈ E) → Prop) where
  point : X
  homotopy : (ContinuousMap.id X).Homotopy (ContinuousMap.const X point)
  fixes_point : ∀ t : unitInterval, homotopy (t,point) = point
  map : ℝ × X → X
  map_agrees : ∀ q : unitInterval × X, map (q.1.val,q.2) = homotopy q
  formData : Forms point map
  faceLaw : ∀ (t : unitInterval) (y : X), y ∈ E → homotopy (t,y) ∈ E
  certificate : Chains point homotopy faceLaw

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (V : TopologicalSpace.Opens (SC01.Filled x d n))
local instance : ∀ k, AddCommGroup (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, AddCommGroup (DR01.localRelative x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localRelative x d n hn V k) := fun _ => inferInstance

abbrev AbsoluteData :=
  LocalStorage V (P023OriginalLocalIntegration.openFace x d n hn V)
    (P023Forms.AbsoluteData x d n hn V)
    (P013Local.Certificate x d n hn (P023OriginalLocalIntegration.openFace x d n hn V)
      (P023OriginalLocalIntegration.inclusion x d n V))

/-- For a boundary intersection the local form data are the adopted DR01
data itself; the point, H, integral K and map are not chosen a second time. -/
def ofBoundary (L : DR01.ActualLocalDR01Data x d n hn V)
    (cert : P023Comparison.BoundaryCertificate x d n hn V L) :
    AbsoluteData x d n hn V where
  point := L.geometry.point
  homotopy := L.geometry.homotopy
  fixes_point := L.geometry.fixes_point
  map := L.geometry.map
  map_agrees := L.geometry.map_agrees
  formData := P023Forms.ofBoundary V L
  faceLaw := P023Comparison.boundaryFaceLaw x d n hn V L
  certificate := cert.toCertificate

theorem ofBoundary_integral (L : DR01.ActualLocalDR01Data x d n hn V)
    (cert : P023Comparison.BoundaryCertificate x d n hn V L) :
    (ofBoundary x d n hn V L cert).formData.K = L.K := rfl

#print axioms ofBoundary
#print axioms ofBoundary_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Actual
