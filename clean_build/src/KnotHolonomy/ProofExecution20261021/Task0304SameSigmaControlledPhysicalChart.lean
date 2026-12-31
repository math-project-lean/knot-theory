import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
open scoped _root_.Topology
open Set
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart (E4)
set_option autoImplicit false
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304SameSigmaControlledPhysicalChart

/-- Transport a given parameter chart to the same physical subset, preserving its
entire target and its actual inverse formula. No new physical packet is chosen. -/
theorem given_parameter_chart_on_same_physical_sigma
    (X : Type v) [TopologicalSpace X]
    (K : Set E4) (g : X → E4) (hmem : ∀ x : X, g x ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : X => (⟨g x, hmem x⟩ : ↥K)))
    (chi : OpenPartialHomeomorph X Plane) (p : X) :
    let Sigma : Type u := ULift.{u} ↥K
    let iSigma : Sigma → E4 := fun s => s.down.val
    ∃ chiSigma : OpenPartialHomeomorph Sigma Plane,
      chiSigma.target = chi.target ∧
      (∀ z : Plane, iSigma (chiSigma.symm z) = g (chi.symm z)) ∧
      (∀ x : X, x ∈ chi.source →
        (ULift.up (⟨g x, hmem x⟩ : ↥K) : Sigma) ∈ chiSigma.source ∧
        chiSigma (ULift.up (⟨g x, hmem x⟩ : ↥K) : Sigma) = chi x) := by
  letI : Nonempty X := ⟨p⟩
  let j : X → ↥K := fun x => ⟨g x, hmem x⟩
  let U : ↥K ≃ₜ ULift.{u} ↥K := Homeomorph.ulift.symm
  let jLift : X → ULift.{u} ↥K := fun x => ULift.up (j x)
  have hLift : _root_.Topology.IsOpenEmbedding jLift := U.isOpenEmbedding.comp hopen
  let L : OpenPartialHomeomorph X (ULift.{u} ↥K) :=
    hLift.toOpenPartialHomeomorph jLift
  let chiSigma : OpenPartialHomeomorph (ULift.{u} ↥K) Plane := L.symm.trans chi
  have hLsource : L.source = univ := rfl
  refine ⟨chiSigma, ?_, ?_, ?_⟩
  · change (L.symm.trans chi).target = chi.target
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hLsource]
    simp only [preimage_univ, inter_univ]
  · intro z
    rfl
  · intro x hx
    have hxL : x ∈ L.source := by rw [hLsource]; exact mem_univ x
    have hleft : L.symm (jLift x) = x := L.left_inv hxL
    constructor
    · change jLift x ∈ L.symm.source ∧ L.symm (jLift x) ∈ chi.source
      refine ⟨L.map_source hxL, ?_⟩
      rwa [hleft]
    · change chi (L.symm (jLift x)) = chi x
      rw [hleft]

end KnotHolonomy.ProofExecution20261021.Task0304SameSigmaControlledPhysicalChart
