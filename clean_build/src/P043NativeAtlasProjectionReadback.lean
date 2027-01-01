import P043NativeScalarJets

/-! Actual native-arrow invariance descends to equal projections.
This is the original lift-completeness argument, checked before any
physical atlas or native tensor dictionary is instantiated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeAtlasProjectionReadback
universe u
variable {M : Type u} [TopologicalSpace M]

theorem invariant_value_eq_of_projection_eq
    (A : NativeAtlasData M) (L : NativeAtlasLaws A)
    (F : A.Chart → A.Model → ℝ)
    (hF : ∀ b z, z ∈ A.arrowDomain b →
      F (A.targetChart b) (A.arrow b z) = F (A.sourceChart b) z)
    (i j : A.Chart) (z y : A.Model)
    (hz : z ∈ A.domain i) (hy : y ∈ A.domain j)
    (hp : A.projection i z = A.projection j y) : F i z = F j y := by
  obtain ⟨b,hi,hj,hb,hby⟩ := L.lift_complete i j z y hz hy hp
  have H := hF b z hb
  rw [hi,hj,hby] at H
  exact H.symm

#print axioms invariant_value_eq_of_projection_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeAtlasProjectionReadback
