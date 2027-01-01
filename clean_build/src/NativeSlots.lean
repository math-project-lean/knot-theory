import NativeInner
/-! Two scalar/alternating slot readings detect equality in the native target. -/
noncomputable section
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open Knot036.Excision.Piece
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
variable (A : OriginalNativeAnalyticChannel)
  {T : Type*} [AddCommGroup T] [Module ℝ T]
  (K : T ≃ₗ[ℝ] A.TargetCore) (V : ℝ → T ≃ₗ[ℝ] T)
  (r : ℝ) (f g : A.TargetCore)

theorem target_slots
    (h : ∀ b : T, g = K b → ∀ i z, z ∈ A.atlas.domain i →
      f.1.val i z Fin.elim0 = (K (V r b)).1.val i z Fin.elim0 ∧
      f.2.val.val i z = (K (V r b)).2.val.val i z) :
    f = moved K V r g := by
  obtain ⟨b,rfl⟩ := K.surjective g
  rw [moved_core]
  apply Prod.ext
  · apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hv]
    exact (h b rfl i z hz).1
  · apply Subtype.ext
    exact NativeCompactCore.ext_on (fun i z hz => (h b rfl i z hz).2)

#print axioms target_slots
end Knot036.NativeGraph
end
