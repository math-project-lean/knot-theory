import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import KnotHolonomy.Dots.SharedGeometry
noncomputable section
namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 580000
set_option maxRecDepth 8200

theorem low_slots {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E4 →L[ℝ] E4) (b c : ℝ) (hb : b = c)
    (s r : NativeOrdered 4 1 V) (t u : NativeOrdered 4 0 V) (a d : NativeOrdered 4 2 V)
    (hr : ∀ v, r v = b • s (fun i => L (v i)))
    (hu : ∀ v, u v = b • t (fun i => L (v i)))
    (hd : ∀ v, d v = b • a (fun i => L (v i))) :
    (∀ v : E4, r ![v] = c • s ![L v]) ∧ u Fin.elim0 = c • t Fin.elim0 ∧
      ∀ v : Fin 2 → E4, d v = c • a (fun i => L (v i)) := by
  subst c
  refine ⟨?_,?_,hd⟩
  · intro v
    have h : (fun i : Fin 1 => L (![v] i)) = ![L v] := by funext i; fin_cases i; rfl
    rw [hr,h]
  · have h : (fun i : Fin 0 => L (Fin.elim0 i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [hu,h]

#print axioms low_slots
end Knot036.Back
end
