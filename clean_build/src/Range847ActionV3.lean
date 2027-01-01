import Completion847Conjugacy
import Range837RelativeIsometry
noncomputable section
set_option autoImplicit false
open Set Function UniformSpace Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
def range847Action {A M:Type*} (h:A→M) (hh:Injective h) (t:A≃A) : range h ≃ range h :=
  (Equiv.ofInjective h hh).symm.trans (t.trans (Equiv.ofInjective h hh))
@[simp] theorem range847_action_coe {A M:Type*} (h:A→M) (hh:Injective h) (t:A≃A) (a:A):
    range847Action h hh t ⟨h a,⟨a,rfl⟩⟩=⟨h (t a),⟨t a,rfl⟩⟩ := by
  change (Equiv.ofInjective h hh) (t ((Equiv.ofInjective h hh).symm ((Equiv.ofInjective h hh) a)))=_
  rw [Equiv.symm_apply_apply]
  rfl
def range847Isometry {A M:Type*} (h:A→M) (hh:Injective h) (t:A≃A)
    [EMetricSpace (range h)]
    (cost:∀a b:A,edist (⟨h (t a),⟨t a,rfl⟩⟩:range h) ⟨h (t b),⟨t b,rfl⟩⟩=
      edist (⟨h a,⟨a,rfl⟩⟩:range h) ⟨h b,⟨b,rfl⟩⟩):range h ≃ᵢ range h := by
  refine ⟨range847Action h hh t,?_⟩
  rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩
  change edist (range847Action h hh t _) (range847Action h hh t _)=_
  rw [range847_action_coe,range847_action_coe]
  exact cost a b

theorem range847_coordinate_conjugacy {A M N:Type*} (f:A→M) (h:A→N)
    (hf:Injective f) (hh:Injective h) (t:A≃A) (v:range f):
    range837CoordinateEquiv f h hf hh (range847Action f hf t v)=
      range847Action h hh t (range837CoordinateEquiv f h hf hh v) := by
  rcases v with ⟨_,⟨a,rfl⟩⟩
  rw [range847_action_coe]
  have coe (a:A):range837CoordinateEquiv f h hf hh ⟨f a,⟨a,rfl⟩⟩=⟨h a,⟨a,rfl⟩⟩:=by
    change (Equiv.ofInjective h hh) ((Equiv.ofInjective f hf).symm ((Equiv.ofInjective f hf) a))=_
    rw [Equiv.symm_apply_apply]
    rfl
  rw [coe,coe,range847_action_coe]
theorem range847_iterate_coe {A M:Type*} (h:A→M) (hh:Injective h) (t:A≃A) (j:ℕ) (a:A):
    (range847Action h hh t)^[j] ⟨h a,⟨a,rfl⟩⟩=⟨h (t^[j] a),⟨t^[j] a,rfl⟩⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,range847_action_coe]
theorem range847_period {A M:Type*} (h:A→M) (hh:Injective h) (t:A≃A) (n:ℕ)
    (per:∀a,t^[n] a=a):∀z:range h,(range847Action h hh t)^[n] z=z := by
  rintro ⟨_,⟨a,rfl⟩⟩
  rw [range847_iterate_coe]
  simp only [per]
#print axioms range847Isometry
#print axioms range847_coordinate_conjugacy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
