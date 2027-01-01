import P029FiniteFiltration
import P022DR04ActualGlobalConsumer

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Bridge
open SC01

universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
variable (hD : ∀ k, (D (k+1)).comp (D k) = 0)
variable (hE : ∀ k, (E (k+1)).comp (E k) = 0)
variable (f : ∀ k, V k →ₗ[ℂ] W k)
variable (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))

/-- Local-to-global representative witnesses imply a genuine isomorphism on
exactly SC01's quotient by boundaries, with no assumed cohomology inverse. -/
theorem induced_bijective
    (w : P029FiniteFiltration.ComparisonWitness V W
      (fun k => (D k).toAddMonoidHom) (fun k => (E k).toAddMonoidHom)
      (fun k => (f k).toAddMonoidHom)) (q : ℕ) :
    Function.Bijective (inducedCohomologyMap D E hD hE f hf q) := by
  have hz : ∀ z, inducedCohomologyMap D E hD hE f hf q z = 0 → z = 0 := by
    intro z
    refine Quotient.inductionOn' z ?_
    intro a ha
    have hm : cycleMap D E f hf q a ∈ Boundaries E hE q :=
      (Submodule.Quotient.mk_eq_zero _).mp ha
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    cases q with
    | zero =>
      have he : f 0 a.val = 0 := by
        have he : cycleMap D E f hf 0 a = 0 := hm
        exact congrArg Subtype.val he
      have he : a.val = 0 := w.kernel_zero a.val a.property he
      exact Subtype.ext he
    | succ q =>
      obtain ⟨b,hb⟩ := hm
      have he : f (q+1) a.val = E q b := (congrArg Subtype.val hb).symm
      obtain ⟨c,hc⟩ := w.kernel_succ q a.val b a.property he
      exact ⟨c, Subtype.ext hc⟩
  refine ⟨?_, ?_⟩
  · intro a b h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, h, sub_self]
  · intro z
    refine Quotient.inductionOn' z ?_
    intro b
    cases q with
    | zero =>
      obtain ⟨a,ha,hf'⟩ := w.lift_zero b.val b.property
      refine ⟨(Boundaries D hD 0).mkQ ⟨a,ha⟩, ?_⟩
      change (Boundaries E hE 0).mkQ (cycleMap D E f hf 0 ⟨a,ha⟩) =
        (Boundaries E hE 0).mkQ b
      congr 1
      exact Subtype.ext hf'
    | succ q =>
      obtain ⟨a,c,ha,hc⟩ := w.lift_succ q b.val b.property
      refine ⟨(Boundaries D hD (q+1)).mkQ ⟨a,ha⟩, ?_⟩
      apply sub_eq_zero.mp
      change (Boundaries E hE (q+1)).mkQ (cycleMap D E f hf (q+1) ⟨a,ha⟩) - (Boundaries E hE (q+1)).mkQ b = 0
      rw [← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨-c, ?_⟩
      apply Subtype.ext
      change E q (-c) = f (q+1) a - b.val
      change b.val - f (q+1) a = E q c at hc
      rw [map_neg, ← hc]
      abel

def inducedEquiv
    (w : P029FiniteFiltration.ComparisonWitness V W
      (fun k => (D k).toAddMonoidHom) (fun k => (E k).toAddMonoidHom)
      (fun k => (f k).toAddMonoidHom)) (q : ℕ) :
    Cohomology D hD q ≃ₗ[ℂ] Cohomology E hE q :=
  LinearEquiv.ofBijective (inducedCohomologyMap D E hD hE f hf q)
    (induced_bijective D E hD hE f hf w q)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Bridge
