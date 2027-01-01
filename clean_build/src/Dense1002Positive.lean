import Outgoing1002JointGate
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
theorem dense950_positive {M:Type*} [TopologicalSpace M] (R:Set M) (f:M→ℝ)
 (dense:Dense R) (cont:Continuous f) (nz:∀x,f x≠0) (pos:∀x∈R,0<f x):∀x,0<f x :=by
 have sub:closure R⊆{x|0≤f x}:=closure_minimal (fun x hx=>le_of_lt (pos x hx))
  (isClosed_le continuous_const cont)
 rw [dense.closure_eq] at sub
 intro x
 exact lt_of_le_of_ne (sub (mem_univ x)) (Ne.symm (nz x))
#print axioms dense950_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
