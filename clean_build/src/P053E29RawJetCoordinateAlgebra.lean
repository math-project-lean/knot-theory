import P053E29RawOriginalJetConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function
open scoped Topology
namespace KnotHolonomy.P036JetCoordinateAlgebra
open KnotHolonomy.ContractRevision20261117.SourceForward0306
universe v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {N d r : ℕ}

/-- Matrix coefficients are those of the same linear map in the same basis. -/
theorem basis_linearMap_apply (b : Module.Basis (Fin N) ℝ V)
    (L : V →L[ℝ] V) (w : V) (out : Fin N) :
    b.repr (L w) out =
      ∑ input : Fin N, b.repr (L (b input)) out * b.repr w input := by
  have h := congrArg (fun u => b.repr (L u) out) (b.sum_repr w)
  simpa only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm] using h.symm

/-- Linearity in an individual covariant slot expands the actual
Levi-Civita vector, with no change to the other slots. -/
theorem multilinear_update_sum_smul (T : NativeOrdered d r V)
    (v : Fin r → NativeE d) (slot : Fin r)
    (c : Fin d → ℝ) (e : Fin d → NativeE d) :
    T (Function.update v slot (∑ j, c j • e j)) =
      ∑ j, c j • T (Function.update v slot (e j)) := by
  change (T.toMultilinearMap.toLinearMap v slot) (∑ j, c j • e j) = _
  simp only [map_sum, map_smul]
  rfl

/-- Evaluation of a smooth tensor family and coefficient extraction commute
with its actual Frechet derivative. -/
theorem coefficient_fderiv [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin N) ℝ V) (f : NativeE d → NativeOrdered d r V)
    (x : NativeE d) (hf : DifferentiableAt ℝ f x)
    (v : Fin r → NativeE d) (out : Fin N) (u : NativeE d) :
    fderiv ℝ (fun y => b.repr (f y v) out) x u =
      b.repr ((fderiv ℝ f x u) v) out := by
  let ev := (b.coord out).toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => NativeE d) V v)
  have h : HasFDerivAt (fun y => b.repr (f y v) out)
      (ev.comp (fderiv ℝ f x)) x :=
    ev.hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun D => D u) h.fderiv

theorem tensor_apply_fderiv (f : NativeE d → NativeOrdered d r V)
    (x : NativeE d) (hf : DifferentiableAt ℝ f x)
    (v : Fin r → NativeE d) (u : NativeE d) :
    fderiv ℝ (fun y => f y v) x u = (fderiv ℝ f x u) v := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => NativeE d) V v
  have h : HasFDerivAt (fun y => f y v) (ev.comp (fderiv ℝ f x)) x :=
    ev.hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun D => D u) h.fderiv

theorem frame_update (e : Fin d → NativeE d) (index : Fin r → Fin d)
    (slot : Fin r) (j : Fin d) :
    (fun k => e (Function.update index slot j k)) =
      Function.update (fun k => e (index k)) slot (e j) := by
  funext k
  by_cases hk : k = slot
  · subst k
    simp
  · simp [hk]

#print axioms basis_linearMap_apply
#print axioms multilinear_update_sum_smul
#print axioms coefficient_fderiv
#print axioms tensor_apply_fderiv
#print axioms frame_update
end KnotHolonomy.P036JetCoordinateAlgebra
