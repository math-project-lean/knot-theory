import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarODE
noncomputable section
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport

/-- Forward ODE uniqueness: multiply by the explicit inverse phase and use
FTC for the resulting zero derivative. No logarithm of a character is chosen. -/
theorem rootScalarTransport_unique (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (c0 : ℂ) (f : ℝ→ℂ)
    (hf : ∀ t, HasDerivAt f ((2*Complex.I)*(α t : ℂ)*(f t)) t)
    (hinit : f t0=c0) : f=rootScalarTransport α t0 c0 := by
  let g : ℝ→ℂ := fun t=>Complex.exp (-rootPhase α t0 t)*f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h := ((rootPhase_hasDerivAt α hα t0 t).neg.cexp).mul (hf t)
    change HasDerivAt (fun s=>Complex.exp (-rootPhase α t0 s)*f s) 0 t
    convert h using 1 <;> ring
  have hconst (t : ℝ) : g t=g t0 := by
    have hi : (∫ s in t0..t, (0:ℂ))=g t-g t0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hg s)
        ((continuous_const : Continuous (fun _ : ℝ=>(0:ℂ))).intervalIntegrable t0 t)
    exact sub_eq_zero.mp (by simpa using hi.symm)
  have h0 : g t0=c0 := by simp [g,rootPhase,rootPrimitive,hinit]
  funext t
  have hv := (hconst t).trans h0
  change Complex.exp (-rootPhase α t0 t)*f t=c0 at hv
  change f t=Complex.exp (rootPhase α t0 t)*c0
  calc
    f t=Complex.exp (rootPhase α t0 t)*(Complex.exp (-rootPhase α t0 t)*f t) := by
      rw [←mul_assoc,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
    _ = Complex.exp (rootPhase α t0 t)*c0 :=
      congrArg (fun w : ℂ=>Complex.exp (rootPhase α t0 t)*w) hv

theorem rootScalarODE_unique (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (f g : ℝ→ℂ)
    (hf : ∀ t, HasDerivAt f ((2*Complex.I)*(α t : ℂ)*(f t)) t)
    (hg : ∀ t, HasDerivAt g ((2*Complex.I)*(α t : ℂ)*(g t)) t)
    (hinit : f t0=g t0) : f=g :=
  (rootScalarTransport_unique α hα t0 (f t0) f hf rfl).trans
    (rootScalarTransport_unique α hα t0 (f t0) g hg hinit.symm).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport.rootScalarTransport_unique
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarTransport.rootScalarODE_unique
