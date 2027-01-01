import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06LogGradient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06MetricSchwarz
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
theorem sqrt_energy_integral (E h k : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (ce : ContinuousOn E (Icc a b)) (ch : ContinuousOn h (Icc a b)) (ck : ContinuousOn k (Icc a b))
    (en : ∀ t ∈ Icc a b, 0 ≤ E t) (hn : ∀ t ∈ Icc a b, 0 ≤ h t)
    (de : ∀ t ∈ Icc a b, HasDerivAt E (2*k t) t)
    (bd : ∀ t ∈ Icc a b, |k t| ≤ Real.sqrt (E t)*h t) :
    Real.sqrt (E b)-Real.sqrt (E a) ≤ ∫ t in a..b, h t := by
  have eps (d : ℝ) (hd : 0 < d) : Real.sqrt (E b+d)-Real.sqrt (E a+d) ≤ ∫ t in a..b, h t := by
    let Kt := fun x => k x / Real.sqrt (E x + d)
    have pos (x) (hx : x ∈ Icc a b) : 0 < E x + d := add_pos_of_nonneg_of_pos (en x hx) hd
    have der (x) (hx : x ∈ Icc a b) : HasDerivAt (fun t => Real.sqrt (E t+d)) (Kt x) x := by
      have H := ((de x hx).add_const d).sqrt (ne_of_gt (pos x hx))
      convert H using 1
      dsimp [Kt]; field_simp
    have ck' : ContinuousOn Kt (Icc a b) :=
      ck.div ((ce.add continuousOn_const).sqrt) fun x hx => (Real.sqrt_pos.mpr (pos x hx)).ne'
    have bound (x) (hx : x ∈ Icc a b) : Kt x ≤ h x := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (pos x hx))).mpr
      calc
        k x ≤ |k x| := le_abs_self _
        _ ≤ _ := bd x hx
        _ ≤ _ := by rw [mul_comm (h x)]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (hn x hx)
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => der x (by simpa [uIcc_of_le hab] using hx)) (ck'.intervalIntegrable_of_Icc hab)
    rw [←ft]
    exact intervalIntegral.integral_mono_on hab (ck'.intervalIntegrable_of_Icc hab) (ch.intervalIntegrable_of_Icc hab) bound
  have c : Continuous (fun d => Real.sqrt (E b+d)-Real.sqrt (E a+d)) := by fun_prop
  have H := (c.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have L := le_of_tendsto H (show ∀ᶠ d : ℝ in 𝓝[>] 0, Real.sqrt (E b+d)-Real.sqrt (E a+d) ≤ ∫ t in a..b, h t by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with d hd; exact eps d hd)
  simpa using L
#print axioms sqrt_energy_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
