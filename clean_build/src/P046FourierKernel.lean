import P046FourierDecay

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000

open MeasureTheory Set Filter FourierTransform
open scoped Topology InnerProductSpace

namespace P046.FourierKernel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The literal Fourier-x kernel; both frequencies remain independent. -/
def fourierKernel (a : E → E → F) (ξ η : E) : F :=
  𝓕 (fun x => a x η) (ξ-η)

/-- Joint continuity follows from a single compact spatial carrier.  The
dominating compact-neighborhood bound is derived from joint continuity. -/
theorem continuous_fourierKernel (a : E → E → F)
    (ha : Continuous (fun p : E × E => a p.1 p.2))
    (K : Set E) (hK : IsCompact K) (hsupp : ∀ η, tsupport (fun x => a x η) ⊆ K) :
    Continuous (fun p : E × E => fourierKernel a p.1 p.2) := by
  let integrand : (E × E) → E → F := fun p x =>
    Complex.exp ((↑(-2 * Real.pi * inner ℝ x (p.1-p.2)) : ℂ) * Complex.I) • a x p.2
  have hi : Continuous integrand.uncurry := by
    have ha' : Continuous (fun p : (E × E) × E => a p.2 p.1.2) :=
      ha.comp (continuous_snd.prodMk continuous_fst.snd)
    have hp : Continuous (fun p : (E × E) × E =>
        Complex.exp ((↑(-2 * Real.pi * inner ℝ p.2 (p.1.1-p.1.2)) : ℂ) * Complex.I)) := by
      fun_prop
    exact hp.smul ha'
  have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure E)) hi hK
  have heq (p : E × E) : (∫ x in K, integrand p x) = fourierKernel a p.1 p.2 := by
    rw [fourierKernel, Real.fourier_eq']
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero : a x p.2 = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun x => a x p.2)
      exact fun hmem => hx (hsupp p.2 hmem)
    simp only [integrand, hzero, smul_zero]
  exact hc.congr (fun p => heq p)

theorem spatial_integrable (a : E → E → F)
    (ha : Continuous (fun p : E × E => a p.1 p.2))
    (K : Set E) (hK : IsCompact K) (hsupp : ∀ η, tsupport (fun x => a x η) ⊆ K)
    (η : E) : Integrable (fun x => a x η) volume := by
  apply (ha.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
  exact hK.of_isClosed_subset (isClosed_tsupport _) (hsupp η)

/-- Literal real weights preserve joint kernel continuity. -/
theorem continuous_weighted_fourierKernel (a : E → E → F)
    (ha : Continuous (fun p : E × E => a p.1 p.2))
    (K : Set E) (hK : IsCompact K) (hsupp : ∀ η, tsupport (fun x => a x η) ⊆ K)
    (b c : E → ℝ) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun p : E × E => (b p.1 * c p.2) • fourierKernel a p.1 p.2) :=
  ((hb.comp continuous_fst).mul (hc.comp continuous_snd)).smul
    (continuous_fourierKernel a ha K hK hsupp)

end P046.FourierKernel
