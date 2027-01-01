import Mathlib.Analysis.Distribution.Sobolev

/-! Admission to actual Fourier Sobolev spaces from actual distributional
derivatives. The Bessel potential identity is derived from the literal
Fourier symbol of the Laplacian. It supplies a full derivative of regularity
when the same distribution and every actual coordinate derivative have the
previous regularity. No derivative conclusion is made an input definition. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BigOperators LineDeriv Laplacian Real

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Literal Fourier multiplier addition, before any Sobolev conclusion. -/
theorem nativeFourierMultiplier_add {g h : V → ℂ}
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (f : 𝓢'(V,W)) :
    fourierMultiplierCLM W (g+h) f =
      fourierMultiplierCLM W g f + fourierMultiplierCLM W h f := by
  simp [fourierMultiplierCLM_apply, smulLeftCLM_add hg hh]

/-- The actual order-two Bessel potential, with the Fourier convention's
exact factor, equals the same distribution minus its actual Laplacian. -/
theorem nativeBesselPotential_two_eq (f : 𝓢'(V,W)) :
    besselPotential V W 2 f = f - ((2*π)^2)⁻¹ • Δ f := by
  have hsymbol :
      (fun x : V => (((1+‖x‖^2)^(2/2 : ℝ) : ℝ) : ℂ)) =
      ((fun _ : V => (1 : ℂ)) + fun x : V => ((‖x‖^2 : ℝ) : ℂ)) := by
    funext x
    simp
  have hsplit : besselPotential V W 2 f =
      f + fourierMultiplierCLM W (fun x : V => ((‖x‖^2 : ℝ) : ℂ)) f := by
    rw [besselPotential, hsymbol,
      nativeFourierMultiplier_add (by fun_prop) (by fun_prop)]
    simp
  rw [hsplit, laplacian_eq_fourierMultiplierCLM, smul_smul]
  have hfactor : ((2*π)^2)⁻¹ * (-(2*π)^2) = -(1 : ℝ) := by
    rw [mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))]
  rw [hfactor, neg_one_smul, sub_neg_eq_add]

/-- If the same distribution and its literal Laplacian are of order s,
the original distribution has order s+2. -/
theorem nativeSobolev_gain_two_of_laplacian
    (s : ℝ) (f : 𝓢'(V,W))
    (hf : MemSobolev s 2 f) (hLap : MemSobolev s 2 (Δ f)) :
    MemSobolev (s+2) 2 f := by
  have hscaled : MemSobolev s 2 (((2*π)^2)⁻¹ • Δ f) := by
    simpa only [Complex.coe_smul] using
      hLap.smul ((((2*π)^2)⁻¹ : ℝ) : ℂ)
  have hBP : MemSobolev s 2 (besselPotential V W 2 f) := by
    rw [nativeBesselPotential_two_eq]
    exact hf.sub hscaled
  have h := (memSobolev_besselPotential_iff (r := 2) (s := s)).mp hBP
  simpa only [add_comm 2 s] using h

/-- Finite sums preserve actual Fourier Sobolev membership. -/
theorem nativeSobolev_finsetSum {ι : Type*} (t : Finset ι)
    (s : ℝ) (f : ι → 𝓢'(V,W))
    (hf : ∀ i ∈ t, MemSobolev s 2 (f i)) :
    MemSobolev s 2 (∑ i ∈ t, f i) := by
  classical
  revert hf
  induction t using Finset.induction_on with
  | empty =>
      intro hf
      simpa using memSobolev_fun_zero V W s 2
  | @insert i t hi ih =>
      intro hf
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A genuine first-order admission criterion: the same f and all its
actual derivatives in one actual orthonormal basis belong to H^s, hence
that same f belongs to H^(s+1). -/
theorem nativeSobolev_gain_one_of_partials
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (s : ℝ) (f : 𝓢'(V,W))
    (hf : MemSobolev s 2 f)
    (hdf : ∀ i, MemSobolev s 2 (∂_{b i} f)) :
    MemSobolev (s+1) 2 f := by
  have hlow : MemSobolev (s-1) 2 f := hf.mono (by linarith)
  have hLap : MemSobolev (s-1) 2 (Δ f) := by
    rw [TemperedDistribution.laplacian_eq_sum b]
    exact nativeSobolev_finsetSum Finset.univ (s-1)
      (fun i => ∂_{b i} (∂_{b i} f)) (fun i _ => (hdf i).lineDerivOp)
  have h := nativeSobolev_gain_two_of_laplacian (s-1) f hlow hLap
  have hs : s-1+2 = s+1 := by ring
  rw [hs] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
