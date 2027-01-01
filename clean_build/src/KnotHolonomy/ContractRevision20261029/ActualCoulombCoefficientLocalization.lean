import KnotHolonomy.ContractRevision20261029.ActualVariableCoulombWeakGain
import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeCutoffs

/-! A single local coefficient cutoff, selected BEFORE the unknown and
forcing, supplies both Neumann smallness conditions for the same
Coulomb system. No amplitude hypothesis is added to the physical data. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory TemperedDistribution
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCoulombCoefficientLocalization
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.ContractRevision20261029.ActualVariableCoulombWeakGain
open KnotHolonomy.Dots.Development.SingularAnalysis

def actualLocalizedCoulombEpsilon
    (a : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℝ)
    (x₀ : CoulombASD.Base) (psi : CoulombASD.Base → ℝ)
    (r j d : Fin 4) (x : CoulombASD.Base) : ℂ :=
  ((psi x * (a r j d x₀-a r j d x) : ℝ) : ℂ)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Local smooth principal coefficients themselves supply the compact
small defect. The SAME cutoff and neighborhood work for every L2
unknown/source satisfying the exact localized distributional system.
The actual normal weak equation must still be derived by its caller. -/
theorem actualCoulomb_localized_gain_exists
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (U : Set CoulombASD.Base) (hU : IsOpen U)
    (a : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℝ)
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (x₀ : CoulombASD.Base) (hx₀ : x₀ ∈ U) :
    ∃ (Q : Set CoulombASD.Base) (psi : CoulombASD.Base → ℝ),
      IsOpen Q ∧ x₀ ∈ Q ∧ Q ⊆ U ∧
      ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧
      (∀ x ∈ Q, psi x = 1) ∧ (∀ x, psi x ∈ Icc 0 1) ∧
      (∀ (u g : Fin 4 → 𝓢'(CoulombASD.Base,W)),
        (∀ i, MemSobolev 0 2 (u i)) → (∀ i, MemSobolev 0 2 (g i)) →
        actualFrozenCoulombRows (actualCoulombDirections A) sigma u =
          g + actualCoulombDivergenceDefect (actualLocalizedCoulombEpsilon a x₀ psi) u →
        ∀ i, MemSobolev 1 2 (u i)) := by
  obtain ⟨eta,heta,hsmall₀,hsmall₁⟩ :=
    nativeFrozenMatrix_smallAmplitude_exists (ι := Fin 4)
      (κ := ActualCoulombDefectIndex) (δ := Fin 4)
      (actualCoulombKernelBound A) (actualCoulombKernelBound_nonneg A)
  let coeff : (Fin 4 × (Fin 4 × Fin 4)) → CoulombASD.Base → ℝ :=
    fun p x => -a p.1 p.2.1 p.2.2 x
  obtain ⟨Q,psi,hQ,hxQ,hQU,hpsi,hpc,hpU,hpQ,hpr,heps,hepsc,hepsb,hD⟩ :=
    nativeFrozenCoefficientCutoffs_exists U hU coeff (fun p => (ha p.1 p.2.1 p.2.2).neg)
      x₀ hx₀ eta heta
  refine ⟨Q,psi,hQ,hxQ,hQU,hpsi,hpc,hpU,hpQ,hpr,?_⟩
  intro u g hu hg hweak
  apply actualVariableCoulombWeakSystem_gain_one A sigma hsigma
    (actualLocalizedCoulombEpsilon a x₀ psi) ?_ ?_ eta heta.le ?_
      hsmall₀ hsmall₁ u g hu hg hweak
  · intro r j d
    have hreal : ContDiff ℝ ∞ (fun x : CoulombASD.Base => psi x*(a r j d x₀-a r j d x)) := by
      simpa only [coeff,neg_sub_neg] using heps (r,j,d)
    exact Complex.ofRealCLM.contDiff.comp hreal
  · intro r j d
    have hreal : HasCompactSupport (fun x : CoulombASD.Base => psi x*(a r j d x₀-a r j d x)) := by
      simpa only [coeff,neg_sub_neg] using hepsc (r,j,d)
    exact hreal.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  · intro r j d x
    simpa only [actualLocalizedCoulombEpsilon,Complex.norm_real,coeff,neg_sub_neg]
      using hepsb (r,j,d) x

#print axioms actualCoulomb_localized_gain_exists
end KnotHolonomy.ContractRevision20261029.ActualCoulombCoefficientLocalization
end
