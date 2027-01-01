import KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
import KnotHolonomy.ContractRevision20261029.ActualLocalizedCoefficientFlux
import KnotHolonomy.ContractRevision20261029.ActualCoulombCoefficientLocalization
import KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! The complete local analytic caller for the original four-row system.
Starting with locally L2 values and the full locally L2 source, only the
off-axis finite-flux weak equation is required. Axis removal, all cutoff
terms, coefficient freezing and the small compact defect are internal.
The neighborhood is selected before every unknown and source.

The physical caller must still derive this exact weak equation and the
displayed frozen coefficient identity from its actual normal geometry.
Neither obligation is added to the original physical contract. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter TemperedDistribution LineDeriv
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
open KnotHolonomy.ContractRevision20261029.ActualLocalizedCoefficientFlux
open KnotHolonomy.ContractRevision20261029.ActualCoulombCoefficientLocalization
open KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution
open KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution
open KnotHolonomy.Dots.Development.SingularAnalysis

def actualCoulombLocalFlux
    (a : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (f : Fin 4 → Model 4 → ℝ) (r : Fin 4) (p : Fin 4 × Fin 4) (z : Model 4) : ℝ :=
  a r p.1 p.2 z*f p.1 z

def actualCoulombFluxDirections (p : Fin 4 × Fin 4) : Model 4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ p.2

theorem actualCoulombLocalFlux_locallyL2
    (U : Set (Model 4)) (a : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (f : Fin 4 → Model 4 → ℝ) (hf : ∀ j, LocallyL2 U (f j))
    (r : Fin 4) (p : Fin 4 × Fin 4) :
    LocallyL2 U (actualCoulombLocalFlux a f r p) :=
  nativeLocallyL2_mul_continuousOn U (f p.1) (a r p.1 p.2) (hf p.1)
    (ha r p.1 p.2).continuousOn

theorem actualOffAxisCoulomb_cutoff_frozen_equation
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (a : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U) (x₀ : Model 4)
    (hmatch : ∀ r j d, a r j d x₀ = actualCoulombCoordinateCoefficient A sigma r j d)
    (f g : Fin 4 → Model 4 → ℝ)
    (hf : ∀ j, LocallyL2 U (f j)) (hg : ∀ r, LocallyL2 U (g r))
    (hweak : ∀ (r : Fin 4) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      (∫ z, g r z*test z) = -(∑ p : Fin 4 × Fin 4,
        ∫ z, actualCoulombLocalFlux a f r p z*fderiv ℝ test z (actualCoulombFluxDirections p)))
    (chi psi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hcc : HasCompactSupport chi) (hcU : tsupport chi ⊆ U)
    (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hpU : tsupport psi ⊆ U) (hpchi : ∀ z ∈ tsupport chi, psi z = 1) :
    let hu := fun j => actualLocalizedFlux_value_memLp U (f j) (hf j) chi hchi hcc hcU
    let hLp := fun r => actualLocalFlux_cutoff_memLp U (actualCoulombLocalFlux a f r)
      (g r) actualCoulombFluxDirections (actualCoulombLocalFlux_locallyL2 U a ha f hf r)
      (hg r) chi hchi hcc hcU
    let u := fun j => nativeRealL2Distribution (fun z => chi z*f j z) (hu j)
    let G := fun r => nativeRealL2Distribution
      (actualLocalizedFluxSource (actualCoulombLocalFlux a f r) (g r)
        actualCoulombFluxDirections chi) (hLp r).2
    actualFrozenCoulombRows (actualCoulombDirections A) (sigma : ℂ) u =
      G + actualCoulombDivergenceDefect (actualLocalizedCoulombEpsilon a x₀ psi) u := by
  dsimp only
  let hu := fun j => actualLocalizedFlux_value_memLp U (f j) (hf j) chi hchi hcc hcU
  let hLp := fun r => actualLocalFlux_cutoff_memLp U (actualCoulombLocalFlux a f r)
    (g r) actualCoulombFluxDirections (actualCoulombLocalFlux_locallyL2 U a ha f hf r)
    (hg r) chi hchi hcc hcU
  let u := fun j => nativeRealL2Distribution (fun z => chi z*f j z) (hu j)
  funext r
  have hsplit (j d : Fin 4) :
      (actualCoulombCoordinateCoefficient A sigma r j d : ℂ) • u j =
      nativeRealL2Distribution (fun z => chi z*actualCoulombLocalFlux a f r (j,d) z)
        ((hLp r).1 (j,d)) +
      smulLeftCLM ℂ (actualLocalizedCoulombEpsilon a x₀ psi r j d) (u j) := by
    have h := actualLocalizedCoefficient_distribution_split U hU (f j) (a r j d)
      (hf j) (ha r j d) x₀ chi psi hchi hcc hcU hpsi hpc hpU hpchi
    dsimp only at h
    rw [← hmatch r j d]
    exact h
  have hdiv := actualOffAxisFlux_cutoff_distribution U (actualCoulombLocalFlux a f r)
    (g r) actualCoulombFluxDirections (actualCoulombLocalFlux_locallyL2 U a ha f hf r)
    (hg r) (hweak r) chi hchi hcc hcU
  dsimp only at hdiv
  change actualFrozenCoulombRows (actualCoulombDirections A) (sigma : ℂ) u r = _
  rw [actualCoulombRows_coordinate_matrix]
  simp_rw [← lineDerivOp_smul,hsplit,lineDerivOp_add]
  simp only [Finset.sum_add_distrib]
  have hdiv' :
      (∑ j : Fin 4, ∑ d : Fin 4, ∂_{EuclideanSpace.basisFun (Fin 4) ℝ d}
        (nativeRealL2Distribution (fun z => chi z*actualCoulombLocalFlux a f r (j,d) z)
          ((hLp r).1 (j,d)))) =
      nativeRealL2Distribution
        (actualLocalizedFluxSource (actualCoulombLocalFlux a f r) (g r)
          actualCoulombFluxDirections chi) (hLp r).2 := by
    simpa only [Fintype.sum_prod_type,actualCoulombFluxDirections] using hdiv
  rw [hdiv']
  rfl

private theorem actualRealL2Distribution_order_zero
    (f : Model 4 → ℝ) (hf : MemLp f 2 volume) :
    MemSobolev 0 2 (nativeRealL2Distribution f hf) := by
  exact memSobolev_zero_iff.mpr ⟨hf.ofReal.toLp (fun z => (f z : ℂ)),rfl⟩

/-- A neighborhood fixed by the actual principal coefficients works for
every same-field locally L2 weak solution of the four coupled rows.
No first derivative or local H1 premise occurs in this statement. -/
theorem actualOffAxisCoulomb_local_gain_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (U : Set (Model 4)) (hU : IsOpen U)
    (a : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (x₀ : Model 4) (hx₀ : x₀ ∈ U)
    (hmatch : ∀ r j d, a r j d x₀ = actualCoulombCoordinateCoefficient A sigma r j d) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ x₀ ∈ Q ∧ Q ⊆ U ∧
      ∀ (f g : Fin 4 → Model 4 → ℝ),
        (∀ j, LocallyL2 U (f j)) → (∀ r, LocallyL2 U (g r)) →
        (∀ (r : Fin 4) (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
          (∫ z, g r z*test z) = -(∑ p : Fin 4 × Fin 4,
            ∫ z, actualCoulombLocalFlux a f r p z*fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) 1 := by
  have hsigmaC : (sigma : ℂ) = 1 ∨ (sigma : ℂ) = -1 := by
    rcases hsigma with rfl | rfl <;> simp
  obtain ⟨Q,psi,hQ,hxQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hgain⟩ :=
    actualCoulomb_localized_gain_exists (W := ℂ) A (sigma : ℂ) hsigmaC U hU a ha x₀ hx₀
  refine ⟨Q,hQ,hxQ,hQU,?_⟩
  intro f g hf hg hweak j
  refine ⟨(fun C hC hCQ => hf j C hC (hCQ.trans hQU)),?_⟩
  intro chi hchi hcc hcQ hcutLp
  have hcU := hcQ.trans hQU
  let hu := fun i => actualLocalizedFlux_value_memLp U (f i) (hf i) chi hchi hcc hcU
  let hLp := fun r => actualLocalFlux_cutoff_memLp U (actualCoulombLocalFlux a f r)
    (g r) actualCoulombFluxDirections (actualCoulombLocalFlux_locallyL2 U a ha f hf r)
    (hg r) chi hchi hcc hcU
  let u := fun i => nativeRealL2Distribution (fun z => chi z*f i z) (hu i)
  let G := fun r => nativeRealL2Distribution
    (actualLocalizedFluxSource (actualCoulombLocalFlux a f r) (g r)
      actualCoulombFluxDirections chi) (hLp r).2
  have hu0 (i : Fin 4) : MemSobolev 0 2 (u i) :=
    actualRealL2Distribution_order_zero _ (hu i)
  have hG0 (r : Fin 4) : MemSobolev 0 2 (G r) :=
    actualRealL2Distribution_order_zero _ (hLp r).2
  have hsystem : actualFrozenCoulombRows (actualCoulombDirections A) (sigma : ℂ) u =
      G + actualCoulombDivergenceDefect (actualLocalizedCoulombEpsilon a x₀ psi) u :=
    actualOffAxisCoulomb_cutoff_frozen_equation A sigma U hU a ha x₀ hmatch
      f g hf hg hweak chi psi hchi hcc hcU hpsi hpc hpU (fun z hz => hpQ z (hcQ hz))
  exact hgain u G hu0 hG0 hsystem j

#print axioms actualCoulombLocalFlux_locallyL2
#print axioms actualOffAxisCoulomb_cutoff_frozen_equation
#print axioms actualOffAxisCoulomb_local_gain_one
end KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain
end
