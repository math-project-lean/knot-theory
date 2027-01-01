import KnotHolonomy.ContractRevision20261020.NativeLocalFourierContinuity
import KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentativeGluing

/-! One continuous scalar representative of the same local Fourier
Sobolev distribution on the entire original open chart domain. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeContinuousRepresentatives

variable {n : ℕ}

/-- Actual local Sobolev order above dimension/2 gives one continuous
representative on the full open domain, not separate unrelated witnesses
for its compact pieces. -/
theorem nativeLocalFourierSobolev_continuous_representative
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ) (s : ℝ)
    (hs : (n : ℝ) < 2*s) (hf : nativeLocalFourierSobolev U f s) :
    ∃ g : Model n → ℝ, ContinuousOn g U ∧ f =ᵐ[volume.restrict U] g := by
  apply nativeContinuousRepresentative_glue volume U f
  intro x
  obtain ⟨V,hV,hxV,hVU,g,hg,hae,hbound⟩ :=
    nativeLocalFourierSobolev_neighborhood_continuous_representative
      U hU f s hs hf x.val x.property
  exact ⟨V,hV,hxV,hVU,g,hg,hae⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
