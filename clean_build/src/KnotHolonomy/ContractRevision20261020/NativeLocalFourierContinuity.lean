import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevContinuity
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs

/-! Above the actual dimension/2 threshold, localized native scalar
coefficients admit continuous representatives of the SAME distributions.
The arbitrary null-set values of the original Lp representative are never
asserted continuous. The compact and neighborhood conclusions keep the
original Euclidean measure and the same scalar function's a.e. class. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFourierRegularity

variable {n : ℕ}

/-- Every genuine cutoff admits a bounded continuous representative of
the SAME actual localized coefficient, above the sharp dimension threshold. -/
theorem nativeLocalFourierSobolev_cutoff_continuous_representative
    (U : Set (Model n)) (f : Model n → ℝ) (s : ℝ)
    (hs : (n : ℝ) < 2*s) (hf : nativeLocalFourierSobolev U f s)
    (psi : Model n → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcompact : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) :
    ∃ g : Model n → ℝ, Continuous g ∧ (fun z => psi z*f z) =ᵐ[volume] g ∧
      ∃ B : ℝ, ∀ z, |g z| ≤ B := by
  have hLp := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
  have hC : MemLp (fun z => ((psi z*f z : ℝ) : ℂ)) 2 volume := hLp.ofReal
  have hS := hf.2 psi hpsi hcompact hsub hLp
  change MemSobolev s 2 (hC.toLp (fun z => ((psi z*f z : ℝ) : ℂ)) : 𝓢'(Model n,ℂ)) at hS
  apply nativeRealSobolev_exists_continuous_bounded s
    (by simpa [Model] using hs) (fun z => psi z*f z) hC hS

/-- On each actual compact subset of the open domain, the original
coefficient agrees a.e. with one bounded continuous function. -/
theorem nativeLocalFourierSobolev_compact_continuous_representative
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ) (s : ℝ)
    (hs : (n : ℝ) < 2*s) (hf : nativeLocalFourierSobolev U f s)
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ g : Model n → ℝ, Continuous g ∧ f =ᵐ[volume.restrict C] g ∧
      ∃ B : ℝ, ∀ z, |g z| ≤ B := by
  obtain ⟨psi,hpsi,hcompact,hsub,hone,hrange⟩ := nativeCompactCutoff_exists C U hC hU hCU
  obtain ⟨g,hg,hae,hbound⟩ := nativeLocalFourierSobolev_cutoff_continuous_representative
    U f s hs hf psi hpsi hcompact hsub
  refine ⟨g,hg,?_,hbound⟩
  filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem hC.measurableSet] with z hz hzC
  simpa only [hone z hzC,one_mul] using hz

/-- Around every original point there is an actual open neighborhood on
which one bounded continuous function represents the SAME coefficient. -/
theorem nativeLocalFourierSobolev_neighborhood_continuous_representative
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ) (s : ℝ)
    (hs : (n : ℝ) < 2*s) (hf : nativeLocalFourierSobolev U f s)
    (x : Model n) (hx : x ∈ U) :
    ∃ V : Set (Model n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : Model n → ℝ, Continuous g ∧ f =ᵐ[volume.restrict V] g ∧
        ∃ B : ℝ, ∀ z, |g z| ≤ B := by
  obtain ⟨C,hC,hxC,hCU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  obtain ⟨g,hg,hae,hbound⟩ := nativeLocalFourierSobolev_compact_continuous_representative
    U hU f s hs hf C hC hCU
  refine ⟨interior C,isOpen_interior,hxC (by simp),interior_subset.trans hCU,
    g,hg,?_,hbound⟩
  exact ae_restrict_of_ae_restrict_of_subset interior_subset hae

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
