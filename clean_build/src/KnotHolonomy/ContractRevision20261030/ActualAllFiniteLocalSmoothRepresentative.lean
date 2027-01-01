import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing
import KnotHolonomy.ContractRevision20261030.ActualFiniteFourierSmoothRepresentative

/-!
SOURCE_ONLY: no elaboration or kernel receipt has yet been produced.

The one scalar representative direction needed for smooth-forcing low
solutions and homogeneous low kernels. The neighborhood is allowed to
depend on the requested finite order. Existing continuous-representative
gluing fixes one SAME representative; finite Fourier regularity then
improves that representative locally. No common all-orders neighborhood,
global jet bound, physical smoothness assumption, or core admission is
inferred merely from the original H0 class.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentatives
open KnotHolonomy.ContractRevision20261030.ActualFiniteFourierSmoothRepresentative

/-- A fixed continuous representative gains order k from local Fourier
data at order 2*k+3. Each point may use its own actual smaller domain. -/
theorem actualLocalFourier_existing_continuous_finite
    (U : Set (Model 4)) (f R : Model 4 → ℝ)
    (hR : ContinuousOn R U) (hAE : f =ᵐ[volume.restrict U] R)
    (k : ℕ)
    (hlocal : ∀ x ∈ U, ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧ Q ⊆ U ∧
      nativeLocalFourierSobolev Q f (2*(k : ℝ)+3)) :
    ContDiffOn ℝ k R U := by
  intro x hx
  obtain ⟨Q,hQ,hxQ,hQU,hf⟩ := hlocal x hx
  obtain ⟨D,hD,hxD,hDQ⟩ := exists_compact_between isCompact_singleton hQ
    (singleton_subset_iff.mpr hxQ)
  have hxInt : x ∈ interior D := hxD (mem_singleton x)
  have hIntU : interior D ⊆ U := interior_subset.trans (hDQ.trans hQU)
  obtain ⟨chi,hchi,hcompact,hchiQ,hchiD,_⟩ :=
    nativeCompactCutoff_exists D Q hD hQ hDQ
  have hLp : MemLp (fun z => chi z*f z) 2 volume :=
    nativeLocalFourierSobolev_cutoff_memLp hf chi hchi hcompact hchiQ
  have hLpC : MemLp (fun z => ((chi z*f z : ℝ) : ℂ)) 2 volume := hLp.ofReal
  have hSob : MemSobolev (2*(k : ℝ)+3) 2
      (hLpC.toLp (fun z => ((chi z*f z : ℝ) : ℂ)) : 𝓢'(Model 4,ℂ)) := by
    simpa only [nativeRealL2Distribution] using hf.2 chi hchi hcompact hchiQ hLp
  have hlocalAE : (fun z => chi z*f z) =ᵐ[volume.restrict (interior D)] R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIntU hAE,
      ae_restrict_mem isOpen_interior.measurableSet] with z hz hzD
    rw [hchiD z (interior_subset hzD),one_mul]
    exact hz
  exact ((real_finiteSobolev_existing_continuous k (interior D) isOpen_interior
    (fun z => chi z*f z) R (hR.mono hIntU) hlocalAE hLpC hSob).contDiffAt
      (isOpen_interior.mem_nhds hxInt)).contDiffWithinAt

/-- All finite orders give one smooth representative of the same scalar
AE class. The order-dependent neighborhoods are deliberately retained
inside the quantifiers, as supplied by successive local gains. -/
theorem actualLocalFourier_allFinite_exists_smooth
    (U : Set (Model 4)) (f : Model 4 → ℝ)
    (hlocal : ∀ x ∈ U, ∀ k : ℕ,
      ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧ Q ⊆ U ∧
        nativeLocalFourierSobolev Q f (2*(k : ℝ)+3)) :
    ∃ R : Model 4 → ℝ, ContDiffOn ℝ ∞ R U ∧ f =ᵐ[volume.restrict U] R := by
  obtain ⟨R,hR,hAE⟩ : ∃ R : Model 4 → ℝ,
      ContinuousOn R U ∧ f =ᵐ[volume.restrict U] R := by
    apply nativeContinuousRepresentative_glue volume U f
    intro x
    obtain ⟨Q,hQ,hxQ,hQU,hf⟩ := hlocal x.val x.property 0
    have hf3 : nativeLocalFourierSobolev Q f 3 := by simpa using hf
    obtain ⟨V,hV,hxV,hVQ,g,hg,hae,_⟩ :=
      nativeLocalFourierSobolev_neighborhood_continuous_representative
        Q hQ f 3 (by norm_num) hf3 x.val hxQ
    exact ⟨V,hV,hxV,hVQ.trans hQU,g,hg,hae⟩
  refine ⟨R,contDiffOn_infty.mpr ?_,hAE⟩
  intro k
  exact actualLocalFourier_existing_continuous_finite U f R hR hAE k
    (fun x hx => hlocal x hx k)

/-- Uniqueness is asserted only for continuous representatives on the
actual open domain; arbitrary pointwise choices on an L2 null set are
never identified. -/
theorem actualLocalFourier_smooth_representative_unique
    (U : Set (Model 4)) (hU : IsOpen U) (f R T : Model 4 → ℝ)
    (hR : ContinuousOn R U) (hT : ContinuousOn T U)
    (hfR : f =ᵐ[volume.restrict U] R) (hfT : f =ᵐ[volume.restrict U] T) :
    EqOn R T U :=
  Measure.eqOn_open_of_ae_eq (hfR.symm.trans hfT) hU hR hT

#print axioms actualLocalFourier_existing_continuous_finite
#print axioms actualLocalFourier_allFinite_exists_smooth
#print axioms actualLocalFourier_smooth_representative_unique
end KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative
end
