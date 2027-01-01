import KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
The SAME finite weak flux system is local on an arbitrary open cover.
A finite smooth partition of each actual compact test support glues the
local equations. All source and flux pairings are proved integrable from
their original local L2 bounds. No individual component derivative, H1
regularity, elliptic conclusion or extra physical compatibility is assumed.

The final callers first glue original off-axis sheets and then use the
already proved codimension-two axis removal and full cutoff distribution
identity, with every original cutoff source term retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter Manifold TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualLocalFluxDistribution
open KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Finite smooth localization of a compact test proves locality of the
whole coupled divergence equation. Each local equation is only needed on
the intersection of its actual sheet with the original domain V. -/
theorem actualLocalFlux_weak_of_open_cover
    {κ : Type*} (V : Set (Model n)) (W : κ → Set (Model n))
    (hW : ∀ k, IsOpen (W k)) (hcover : V ⊆ ⋃ k, W k)
    (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, LocallyL2 V (flux i)) (hs : LocallyL2 V source)
    (hweak : ∀ k (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ V ∩ W k →
      (∫ z, source z * test z) = -(∑ i, ∫ z, flux i z * fderiv ℝ test z (v i)))
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hsub : tsupport test ⊆ V) :
    (∫ z, source z * test z) = -(∑ i, ∫ z, flux i z * fderiv ℝ test z (v i)) := by
  classical
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover W hW (hsub.trans hcover)
  have htc : tsupport test ⊆ ⋃ k : t, W k.val := by
    intro z hz
    obtain ⟨k, hk, hzW⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion_of_mem (⟨k, hk⟩ : t) hzW
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Model n) (isClosed_tsupport test) (fun k : t => W k.val)
      (fun k => hW k.val) htc
  let psi (k : t) : Model n → ℝ := fun z => rho k z * test z
  have hpsi (k : t) : ContDiff ℝ ∞ (psi k) :=
    (rho k).contMDiff.contDiff.mul htest
  have hpsic (k : t) : HasCompactSupport (psi k) := hc.mul_left
  have hpsiV (k : t) : tsupport (psi k) ⊆ V :=
    tsupport_mul_subset_right.trans hsub
  have hpsiW (k : t) : tsupport (psi k) ⊆ W k.val :=
    tsupport_mul_subset_left.trans (hrho k)
  have hsum : (fun z => ∑ k : t, psi k z) = test := by
    funext z
    by_cases hz : z ∈ tsupport test
    · change (∑ k : t, rho k z * test z) = test z
      rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, rho.sum_eq_one hz, one_mul]
    · simp [psi, image_eq_zero_of_notMem_tsupport hz]
  have hD (z w : Model n) :
      fderiv ℝ test z w = ∑ k : t, fderiv ℝ (psi k) z w := by
    have h := fderiv_fun_sum (u := Finset.univ)
      (fun k _ => ((hpsi k).differentiable (by simp)).differentiableAt (x := z))
    rw [hsum] at h
    simpa using congrArg (fun L => L w) h
  have hIsource (k : t) : Integrable (fun z => source z * psi k z) :=
    nativeLocalL2_testPairing_integrable V source hs (tsupport (psi k))
      (hpsic k) (hpsiV k) (psi k) (hpsi k).continuous.continuousOn
      (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hIflux (k : t) (i : ι) :
      Integrable (fun z => flux i z * fderiv ℝ (psi k) z (v i)) :=
    nativeLocalL2_testPairing_integrable V (flux i) (hf i) (tsupport (psi k))
      (hpsic k) (hpsiV k) (fun z => fderiv ℝ (psi k) z (v i))
      (((hpsi k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
  have hsource : (∫ z, source z * test z) = ∑ k : t, ∫ z, source z * psi k z := by
    have he : (fun z => source z * test z) = fun z => ∑ k : t, source z * psi k z := by
      funext z
      rw [← Finset.mul_sum, congrFun hsum z]
    rw [he, integral_finsetSum Finset.univ (fun k _ => hIsource k)]
  have hflux (i : ι) :
      (∫ z, flux i z * fderiv ℝ test z (v i)) =
        ∑ k : t, ∫ z, flux i z * fderiv ℝ (psi k) z (v i) := by
    have he : (fun z => flux i z * fderiv ℝ test z (v i)) =
        fun z => ∑ k : t, flux i z * fderiv ℝ (psi k) z (v i) := by
      funext z
      rw [hD z (v i), Finset.mul_sum]
    rw [he, integral_finsetSum Finset.univ (fun k _ => hIflux k i)]
  calc
    _ = ∑ k : t, ∫ z, source z * psi k z := hsource
    _ = ∑ k : t, -(∑ i, ∫ z, flux i z * fderiv ℝ (psi k) z (v i)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hweak k.val (psi k) (hpsi k) (hpsic k)
        (subset_inter (hpsiV k) (hpsiW k))
    _ = -(∑ i, ∑ k : t, ∫ z, flux i z * fderiv ℝ (psi k) z (v i)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
    _ = _ := by simp_rw [← hflux]

/-- A neighborhood may be chosen separately at each original point.
Only compactly supported tests are combined, so no global uniform sheet
size or additional flux regularity is needed. -/
theorem actualLocalFlux_weak_of_locally
    (V : Set (Model n)) (flux : ι → Model n → ℝ) (source : Model n → ℝ) (v : ι → Model n)
    (hf : ∀ i, LocallyL2 V (flux i)) (hs : LocallyL2 V source)
    (hlocal : ∀ z ∈ V, ∃ W : Set (Model n), IsOpen W ∧ z ∈ W ∧
      ∀ (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        tsupport test ⊆ V ∩ W →
        (∫ y, source y * test y) = -(∑ i, ∫ y, flux i y * fderiv ℝ test y (v i)))
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hsub : tsupport test ⊆ V) :
    (∫ z, source z * test z) = -(∑ i, ∫ z, flux i z * fderiv ℝ test z (v i)) := by
  classical
  choose W hW hcenter hweak using (fun z : V => hlocal z.val z.property)
  have hcover : V ⊆ ⋃ z : V, W z := by
    intro z hz
    exact mem_iUnion_of_mem (⟨z, hz⟩ : V) (hcenter ⟨z, hz⟩)
  exact actualLocalFlux_weak_of_open_cover V W hW hcover flux source v hf hs hweak
    test htest hc hsub

/-- Pointwise chosen original off-axis sheets supply the full weak
equation on U, including the original axis, by the already proved L2
axis-removal estimate. -/
theorem actualOffAxisLocalFlux_full_test
    (U : Set (Model 4)) (flux : ι → Model 4 → ℝ) (source : Model 4 → ℝ) (v : ι → Model 4)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hlocal : ∀ z ∈ U ∩ {z | ASDGeometry.normalProjection z ≠ 0},
      ∃ W : Set (Model 4), IsOpen W ∧ z ∈ W ∧
        ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ (U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) ∩ W →
          (∫ y, source y * test y) = -(∑ i, ∫ y, flux i y * fderiv ℝ test y (v i)))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∫ z, source z * test z) = -(∑ i, ∫ z, flux i z * fderiv ℝ test z (v i)) := by
  exact actualOffAxisFlux_full_test U flux source v hf hs
    (actualLocalFlux_weak_of_locally _ flux source v
      (fun i C hC hCU => hf i C hC (hCU.trans inter_subset_left))
      (fun C hC hCU => hs C hC (hCU.trans inter_subset_left)) hlocal)
    test htest hc hsub

/-- The actual local sheet equations yield exactly the global localized
distribution required by the finite-flux and Coulomb callers, with the
complete chi-source and every derivative-of-chi flux term. -/
theorem actualOffAxisLocalFlux_cutoff_distribution
    (U : Set (Model 4)) (flux : ι → Model 4 → ℝ) (source : Model 4 → ℝ) (v : ι → Model 4)
    (hf : ∀ i, LocallyL2 U (flux i)) (hs : LocallyL2 U source)
    (hlocal : ∀ z ∈ U ∩ {z | ASDGeometry.normalProjection z ≠ 0},
      ∃ W : Set (Model 4), IsOpen W ∧ z ∈ W ∧
        ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ (U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) ∩ W →
          (∫ y, source y * test y) = -(∑ i, ∫ y, flux i y * fderiv ℝ test y (v i)))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi) (hsub : tsupport chi ⊆ U) :
    let hLp := actualLocalFlux_cutoff_memLp U flux source v hf hs chi hchi hc hsub
    (∑ i, ∂_{v i} (nativeRealL2Distribution (fun z => chi z * flux i z) (hLp.1 i))) =
      nativeRealL2Distribution (actualLocalizedFluxSource flux source v chi) hLp.2 := by
  exact actualLocalFlux_cutoff_distribution U flux source v hf hs
    (actualOffAxisLocalFlux_full_test U flux source v hf hs hlocal) chi hchi hc hsub

#print axioms actualLocalFlux_weak_of_open_cover
#print axioms actualLocalFlux_weak_of_locally
#print axioms actualOffAxisLocalFlux_full_test
#print axioms actualOffAxisLocalFlux_cutoff_distribution
end KnotHolonomy.ContractRevision20261029.ActualLocalFluxLocality
end
