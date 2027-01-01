import KnotHolonomy.ContractRevision20261030.ActualLocalWeakPartialRegularity
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombWeakJetStep

/-!
SOURCE_ONLY until matching complete kernel-on receipts exist.

Only finite-order local membership for the same actual ordinary four-row
system. The induction reuses the original one-order gain and the exact
first commutator. The neighborhood is chosen before the fields. All compact flux tests and weak partials use the same ordinary chart.

This does not supply physical high-RHS regularity, translated global jet
bounds or original high-core admission. Those remain actual obligations,
not new inputs to the final comparison contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombFiniteOrderGain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombWeakJetStep ActualOrdinaryCoulombJetCommutation
open ActualLocalWeakPartialRegularity

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

theorem actualOrdinaryWeakFirstCommutator_localSobolev
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (f : Fin 4 → Model 4 → ℝ) (df : Fin 4 → Fin 4 → Model 4 → ℝ) (k : ℝ)
    (hf : ∀ j, nativeLocalFourierSobolev U (f j) k)
    (hdf : ∀ j d, nativeLocalFourierSobolev U (df j d) k) (i r : Fin 4) :
    nativeLocalFourierSobolev U (actualOrdinaryWeakFirstCommutator G g q z0 f df i r) k := by
  have hai (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞
      (ordinaryCoordinatePartial i (actualOrdinaryCoulombCoefficient G g q z0 r p.1 p.2)) U :=
    ordinaryCoordinatePartial_contDiffOn U hU _
      ((actualOrdinaryCoulombCoefficient_contDiffOn G g q z0 r p.1 p.2).mono hUc) i
  unfold actualOrdinaryWeakFirstCommutator
  apply nativeLocalFourierSobolev_finsetSum
  intro p
  exact nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_mul_contDiffOn hU (hdf p.1 p.2) (hai p))
    (nativeLocalFourierSobolev_mul_contDiffOn hU (hf p.1)
      (ordinaryCoordinatePartial_contDiffOn U hU _ (hai p) p.2))

/-- One additional order at any fixed finite k, for the same physical
principal coefficients. No all-orders or smooth-field input is assumed. -/
theorem actualOrdinaryCoulomb_local_finite_order_gain
    (q : ASDGeometry.Complement G) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (f source : Fin 4 → Model 4 → ℝ),
        (∀ j, nativeLocalFourierSobolev U (f j) (k : ℝ)) →
        (∀ r, nativeLocalFourierSobolev U (source r) (k : ℝ)) →
        (∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U →
            (∫ z, source r z*test z) =
              -(∑ p : Fin 4 × Fin 4, ∫ z,
                actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0) f r p z*
                  fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) ((k : ℝ)+1) := by
  induction k generalizing U with
  | zero =>
      obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
        actualOrdinaryCoulomb_local_gain_one G g q z0 U hU hUc hz0
      refine ⟨Q,hQ,hzQ,hQU,?_⟩
      intro f source hf hs hflux j
      simpa only [Nat.cast_zero,zero_add] using
        hgain f source (fun j => (hf j).1) (fun r => (hs r).1) hflux j
  | succ k ih =>
      obtain ⟨V,hV,hzV,hVU,hparts⟩ :=
        actualLocalSobolev_exists_higher_weak_partial_patch U hU z0 hz0
      have hVc : V ⊆ (extChartAt (𝓡 4) q).target :=
        hVU.trans hUc
      obtain ⟨Q,hQ,hzQ,hQV,hgain⟩ := ih V hV hVc hzV
      refine ⟨Q,hQ,hzQ,hQV.trans hVU,?_⟩
      intro f source hf hs hflux
      have hfNext (j : Fin 4) : nativeLocalFourierSobolev U (f j) ((k : ℝ)+1) := by
        simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using hf j
      have hsNext (r : Fin 4) : nativeLocalFourierSobolev U (source r) ((k : ℝ)+1) := by
        simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using hs r
      choose df hdf hdfSob hwf using fun j => hparts k (f j) (hfNext j)
      choose ds hds hdsSob hws using fun r => hparts k (source r) (hsNext r)
      have hfV (j : Fin 4) : nativeLocalFourierSobolev V (f j) (k : ℝ) :=
        actualLocalSobolev_order_mono (by linarith)
          (actualLocalSobolev_restrict hVU (hfNext j))
      have hfluxV : ∀ r (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ V →
            (∫ z, source r z*test z) =
              -(∑ p : Fin 4 × Fin 4, ∫ z,
                actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0) f r p z*
                  fderiv ℝ test z (actualCoulombFluxDirections p)) :=
        fun r test ht hc hsub => hflux r test ht hc
          (hsub.trans hVU)
      have hpartial (i j : Fin 4) :
          nativeLocalFourierSobolev Q (df j i) ((k : ℝ)+1) := by
        let sourceI := fun r z => ds r i z-actualOrdinaryWeakFirstCommutator G g q z0 f df i r z
        have hsourceI (r : Fin 4) : nativeLocalFourierSobolev V (sourceI r) (k : ℝ) :=
          nativeLocalFourierSobolev_sub (hdsSob r i)
            (actualOrdinaryWeakFirstCommutator_localSobolev G g q z0 V hV hVc
              f df k hfV hdfSob i r)
        apply hgain (fun j => df j i) sourceI (fun j => hdfSob j i) hsourceI ?_ j
        intro r test ht hc hsub
        exact actualOrdinaryCoulomb_weak_one_step G g q z0 V hV hVc f source df
          (fun r => ds r i) i (fun j => (hfV j).1) (fun j d => (hdfSob j d).1)
          (fun r => (hdsSob r i).1) hwf (fun r => hws r i) hfluxV r test ht hc hsub
      intro j
      have hwQ : ∀ i (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ Q →
            (∫ z, df j i z*test z) =
              -(∫ z, f j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
        fun i test ht hc hsub => hwf j i test ht hc (hsub.trans hQV)
      have hg := nativeLocalFourierSobolev_gain_of_weakPartials Q (f j) (df j) ((k : ℝ)+1)
        (actualLocalSobolev_restrict (hQV.trans hVU) (hfNext j))
        (fun i => hpartial i j) hwQ
      simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using hg

/-- Only the original local L2 value is assumed. Iterating the same
system derives all orders through the fixed source order. -/
theorem actualOrdinaryCoulomb_local_high_source_gain
    (q : ASDGeometry.Complement G) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (f source : Fin 4 → Model 4 → ℝ),
        (∀ j, LocallyL2 U (f j)) →
        (∀ r, nativeLocalFourierSobolev U (source r) (k : ℝ)) →
        (∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U →
            (∫ z, source r z*test z) =
              -(∑ p : Fin 4 × Fin 4, ∫ z,
                actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0) f r p z*
                  fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) ((k : ℝ)+1) := by
  induction k generalizing U with
  | zero =>
      obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
        actualOrdinaryCoulomb_local_gain_one G g q z0 U hU hUc hz0
      refine ⟨Q,hQ,hzQ,hQU,?_⟩
      intro f source hf hs hflux j
      simpa only [Nat.cast_zero,zero_add] using
        hgain f source hf (fun r => (hs r).1) hflux j
  | succ k ih =>
      obtain ⟨V,hV,hzV,hVU,hprevious⟩ := ih U hU hUc hz0
      have hVc : V ⊆ (extChartAt (𝓡 4) q).target :=
        hVU.trans hUc
      obtain ⟨Q,hQ,hzQ,hQV,hgain⟩ :=
        actualOrdinaryCoulomb_local_finite_order_gain G g q z0 (k+1) V hV hVc hzV
      refine ⟨Q,hQ,hzQ,hQV.trans hVU,?_⟩
      intro f source hf hs hflux
      have hsourceK (r : Fin 4) : nativeLocalFourierSobolev U (source r) (k : ℝ) :=
        actualLocalSobolev_order_mono (by exact_mod_cast Nat.le_succ k) (hs r)
      have hfV (j : Fin 4) : nativeLocalFourierSobolev V (f j) ((k+1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using hprevious f source hf hsourceK hflux j
      apply hgain f source hfV (fun r => actualLocalSobolev_restrict hVU (hs r))
      intro r test ht hc hsub
      exact hflux r test ht hc (hsub.trans hVU)

#print axioms actualOrdinaryWeakFirstCommutator_localSobolev
#print axioms actualOrdinaryCoulomb_local_finite_order_gain
#print axioms actualOrdinaryCoulomb_local_high_source_gain
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombFiniteOrderGain
end
