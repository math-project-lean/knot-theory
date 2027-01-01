import FluxStep036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix BigOperators
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

private theorem shifted_local_sobolev {U : Set Plane} (hu : IsOpen U) {a : Block}
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U) (f : ScalarRows)
    (df : Fin 4 → ScalarRows) (s : ℝ) (hf : ∀ j, nativeLocalFourierSobolev U (f j) s)
    (hd : ∀ j d, nativeLocalFourierSobolev U (df j d) s) (i r : Fin 4) :
    nativeLocalFourierSobolev U (shifted a f df i r) s := by
  have hPartial (b : Plane → ℝ) (hb : ContDiffOn ℝ ∞ b U) (j : Fin 4) :
      ContDiffOn ℝ ∞ (ordinaryCoordinatePartial j b) U := by
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ b) U := hb.fderiv_of_isOpen hu (by simp)
    exact hD.clm_apply contDiffOn_const
  unfold shifted
  refine nativeLocalFourierSobolev_finsetSum (Finset.univ : Finset (Fin 4 × Fin 4)) U s
    (fun p z => ordinaryCoordinatePartial i (a r p.1 p.2) z * df p.1 p.2 z +
      ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (a r p.1 p.2)) z * f p.1 z) ?_
  intro p
  have h1 := hPartial (a r p.1 p.2) (ha r p.1 p.2) i
  have h2 := hPartial (ordinaryCoordinatePartial i (a r p.1 p.2)) h1 p.2
  exact nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_mul_contDiffOn hu (hd p.1 p.2) h1)
    (nativeLocalFourierSobolev_mul_contDiffOn hu (hf p.1) h2)

theorem flux_gain {U : Set Plane} (hu : IsOpen U) {a : Block}
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U) (y : Plane) (hy : y ∈ U)
    (h0 : ellipticAt a y) (k : ℕ) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∀ f g : ScalarRows, (∀ j, nativeLocalFourierSobolev U (f j) (k : ℝ)) →
        (∀ r, nativeLocalFourierSobolev U (g r) (k : ℝ)) →
        divergence U a f g → ∀ j, nativeLocalFourierSobolev V (f j) ((k : ℝ) + 1) := by
  induction k generalizing U with
  | zero =>
      obtain ⟨L, σ, hσ, hA⟩ := h0
      obtain ⟨V, hV, hyV, hVU, hBase⟩ :=
        actualOffAxisCoulomb_local_gain_one L σ hσ U hu a ha y hy hA
      refine ⟨V, hV, hyV, hVU, ?_⟩
      intro f g hf hg h j
      simpa only [Nat.cast_zero, zero_add] using
        hBase f g (fun j => (hf j).1) (fun r => (hg r).1)
          (fun r test ht hc hs => h r test ht hc (hs.trans inter_subset_left)) j
  | succ k ih =>
      obtain ⟨W, hW, hyW, hWU, hPartial⟩ :=
        actualLocalSobolev_exists_higher_weak_partial_patch U hu y hy
      have haW (r j d : Fin 4) : ContDiffOn ℝ ∞ (a r j d) W :=
        (ha r j d).mono hWU
      obtain ⟨V, hV, hyV, hVW, hGain⟩ := @ih W hW haW hyW
      have hVU : V ⊆ U := hVW.trans hWU
      refine ⟨V, hV, hyV, hVU, ?_⟩
      intro f g hf hg h j
      have hfNext (j : Fin 4) : nativeLocalFourierSobolev U (f j) ((k : ℝ) + 1) := by
        simpa only [Nat.cast_succ] using hf j
      have hgNext (r : Fin 4) : nativeLocalFourierSobolev U (g r) ((k : ℝ) + 1) := by
        simpa only [Nat.cast_succ] using hg r
      have hPartialF (j : Fin 4) := hPartial k (f j) (hfNext j)
      have hPartialG (r : Fin 4) := hPartial k (g r) (hgNext r)
      choose df hdfLp hdf hdfWeak using hPartialF
      choose dg hdgLp hdg hdgWeak using hPartialG
      have hF (j : Fin 4) : nativeLocalFourierSobolev W (f j) (k : ℝ) :=
        actualLocalSobolev_order_mono (le_add_of_nonneg_right zero_le_one)
          (nativeLocalFourierSobolev_mono_domain (hfNext j) hWU)
      have hDiv : divergence W a f g :=
        fun r test ht hc hs => h r test ht hc (hs.trans hWU)
      have hdF (j d : Fin 4) : partialOf W d (f j) (df j d) :=
        hdfWeak j d
      have hdG (r i : Fin 4) : partialOf W i (g r) (dg r i) :=
        hdgWeak r i
      have hStep (i : Fin 4) :
          divergence W a (fun j => df j i) (fun r z => dg r i z - shifted a f df i r z) :=
        flux_step hW haW f g df (fun r => dg r i) i
          (fun j => (hF j).1) (fun j d => (hdf j d).1) (fun r => (hdg r i).1)
          hdF (fun r => hdG r i) hDiv
      have hSource (i r : Fin 4) :
          nativeLocalFourierSobolev W (fun z => dg r i z - shifted a f df i r z) (k : ℝ) :=
        nativeLocalFourierSobolev_sub (hdg r i)
          (shifted_local_sobolev hW haW f df (k : ℝ) hF hdf i r)
      have hDeriv (i : Fin 4) : nativeLocalFourierSobolev V (df j i) ((k : ℝ) + 1) :=
        hGain (fun j => df j i) (fun r z => dg r i z - shifted a f df i r z)
          (fun j => hdf j i) (hSource i) (hStep i) j
      simpa only [Nat.cast_succ] using
        (nativeLocalFourierSobolev_gain_of_weakPartials V (f j) (df j) ((k : ℝ) + 1)
          (nativeLocalFourierSobolev_mono_domain (hfNext j) hVU) hDeriv
          (fun i test ht hc hs => hdfWeak j i test ht hc (hs.trans hVW)))

#print axioms flux_gain

end Knot036.Harmonic
end
