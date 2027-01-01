import KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

The one reverse local derivative direction needed for finite-order
iteration of the actual first-order system. An already supplied real
weak partial of the SAME function inherits one less Fourier order.
The exact cutoff derivative term is retained. No smooth representative,
global high-jet norm or original high-core admission is inferred here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualLocalWeakPartialRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives

variable {n : ℕ}

theorem actualLocalSobolev_restrict
    {U V : Set (Model n)} (hVU : V ⊆ U) {f : Model n → ℝ} {s : ℝ}
    (hf : nativeLocalFourierSobolev U f s) :
    nativeLocalFourierSobolev V f s := by
  refine ⟨fun P hP hPV => hf.1 P hP (hPV.trans hVU),?_⟩
  intro psi hp hc hs hLp
  exact hf.2 psi hp hc (hs.trans hVU) hLp

theorem actualLocalSobolev_order_mono
    {U : Set (Model n)} {f : Model n → ℝ} {s t : ℝ} (hts : t ≤ s)
    (hf : nativeLocalFourierSobolev U f s) :
    nativeLocalFourierSobolev U f t := by
  refine ⟨hf.1,?_⟩
  intro psi hp hc hs hLp
  exact (hf.2 psi hp hc hs hLp).mono hts

/-- A real weak directional derivative, already identified by the
original compact smooth test relation, has the expected local order. -/
theorem actualLocalSobolev_weak_directional_lower
    (U : Set (Model n)) (f df : Model n → ℝ) (s : ℝ) (v : Model n)
    (hf : nativeLocalFourierSobolev U f (s+1)) (hdf : LocallyL2 U df)
    (hw : ∀ test : Model n → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) =
        -(∫ z, f z*fderiv ℝ test z v)) :
    nativeLocalFourierSobolev U df s := by
  refine ⟨hdf,?_⟩
  intro psi hp hc hs hLp
  let dpsi : Model n → ℝ := fun z => fderiv ℝ psi z v
  have hdp : ContDiff ℝ ∞ dpsi :=
    (hp.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport dpsi := hc.fderiv_apply (𝕜 := ℝ) v
  have hds : tsupport dpsi ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hpf := nativeLocalFourierSobolev_cutoff_memLp hf psi hp hc hs
  have hdpf := nativeLocalFourierSobolev_cutoff_memLp hf dpsi hdp hdc hds
  have hD : MemSobolev s 2 (∂_{v}
      (nativeRealL2Distribution (fun z => psi z*f z) hpf)) := by
    simpa only [add_sub_cancel_right] using
      (hf.2 psi hp hc hs hpf).lineDerivOp (m := v)
  have hcut := nativeLocalWeakDirectional_cutoff_distribution
    U f df v hf.1 hdf hw psi hp hc hs
  change ∂_{v} (nativeRealL2Distribution (fun z => psi z*f z) hpf) =
    nativeRealL2Distribution
      ((fun z => psi z*df z)+(fun z => dpsi z*f z)) (hLp.add hdpf) at hcut
  rw [nativeRealL2Distribution_add _ _ hLp hdpf] at hcut
  have hC : MemSobolev s 2 (nativeRealL2Distribution (fun z => dpsi z*f z) hdpf) :=
    (hf.2 dpsi hdp hdc hds hdpf).mono (by linarith)
  rw [hcut] at hD
  have hsub := hD.sub hC
  simpa only [add_sub_cancel_right] using hsub

/-- The existing H1 construction supplies the real weak witnesses.
Their higher order follows from the same cutoff identity. The patch
is chosen before the function and before the finite order is used. -/
theorem actualLocalSobolev_exists_higher_weak_partial_patch
    (U : Set (Model n)) (hU : IsOpen U) (x : Model n) (hx : x ∈ U) :
    ∃ V : Set (Model n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ (k : ℕ) (f : Model n → ℝ),
        nativeLocalFourierSobolev U f ((k : ℝ)+1) →
        ∃ df : Fin n → Model n → ℝ,
          (∀ i, MemLp (df i) 2 volume) ∧
          (∀ i, nativeLocalFourierSobolev V (df i) (k : ℝ)) ∧
          ∀ (i : Fin n) (test : Model n → ℝ),
            ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, df i z*test z) =
                -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  obtain ⟨V,hV,hxV,hVU,hparts⟩ := actualLocalH1_exists_weak_partial_patch U hU x hx
  refine ⟨V,hV,hxV,hVU,?_⟩
  intro k f hf
  have hf1 : nativeLocalFourierSobolev U f 1 :=
    actualLocalSobolev_order_mono (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) hf
  obtain ⟨df,hdf,hw⟩ := hparts f hf1
  refine ⟨df,hdf,?_,hw⟩
  intro i
  exact actualLocalSobolev_weak_directional_lower V f (df i) k
    (EuclideanSpace.basisFun (Fin n) ℝ i) (actualLocalSobolev_restrict hVU hf)
    (fun P _ _ => (hdf i).mono_measure Measure.restrict_le_self) (hw i)

#print axioms actualLocalSobolev_restrict
#print axioms actualLocalSobolev_order_mono
#print axioms actualLocalSobolev_weak_directional_lower
#print axioms actualLocalSobolev_exists_higher_weak_partial_patch
end KnotHolonomy.ContractRevision20261030.ActualLocalWeakPartialRegularity
end
