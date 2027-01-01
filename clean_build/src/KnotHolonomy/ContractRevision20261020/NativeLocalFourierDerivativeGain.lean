import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! Genuine local derivative gain from the SAME weak scalar partials.
Every cutoff derivative is kept inside the exact product formula. This
connects original compact weak tests to actual Fourier Sobolev membership,
rather than positing Fourier regularity as the native weak definition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFourierRegularity

variable {n : ℕ}

/-- Local H^s regularity of the same f and its actual weak coordinate
partials yields local H^(s+1) regularity of f itself. -/
theorem nativeLocalFourierSobolev_gain_of_weakPartials
    (U : Set (Model n)) (f : Model n → ℝ) (df : Fin n → Model n → ℝ) (s : ℝ)
    (hf : nativeLocalFourierSobolev U f s)
    (hdf : ∀ i, nativeLocalFourierSobolev U (df i) s)
    (hweak : ∀ (i : Fin n) (test : Model n → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, df i z*test z) =
        -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) :
    nativeLocalFourierSobolev U f (s+1) := by
  refine ⟨hf.1,?_⟩
  intro psi hpsi hcompact hsub hLp
  apply nativeSobolev_gain_one_of_partials (EuclideanSpace.basisFun (Fin n) ℝ) s
    (nativeRealL2Distribution (fun z => psi z*f z) hLp)
    (hf.2 psi hpsi hcompact hsub hLp)
  intro i
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  let dpsi : Model n → ℝ := fun z => fderiv ℝ psi z e
  have hdpsi : ContDiff ℝ ∞ dpsi :=
    (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
  have hdpsiCompact : HasCompactSupport dpsi :=
    hcompact.fderiv_apply (𝕜 := ℝ) e
  have hdpsiSub : tsupport dpsi ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ e).trans hsub
  have h1 := nativeLocalFourierSobolev_cutoff_memLp (hdf i) psi hpsi hcompact hsub
  have h2 := nativeLocalFourierSobolev_cutoff_memLp hf dpsi hdpsi hdpsiCompact hdpsiSub
  have hs1 := (hdf i).2 psi hpsi hcompact hsub h1
  have hs2 := hf.2 dpsi hdpsi hdpsiCompact hdpsiSub h2
  have hlocalized := nativeLocalWeakDirectional_cutoff_distribution
    U f (df i) e hf.1 (hdf i).1 (hweak i) psi hpsi hcompact hsub
  change ∂_{e} (nativeRealL2Distribution (fun z => psi z*f z) hLp) =
    nativeRealL2Distribution (fun z => psi z*df i z+dpsi z*f z) (h1.add h2) at hlocalized
  rw [hlocalized]
  have hsum : (fun z => psi z*df i z+dpsi z*f z) =
      (fun z => psi z*df i z)+(fun z => dpsi z*f z) := rfl
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => psi z*df i z+dpsi z*f z)
    ((fun z => psi z*df i z)+(fun z => dpsi z*f z))
    (h1.add h2) (h1.add h2) (Eventually.of_forall (fun z => congrFun hsum z))
  rw [hd,nativeRealL2Distribution_add (fun z => psi z*df i z) (fun z => dpsi z*f z) h1 h2]
  exact hs1.add hs2

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
