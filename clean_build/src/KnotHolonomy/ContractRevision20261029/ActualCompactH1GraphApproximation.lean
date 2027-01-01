import KnotHolonomy.ContractRevision20261029.ActualRealH1SmoothApproximation

/-! Compact smooth graph approximation with one fixed prescribed support.
Both the actual cutoff value and its full product-rule weak derivative
are limits. This supplies approximation, rather than assuming density. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCompactH1GraphApproximation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualRealH1SmoothApproximation

variable {n : ℕ}

theorem actualCompactMultiplier_L2_tendsto
    (a : ℕ → Model n → ℝ) (f c : Model n → ℝ)
    (ha : ∀ N, MemLp (a N) 2 volume) (hf : MemLp f 2 volume)
    (hc : Continuous c) (hcompact : HasCompactSupport c)
    (hconv : Tendsto (fun N => eLpNorm (a N-f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (fun z => c z*a N z-c z*f z) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuous hc
  have hlim : Tendsto (fun N => ENNReal.ofReal C*eLpNorm (a N-f) 2 volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro N
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hc.aestronglyMeasurable.mul (ha N).aestronglyMeasurable).sub
      (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable))
  exact Eventually.of_forall fun z => by
    change ‖c z*a N z-c z*f z‖ ≤ C*‖a N z-f z‖
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

theorem actualL2_add_tendsto
    (a b : ℕ → Model n → ℝ) (f g : Model n → ℝ)
    (ha : ∀ N, MemLp (a N) 2 volume) (hb : ∀ N, MemLp (b N) 2 volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hca : Tendsto (fun N => eLpNorm (a N-f) 2 volume) atTop (𝓝 0))
    (hcb : Tendsto (fun N => eLpNorm (b N-g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (fun z => a N z+b N z-(f z+g z)) 2 volume) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => eLpNorm (a N-f) 2 volume+eLpNorm (b N-g) 2 volume)
      atTop (𝓝 0) := by simpa only [add_zero] using hca.add hcb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro N
  change eLpNorm (fun z => a N z+b N z-(f z+g z)) 2 volume ≤
    eLpNorm (a N-f) 2 volume+eLpNorm (b N-g) 2 volume
  have he : (fun z => a N z+b N z-(f z+g z)) = (a N-f)+(b N-g) := by
    funext z
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  exact eLpNorm_add_le (by norm_num)

/-- Every fixed compact cutoff of the same global real H1 function is
an actual value-and-derivative L2 limit of smooth functions with that
same prescribed compact support. The full weak product rule is retained. -/
theorem actualRealH1_compact_graph_sequence
    (f : Model n → ℝ) (hf : MemLp f 2 volume)
    (hH1 : MemSobolev 1 2 (nativeRealL2Distribution f hf))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi) :
    ∃ (a : ℕ → Model n → ℝ) (g : Fin n → Model n → ℝ),
      (∀ N, ContDiff ℝ ∞ (a N)) ∧ (∀ N, tsupport (a N) ⊆ tsupport chi) ∧
      (∀ N, HasCompactSupport (a N)) ∧ (∀ N, MemLp (a N) 2 volume) ∧
      (∀ N i, MemLp (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume) ∧
      (∀ i, MemLp (g i) 2 volume) ∧ (∀ i, support (g i) ⊆ tsupport chi) ∧
      Tendsto (fun N => eLpNorm (a N-(fun z => chi z*f z)) 2 volume) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun N => eLpNorm
        ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-g i) 2 volume)
          atTop (𝓝 0)) ∧
      (∀ i (test : Model n → ℝ), ContDiff ℝ ∞ test →
        (∫ z, g i z*test z) =
          -(∫ z, (chi z*f z)*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
  obtain ⟨b,df,hb,hbL,hbD,hdf,hconv,hconvD,hweak⟩ := actualRealH1_smooth_graph_sequence f hf hH1
  let a : ℕ → Model n → ℝ := fun N z => chi z*b N z
  let Dchi : Fin n → Model n → ℝ := fun i z =>
    fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)
  let g : Fin n → Model n → ℝ := fun i z => chi z*df i z+Dchi i z*f z
  have hDc (i : Fin n) : Continuous (Dchi i) :=
    (hchi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDcc (i : Fin n) : HasCompactSupport (Dchi i) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Model n →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i)) rfl
  have hchiL : MemLp chi ⊤ volume := hchi.continuous.memLp_top_of_hasCompactSupport hc volume
  have hDcL (i : Fin n) : MemLp (Dchi i) ⊤ volume := (hDc i).memLp_top_of_hasCompactSupport (hDcc i) volume
  have ha (N : ℕ) : ContDiff ℝ ∞ (a N) := hchi.mul (hb N)
  have haS (N : ℕ) : tsupport (a N) ⊆ tsupport chi := tsupport_mul_subset_left
  have hac (N : ℕ) : HasCompactSupport (a N) := hc.mul_right
  have haL (N : ℕ) : MemLp (a N) 2 volume := hchiL.mul (hbL N)
  have hg (i : Fin n) : MemLp (g i) 2 volume := (hchiL.mul (hdf i)).add ((hDcL i).mul hf)
  have hderiv (N : ℕ) (i : Fin n) (z : Model n) :
      fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        chi z*fderiv ℝ (b N) z (EuclideanSpace.basisFun (Fin n) ℝ i)+Dchi i z*b N z := by
    change fderiv ℝ (chi*b N) z _ = _
    rw [fderiv_mul (hchi.differentiable (by simp) z) ((hb N).differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Dchi]
    ring
  have haD (N : ℕ) (i : Fin n) : MemLp
      (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume := by
    have he : (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =
        (chi*(fun z => fderiv ℝ (b N) z (EuclideanSpace.basisFun (Fin n) ℝ i))) + Dchi i*b N := by
      funext z
      exact hderiv N i z
    rw [he]
    exact (hchiL.mul (hbD N i)).add ((hDcL i).mul (hbL N))
  have hgs (i : Fin n) : support (g i) ⊆ tsupport chi := by
    intro z hz
    by_contra hnot
    have hz0 : g i z = 0 := by
      dsimp only [g,Dchi]
      rw [image_eq_zero_of_notMem_tsupport hnot,fderiv_of_notMem_tsupport ℝ hnot]
      simp
    exact hz hz0
  have hca : Tendsto (fun N => eLpNorm (a N-(fun z => chi z*f z)) 2 volume) atTop (𝓝 0) := by
    exact actualCompactMultiplier_L2_tendsto b f chi hbL hf hchi.continuous hc hconv
  have hcD (i : Fin n) : Tendsto (fun N => eLpNorm
      ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-g i) 2 volume)
        atTop (𝓝 0) := by
    have h1 := actualCompactMultiplier_L2_tendsto
      (fun N z => fderiv ℝ (b N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) (df i) chi
      (fun N => hbD N i) (hdf i) hchi.continuous hc (hconvD i)
    have h2 := actualCompactMultiplier_L2_tendsto b f (Dchi i) hbL hf (hDc i) (hDcc i) hconv
    have h3 := actualL2_add_tendsto
      (fun N z => chi z*fderiv ℝ (b N) z (EuclideanSpace.basisFun (Fin n) ℝ i))
      (fun N z => Dchi i z*b N z) (fun z => chi z*df i z) (fun z => Dchi i z*f z)
      (fun N => hchiL.mul (hbD N i)) (fun N => (hDcL i).mul (hbL N))
      (hchiL.mul (hdf i)) ((hDcL i).mul hf) h1 h2
    change Tendsto (fun N => eLpNorm
      (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)-
        (chi z*df i z+Dchi i z*f z)) 2 volume) atTop (𝓝 0)
    simpa only [hderiv] using h3
  refine ⟨a,g,ha,haS,hac,haL,haD,hg,hgs,hca,hcD,?_⟩
  intro i test htest
  exact nativeLocalWeakDirectional_cutoff_allSmooth_test_identity univ f (df i)
    (EuclideanSpace.basisFun (Fin n) ℝ i) (fun C _ _ => hf.restrict C) (fun C _ _ => (hdf i).restrict C)
    (fun test htest htc _ => hweak i test htest htc) chi hchi hc (subset_univ _) test htest

#print axioms actualCompactMultiplier_L2_tendsto
#print axioms actualRealH1_compact_graph_sequence
end KnotHolonomy.ContractRevision20261029.ActualCompactH1GraphApproximation
end
