import KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives
import KnotHolonomy.ContractRevision20261029.L2WeakPairingLimit
import KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit

/-! Actual real smooth graph approximation of the SAME Fourier-H1 value.
The sequence comes from the retained proved Schwartz density, and every
directional derivative converges to an actual real L2 weak derivative.
No density or regularity certificate is an additional hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff SchwartzMap LineDeriv BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualRealH1SmoothApproximation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit
open KnotHolonomy.Dots.Development.SingularAnalysis
open L2WeakPairingLimit

variable {n : ℕ}

theorem actualRealSchwartz_directional (s : 𝓢(Model n,ℂ)) (v z : Model n) :
    fderiv ℝ (fun x => (s x).re) z v = ((∂_{v} s) z).re := by
  have h := Complex.reCLM.hasFDerivAt.comp z (s.hasFDerivAt z)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun L : Model n →L[ℝ] ℝ => L v) h.fderiv

theorem actualComplexLp_real_sequence
    (a : ℕ → 𝓢(Model n,ℂ)) (g : Lp ℂ 2 (volume : Measure (Model n)))
    (h : Tendsto (fun N => (a N).toLp 2 volume) atTop (𝓝 g)) :
    Tendsto (fun N => eLpNorm (fun z => (a N z).re-(g z).re) 2 volume)
      atTop (𝓝 0) := by
  have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => (a N).toLp 2 volume) g).mp h
  have h1 : Tendsto (fun N => eLpNorm ((fun z => a N z)-(g : Model n → ℂ)) 2 volume)
      atTop (𝓝 0) := by
    apply h0.congr
    intro N
    exact eLpNorm_congr_ae (((a N).coeFn_toLp 2 volume).sub EventuallyEq.rfl)
  simpa only [Measure.restrict_univ] using nativeRealPart_restrict_L2_tendsto_zero
    (volume : Measure (Model n)) univ (fun N z => a N z) (g : Model n → ℂ)
    (fun N => (a N).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable g) h1

/-- A genuine real smooth sequence approximates the same value and all
coordinate weak partials in global L2. The actual weak equations of the
returned partials follow by passing the original smooth IBP to the limit. -/
theorem actualRealH1_smooth_graph_sequence
    (f : Model n → ℝ) (hf : MemLp f 2 volume)
    (hH1 : MemSobolev 1 2 (nativeRealL2Distribution f hf)) :
    ∃ (a : ℕ → Model n → ℝ) (g : Fin n → Model n → ℝ),
      (∀ N, ContDiff ℝ ∞ (a N)) ∧ (∀ N, MemLp (a N) 2 volume) ∧
      (∀ N i, MemLp (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume) ∧
      (∀ i, MemLp (g i) 2 volume) ∧
      Tendsto (fun N => eLpNorm (a N-f) 2 volume) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun N => eLpNorm
        ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-g i) 2 volume)
          atTop (𝓝 0)) ∧
      (∀ i (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, g i z*test z) =
          -(∫ z, f z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
  let u := hH1.toBesselPotentialSpace
  obtain ⟨b,hb,hconv⟩ := mem_closure_iff_seq_limit.mp
    (EuclideanSchwartzCore.lift_denseRange (E := Model n) (F := ℂ) u)
  choose s hs using hb
  have hseq : Tendsto (fun N => EuclideanSchwartzCore.lift (s N)) atTop (𝓝 u) := by
    simpa only [hs] using hconv
  let v := EuclideanDerivatives.value u
  have hv : v = hf.ofReal.toLp (fun z => (f z : ℂ)) := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure (Model n))) (p := 2))
    change (EuclideanDerivatives.value u : 𝓢'(Model n,ℂ)) = _
    rw [EuclideanDerivatives.value_toDistribution]
    rfl
  have hvalue : Tendsto (fun N => (s N).toLp 2 volume) atTop (𝓝 v) := by
    simpa only [Function.comp_def,v,EuclideanSchwartzCore.value_lift] using
      (EuclideanDerivatives.value.continuous.tendsto u).comp hseq
  let a : ℕ → Model n → ℝ := fun N z => (s N z).re
  let G := fun i : Fin n => EuclideanDerivatives.derivative
    (EuclideanSpace.basisFun (Fin n) ℝ i) u
  let g : Fin n → Model n → ℝ := fun i z => (G i z).re
  have ha (N : ℕ) : ContDiff ℝ ∞ (a N) :=
    Complex.reCLM.contDiff.comp ((s N).smooth ⊤)
  have haL (N : ℕ) : MemLp (a N) 2 volume :=
    Complex.reCLM.comp_memLp' ((s N).memLp 2 volume)
  have hDa (N : ℕ) (i : Fin n) :
      MemLp (fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume := by
    simpa only [a,actualRealSchwartz_directional,Function.comp_def,Complex.reCLM_apply] using
      Complex.reCLM.comp_memLp' ((∂_{EuclideanSpace.basisFun (Fin n) ℝ i} (s N)).memLp 2 volume)
  have hg (i : Fin n) : MemLp (g i) 2 volume := Complex.reCLM.comp_memLp' (Lp.memLp (G i))
  have hreal : (fun z => (v z).re) =ᵐ[volume] f := by
    rw [hv]
    have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
    filter_upwards [hfc.coeFn_toLp] with z hz
    simp only [hz,Complex.ofReal_re]
  have hca : Tendsto (fun N => eLpNorm (a N-f) 2 volume) atTop (𝓝 0) := by
    apply (actualComplexLp_real_sequence s v hvalue).congr
    intro N
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hreal)
  have hcD (i : Fin n) : Tendsto (fun N => eLpNorm
      ((fun z => fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i))-g i) 2 volume)
        atTop (𝓝 0) := by
    have hD : Tendsto (fun N => (∂_{EuclideanSpace.basisFun (Fin n) ℝ i} (s N)).toLp 2 volume)
        atTop (𝓝 (G i)) := by
      simpa only [Function.comp_def,G,EuclideanSchwartzCore.derivative_lift] using
        ((EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin n) ℝ i)).continuous.tendsto u).comp hseq
    change Tendsto (fun N => eLpNorm
      (fun z => fderiv ℝ (fun x => (s N x).re) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) - (G i z).re) 2 volume) atTop (𝓝 0)
    simpa only [actualRealSchwartz_directional] using
      actualComplexLp_real_sequence (fun N => ∂_{EuclideanSpace.basisFun (Fin n) ℝ i} (s N)) (G i) hD
  refine ⟨a,g,ha,haL,hDa,hg,hca,hcD,?_⟩
  intro i test htest htc
  have htL : MemLp test 2 volume := htest.continuous.memLp_of_hasCompactSupport htc
  have htD : MemLp (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) 2 volume := by
    apply ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    exact (htc.fderiv ℝ).comp_left (g := fun L : Model n →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin n) ℝ i)) rfl
  have hw := weak_pairing_eq_of_L2_limits (volume : Measure (Model n)) haL
    (fun N => hDa N i) hf (hg i) htL htD hca (hcD i)
  have hwi : ∀ N, (∫ z, inner ℝ
      (fderiv ℝ (a N) z (EuclideanSpace.basisFun (Fin n) ℝ i)) (test z)) =
      -(∫ z, inner ℝ (a N z) (fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
    intro N
    simpa only [Real.inner_apply] using
      nativeLocalSmooth_partial_test_identity univ isOpen_univ (a N) (ha N).contDiffOn
        (EuclideanSpace.basisFun (Fin n) ℝ i) test htest htc (subset_univ _)
  simpa only [Real.inner_apply] using hw hwi

#print axioms actualRealH1_smooth_graph_sequence
end KnotHolonomy.ContractRevision20261029.ActualRealH1SmoothApproximation
end
