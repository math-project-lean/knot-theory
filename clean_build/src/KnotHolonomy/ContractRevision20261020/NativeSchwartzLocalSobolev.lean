import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSchwartzCore
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs
import KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit

/-! The retained genuine Schwartz graph core obeys a quantitative local
L4 inequality. Actual compact cutoffs supply the Sobolev step; no Schwartz
function is declared to have compact support. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators SchwartzMap LineDeriv
namespace KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeCovariantCalculus NativeLpVaryingBoundLimit

theorem nativeSchwartz_eLpNorm_two_eq_enorm (f : 𝓢(Model 4,ℂ)) :
    eLpNorm f 2 volume = ‖f.toLp 2 volume‖ₑ := by
  rw [Lp.enorm_def]
  exact (eLpNorm_congr_ae (f.coeFn_toLp 2 volume)).symm

theorem nativeSchwartz_re_directional (f : 𝓢(Model 4,ℂ)) (i : Fin 4) (z : Model 4) :
    fderiv ℝ (fun y => (f y).re) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      ((∂_{EuclideanWeakGraph.ambientDirections i} f) z).re := by
  have h : HasFDerivAt (fun y => (f y).re)
      (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (f.hasFDerivAt z)
  simpa only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,EuclideanWeakGraph.ambientDirections]
    using congrArg (fun L : Model 4 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) h.fderiv

theorem nativeSchwartz_real_compact_L4_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : 𝓢(Model 4,ℂ),
      eLpNorm (fun x => (f x).re) 4 (volume.restrict C) ≤
        L * ‖EuclideanWeakGraph.fromSchwartz EuclideanWeakGraph.ambientDirections f‖ₑ := by
  obtain ⟨D,hD,hDU,LS,hLS,hbound⟩ := nativeCompact_local_L4_bound
    C univ hC isOpen_univ (subset_univ C)
  refine ⟨LS*8,ENNReal.mul_ne_top hLS (by norm_num),?_⟩
  intro f
  let u := EuclideanWeakGraph.fromSchwartz EuclideanWeakGraph.ambientDirections f
  have hf : ContDiff ℝ ∞ (fun x => (f x).re) :=
    Complex.reCLM.contDiff.comp (f.smooth (⊤ : ℕ∞))
  have hzero : eLpNorm (fun x => (f x).re) 2 (volume.restrict D) ≤ ‖u‖ₑ := by
    calc
      _ ≤ eLpNorm f 2 (volume.restrict D) := nativeRealPart_eLpNorm_le _ 2 f
        f.continuous.aestronglyMeasurable.restrict
      _ ≤ eLpNorm f 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ‖f.toLp 2 volume‖ₑ := nativeSchwartz_eLpNorm_two_eq_enorm f
      _ ≤ ‖u‖ₑ := by
        simpa only [← ofReal_norm,EuclideanWeakGraph.value_fromSchwartz,u] using
          ENNReal.ofReal_le_ofReal (EuclideanWeakGraph.norm_value_apply_le
            EuclideanWeakGraph.ambientDirections u)
  have hfirst (i : Fin 4) :
      eLpNorm (fun x => fderiv ℝ (fun y => (f y).re) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (volume.restrict D) ≤ ‖u‖ₑ := by
    simp only [nativeSchwartz_re_directional]
    let df : 𝓢(Model 4,ℂ) := ∂_{EuclideanWeakGraph.ambientDirections i} f
    change eLpNorm (fun x => (df x).re) 2 (volume.restrict D) ≤ ‖u‖ₑ
    calc
      _ ≤ eLpNorm df 2 (volume.restrict D) :=
        nativeRealPart_eLpNorm_le _ 2 df df.continuous.aestronglyMeasurable.restrict
      _ ≤ eLpNorm df 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ‖df.toLp 2 volume‖ₑ := nativeSchwartz_eLpNorm_two_eq_enorm df
      _ ≤ ‖u‖ₑ := by
        simpa only [← ofReal_norm,EuclideanWeakGraph.derivative_fromSchwartz,u] using
          ENNReal.ofReal_le_ofReal (EuclideanWeakGraph.norm_derivative_apply_le
            EuclideanWeakGraph.ambientDirections i u)
  calc
    _ ≤ LS * ∑ i : Fin 4,
        (eLpNorm (fun x => fderiv ℝ (fun y => (f y).re) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (volume.restrict D) +
          eLpNorm (fun x => (f x).re) 2 (volume.restrict D)) :=
      hbound _ hf.contDiffOn
    _ ≤ LS * ∑ _i : Fin 4, (‖u‖ₑ+‖u‖ₑ) :=
      mul_le_mul_right (Finset.sum_le_sum (fun i _ => add_le_add (hfirst i) hzero)) LS
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

end KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
