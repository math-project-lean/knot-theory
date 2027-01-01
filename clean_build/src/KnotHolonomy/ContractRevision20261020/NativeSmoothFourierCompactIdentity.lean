import KnotHolonomy.ContractRevision20261020.NativeLpSubsetRestriction
import KnotHolonomy.ContractRevision20261020.NativeLpFourierSynthesis
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A compactly supported smooth frequency coefficient makes the actual
localized inverse Fourier synthesis compact. Equality with the compact
integral kernel is proved first on the actual dense Schwartz subspace,
then on the SAME complete L2 space by continuity. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory FourierTransform
open scoped Topology SchwartzMap ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem nativeLpSubsetRestriction_schwartz_ae (S : Set V) (hS : MeasurableSet S)
    (f : 𝓢(V,ℂ)) :
    (nativeLpSubsetRestriction S hS (f.toLp 2) : S → ℂ) =ᵐ[nativeCompactSubsetVolume S]
      (fun x => f x.val) := by
  have hr := nativeLpSubsetRestriction_ae S hS (f.toLp 2 (volume : Measure V))
  have hf : (fun x : S => (f.toLp 2 (volume : Measure V)) x.val)
      =ᵐ[nativeCompactSubsetVolume S] (fun x => f x.val) :=
    (ae_restrict_iff_subtype hS).mp (ae_restrict_of_ae (f.coeFn_toLp 2 volume))
  exact hr.trans hf

def nativeCompactFrequencySynthesis (K Q : Set V) (hK : IsCompact K) (hQ : IsCompact Q)
    (g : V → ℂ) (hg : Continuous g) :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume K) :=
  (nativeFourierCompactOperator K Q hK hQ g hg).restrictScalars ℝ ∘L
    nativeLpSubsetRestriction Q hQ.measurableSet

theorem nativeCompactFrequencySynthesis_isCompact (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : Continuous g) :
    IsCompactOperator (nativeCompactFrequencySynthesis K Q hK hQ g hg) :=
  (nativeFourierCompactOperator_isCompact K Q hK hQ g hg).comp_clm
    (nativeLpSubsetRestriction Q hQ.measurableSet)

theorem nativeFourierCompactKernel_schwartz_ae (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (hQsupport : Function.support g ⊆ Q) (f : 𝓢(V,ℂ)) :
    (nativeFourierCompactOperator K Q hK hQ g hg.1.continuous
      (nativeLpSubsetRestriction Q hQ.measurableSet (f.toLp 2 volume)) : K → ℂ)
      =ᵐ[nativeCompactSubsetVolume K]
        (fun x => (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g f)) x.val) := by
  have hk := nativeFourierCompactOperator_ae K Q hK hQ g hg.1.continuous
    (nativeLpSubsetRestriction Q hQ.measurableSet (f.toLp 2 volume))
  filter_upwards [hk] with x hx
  refine hx.trans ?_
  calc
    (∫ xi : Q, (Real.fourierChar (inner ℝ xi.val x.val) : ℂ) * g xi.val *
        nativeLpSubsetRestriction Q hQ.measurableSet (f.toLp 2 volume) xi
        ∂nativeCompactSubsetVolume Q) =
      ∫ xi : Q, (Real.fourierChar (inner ℝ xi.val x.val) : ℂ) * g xi.val * f xi.val
        ∂nativeCompactSubsetVolume Q := by
          apply integral_congr_ae
          filter_upwards [nativeLpSubsetRestriction_schwartz_ae Q hQ.measurableSet f]
            with xi hxi
          rw [hxi]
    _ = ∫ xi in Q, (Real.fourierChar (inner ℝ xi x.val) : ℂ) * g xi * f xi := by
      simpa only [nativeCompactSubsetVolume] using
        (integral_subtype_comap (μ := (volume : Measure V)) hQ.measurableSet
          (fun xi : V => (Real.fourierChar (inner ℝ xi x.val) : ℂ) * g xi * f xi))
    _ = ∫ xi, (Real.fourierChar (inner ℝ xi x.val) : ℂ) * g xi * f xi := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro xi hxi
      have hz : g xi = 0 := notMem_support.mp (fun hn => hxi (hQsupport hn))
      simp [hz]
    _ = (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g f)) x.val := by
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
      apply integral_congr_ae
      exact Eventually.of_forall (fun xi => by
        simp only [SchwartzMap.smulLeftCLM_apply_apply hg,Circle.smul_def,smul_eq_mul,mul_assoc])
  rfl

theorem nativeCompactFrequencySynthesis_schwartz (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (hQsupport : Function.support g ⊆ Q)
    (f : 𝓢(V,ℂ)) :
    nativeCompactFrequencySynthesis K Q hK hQ g hg.1.continuous (f.toLp 2 volume) =
      nativeLpSubsetRestriction K hK.measurableSet
        (nativeLpFourierSynthesis g hg C hbound (f.toLp 2 volume)) := by
  have hk := nativeFourierCompactKernel_schwartz_ae K Q hK hQ g hg hQsupport f
  have hr := nativeLpSubsetRestriction_schwartz_ae K hK.measurableSet
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g f))
  have heq : nativeFourierCompactOperator K Q hK hQ g hg.1.continuous
      (nativeLpSubsetRestriction Q hQ.measurableSet (f.toLp 2 volume)) =
      nativeLpSubsetRestriction K hK.measurableSet
        ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g f)).toLp 2 volume) :=
    Lp.ext (hk.trans hr.symm)
  exact heq.trans (congrArg (nativeLpSubsetRestriction K hK.measurableSet)
    (nativeLpFourierSynthesis_schwartz g hg C hbound f).symm)

theorem nativeCompactFrequencySynthesis_eq (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (hQsupport : Function.support g ⊆ Q) :
    nativeCompactFrequencySynthesis K Q hK hQ g hg.1.continuous =
      nativeLpSubsetRestriction K hK.measurableSet ∘L
        (nativeLpFourierSynthesis g hg C hbound).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro u
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM
    (E := V) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) u ?_ ?_
  · exact isClosed_eq
      (nativeCompactFrequencySynthesis K Q hK hQ g hg.1.continuous).continuous
      (nativeLpSubsetRestriction K hK.measurableSet ∘L
        (nativeLpFourierSynthesis g hg C hbound).restrictScalars ℝ).continuous
  · intro f
    exact nativeCompactFrequencySynthesis_schwartz K Q hK hQ g hg C hbound hQsupport f

theorem nativeLocalizedSmoothFourierSynthesis_isCompact (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : g.HasTemperateGrowth)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C) (hQsupport : Function.support g ⊆ Q) :
    IsCompactOperator (nativeLpSubsetRestriction K hK.measurableSet ∘L
      (nativeLpFourierSynthesis g hg C hbound).restrictScalars ℝ) := by
  rw [← nativeCompactFrequencySynthesis_eq K Q hK hQ g hg C hbound hQsupport]
  exact nativeCompactFrequencySynthesis_isCompact K Q hK hQ g hg.1.continuous

end KnotHolonomy.ContractRevision20261020.NativeRellich
