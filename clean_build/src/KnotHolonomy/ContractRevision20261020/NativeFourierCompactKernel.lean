import KnotHolonomy.ContractRevision20261020.NativeCompactIntegralKernel
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! The kernel is the literal inverse Fourier character, optionally
multiplied by the same continuous frequency coefficient. Both compact
sets carry the actual measures induced from Euclidean volume. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ComplexInnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeRellich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeCompactSubsetVolume (K : Set V) : Measure K :=
  (volume : Measure V).comap ((↑) : K → V)

theorem nativeCompactSubsetVolume_finite (K : Set V) (hK : IsCompact K) :
    IsFiniteMeasure (nativeCompactSubsetVolume K) := by
  constructor
  rw [nativeCompactSubsetVolume,comap_subtype_coe_apply hK.measurableSet,
    Set.image_univ,Subtype.range_coe]
  exact hK.measure_lt_top

def nativeFourierWeightedCompactKernel (K Q : Set V) (g : V → ℂ) (hg : Continuous g) :
    C(K × Q,ℂ) where
  toFun z := (Real.fourierChar (inner ℝ z.2.val z.1.val) : ℂ) * g z.2.val
  continuous_toFun := by
    have hinner : Continuous (fun z : K × Q => inner ℝ z.2.val z.1.val) :=
      (continuous_subtype_val.comp continuous_snd).inner
        (continuous_subtype_val.comp continuous_fst)
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact ((hc.comp Real.continuous_fourierChar).comp hinner).mul
      (hg.comp (continuous_subtype_val.comp continuous_snd))

def nativeFourierCompactOperator (K Q : Set V) (hK : IsCompact K) (hQ : IsCompact Q)
    (g : V → ℂ) (hg : Continuous g) :
    Lp ℂ 2 (nativeCompactSubsetVolume Q) →L[ℂ]
      Lp ℂ 2 (nativeCompactSubsetVolume K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI := nativeCompactSubsetVolume_finite K hK
  letI := nativeCompactSubsetVolume_finite Q hQ
  exact nativeIntegralKernelLpOperator (nativeCompactSubsetVolume Q)
    (nativeCompactSubsetVolume K) (nativeFourierWeightedCompactKernel K Q g hg)

theorem nativeFourierCompactOperator_isCompact (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : Continuous g) :
    IsCompactOperator (nativeFourierCompactOperator K Q hK hQ g hg) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI := nativeCompactSubsetVolume_finite K hK
  letI := nativeCompactSubsetVolume_finite Q hQ
  exact nativeIntegralKernelLpOperator_isCompact (nativeCompactSubsetVolume Q)
    (nativeCompactSubsetVolume K) (nativeFourierWeightedCompactKernel K Q g hg)

theorem nativeFourierCompactOperator_ae (K Q : Set V)
    (hK : IsCompact K) (hQ : IsCompact Q) (g : V → ℂ) (hg : Continuous g)
    (u : Lp ℂ 2 (nativeCompactSubsetVolume Q)) :
    (nativeFourierCompactOperator K Q hK hQ g hg u : K → ℂ) =ᵐ[nativeCompactSubsetVolume K]
      (fun x => ∫ xi : Q,
        (Real.fourierChar (inner ℝ xi.val x.val) : ℂ) * g xi.val * u xi
          ∂nativeCompactSubsetVolume Q) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI := nativeCompactSubsetVolume_finite K hK
  letI := nativeCompactSubsetVolume_finite Q hQ
  exact nativeIntegralKernelLpOperator_ae (nativeCompactSubsetVolume Q)
    (nativeCompactSubsetVolume K) (nativeFourierWeightedCompactKernel K Q g hg) u

end KnotHolonomy.ContractRevision20261020.NativeRellich
