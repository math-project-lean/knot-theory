import KnotHolonomy.ContractRevision20261020.NativeWeakH1GraphSobolev
import KnotHolonomy.ContractRevision20261020.NativeWeakFourierDerivative

/-! Literal real weak derivatives are embedded in the retained actual
distributional graph. Its value is the same original real function a.e.,
and its norm is bounded by that function and its actual four partials. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators SchwartzMap LineDeriv
namespace KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeCovariantCalculus NativeLpVaryingBoundLimit

theorem nativeRealL2_complexification_enorm (f : Model 4 → ℝ)
    (hf : MemLp f 2 volume) :
    ‖hf.ofReal.toLp (fun z => (f z : ℂ))‖ₑ = eLpNorm f 2 volume := by
  rw [Lp.enorm_toLp]
  apply eLpNorm_congr_norm_ae hf.ofReal.aestronglyMeasurable hf.aestronglyMeasurable
  exact Eventually.of_forall (fun z => Complex.norm_real (f z))

def nativeScalarWeakGraphOfSmoothTests
    (f : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hweak : ∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      (∫ z, f z * fderiv ℝ test z (EuclideanWeakGraph.ambientDirections i)) =
        -(∫ z, g i z * test z)) : EuclideanWeakGraph.AmbientWeakH1 :=
  ⟨(hf.ofReal.toLp (fun z => (f z : ℂ)),
      fun i => (hg i).ofReal.toLp (fun z => (g i z : ℂ))), by
    apply (EuclideanWeakGraph.mem_weakGraph_iff EuclideanWeakGraph.ambientDirections _).mpr
    intro i
    change nativeRealL2Distribution (g i) (hg i) =
      ∂_{EuclideanWeakGraph.ambientDirections i} (nativeRealL2Distribution f hf)
    symm
    apply nativeRealL2Distribution_lineDeriv
    intro test htest
    linarith [hweak i test htest]⟩

theorem nativeScalarWeakGraphOfSmoothTests_enorm_le
    (f : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hweak : ∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      (∫ z, f z * fderiv ℝ test z (EuclideanWeakGraph.ambientDirections i)) =
        -(∫ z, g i z * test z)) :
    ‖nativeScalarWeakGraphOfSmoothTests f g hf hg hweak‖ₑ ≤
      eLpNorm f 2 volume + ∑ i, eLpNorm (g i) 2 volume := by
  let u := nativeScalarWeakGraphOfSmoothTests f g hf hg hweak
  let v := hf.ofReal.toLp (fun z => (f z : ℂ))
  let w := fun i => (hg i).ofReal.toLp (fun z => (g i z : ℂ))
  have hnorm : ‖u‖ ≤ ‖v‖ + ∑ i : Fin 4, ‖w i‖ := by
    change max ‖v‖ ‖w‖ ≤ _
    apply max_le
    · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => norm_nonneg _))
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (w j))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg v))
  have hbound := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_add (norm_nonneg v)
      (Finset.sum_nonneg (fun i _ => norm_nonneg (w i))),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (w i))] at hbound
  simp only [ofReal_norm] at hbound
  have hv : ‖v‖ₑ = eLpNorm f 2 volume := nativeRealL2_complexification_enorm f hf
  have hw (i : Fin 4) : ‖w i‖ₑ = eLpNorm (g i) 2 volume :=
    nativeRealL2_complexification_enorm (g i) (hg i)
  rw [hv] at hbound
  simp_rw [hw] at hbound
  exact hbound

theorem nativeScalarSmoothTest_L4_compact_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      ∀ (f : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ)
        (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume),
      (∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
        (∫ z, f z * fderiv ℝ test z (EuclideanWeakGraph.ambientDirections i)) =
          -(∫ z, g i z * test z)) →
      eLpNorm f 4 (volume.restrict C) ≤
        L * (eLpNorm f 2 volume + ∑ i, eLpNorm (g i) 2 volume) := by
  obtain ⟨L,hL,hbound⟩ := nativeWeakGraph_real_compact_L4_bound C hC
  refine ⟨L,hL,?_⟩
  intro f g hf hg hweak
  let u := nativeScalarWeakGraphOfSmoothTests f g hf hg hweak
  have hae : (fun z => (EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections u z).re)
      =ᵐ[volume.restrict C] f := by
    have hcoe : (hf.ofReal.toLp (fun z => (f z : ℂ)) : Model 4 → ℂ) =ᵐ[volume]
        fun z => (f z : ℂ) := hf.ofReal.coeFn_toLp
    filter_upwards [hcoe.restrict] with z hz
    change (hf.ofReal.toLp (fun z => (f z : ℂ)) z).re = f z
    rw [hz, Complex.ofReal_re]
  calc
    _ = eLpNorm (fun z => (EuclideanWeakGraph.value
        EuclideanWeakGraph.ambientDirections u z).re) 4 (volume.restrict C) :=
      (eLpNorm_congr_ae hae).symm
    _ ≤ L * ‖u‖ₑ := hbound u
    _ ≤ _ := mul_le_mul_right
      (nativeScalarWeakGraphOfSmoothTests_enorm_le f g hf hg hweak) L

end KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
