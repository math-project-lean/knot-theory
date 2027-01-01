import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Quantitative local Lp transfer for the actual normal covering map
and the original physical Riemannian measure. One compact geometric
constant works for all finite positive exponents and all measurable
scalar or vector functions. In particular the p=2 and p=4 estimates
needed by the original Sobolev construction use the same actual measure. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverLpTransfer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalComplementChart NativeNormalCoverAEPullback

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]

theorem actualNormalCover_compact_eLpNorm_bound (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Model 4)), MeasurableSet S → S ⊆ Q →
      S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      ∀ (p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ → ∀ (f : ASDGeometry.Complement G → W),
      AEStronglyMeasurable f (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) →
      ENNReal.ofReal c ^ (1 / p.toReal) *
        eLpNorm (fun z => f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) p
            (volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)) ≤
      eLpNorm f p (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) := by
  obtain ⟨c,hc,hbound⟩ := actualNormalCover_compact_lintegral_bound_ae
    G nu hnu D hD μ hμ q₀ s Q hQ
  refine ⟨c,hc,?_⟩
  intro S hS hSQ hsource p hp0 hptop f hf
  have hpow := hbound S hS hSQ hsource (fun q => ‖f q‖ₑ ^ p.toReal)
    (hf.aemeasurable.enorm.pow_const p.toReal)
  have hu := (actualNormalCover_aemeasurable_comp G nu hnu D hD μ hμ q₀ s S hS hsource
    f hf.aemeasurable).aestronglyMeasurable
  have hr : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hu,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow hpow hr

/-- Actual physical Lp membership implies Lp membership on every full
compact normal-cover preimage, including arbitrarily close to the axis. -/
theorem actualNormalCover_compact_memLp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (S : Set (Model 4)) (hS : MeasurableSet S) (hSQ : S ⊆ Q)
    (hsource : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (p : ℝ≥0∞) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : ASDGeometry.Complement G → W)
    (hf : MemLp f p (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S))) :
    MemLp (fun z => f (actualNormalComplementChart G (D.normalCharts s) q₀
      (ASDGeometry.normalUniformizingCoordinates nu z))) p
        (volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)) := by
  obtain ⟨c,hc,hbound⟩ := actualNormalCover_compact_lintegral_bound_ae
    G nu hnu D hD μ hμ q₀ s Q hQ
  have hpow := hbound S hS hSQ hsource (fun q => ‖f q‖ₑ ^ p.toReal)
    (hf.aemeasurable.enorm.pow_const p.toReal)
  have hfinite := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hptop hf.eLpNorm_lt_top
  have hu := (actualNormalCover_aemeasurable_comp G nu hnu D hD μ hμ q₀ s S hS hsource
    f hf.aemeasurable).aestronglyMeasurable
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hu).mpr
  exact ENNReal.lt_top_of_mul_ne_top_right (hpow.trans_lt hfinite).ne
    (ENNReal.ofReal_pos.mpr hc).ne'

#print axioms actualNormalCover_compact_eLpNorm_bound
#print axioms actualNormalCover_compact_memLp

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverLpTransfer
