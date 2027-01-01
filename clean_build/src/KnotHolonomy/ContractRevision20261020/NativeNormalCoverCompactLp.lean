import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLpTransfer
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! Quantitative Lp control on an arbitrary compact FULL covering set.
Its actual off-axis projection supplies the physical integration set.
The axis is removed only as a proved Lebesgue null set, so compact
cutoff supports may meet it and no artificial punctured support rule
is imposed on the original orbifold core. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration
open NativeNormalCoverAlmostEverywhere NativeNormalCoverLpTransfer

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def actualCompactNormalCoordinates (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (P : Set (Model 4)) : Set (Model 4) :=
  (ASDGeometry.normalUniformizingCoordinates nu '' P) ∩
    (actualNormalComplementChart G C q₀).source

theorem actualCompactNormalCoordinates_measurable (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G)
    (P : Set (Model 4)) (hP : IsCompact P) :
    MeasurableSet (actualCompactNormalCoordinates G nu C q₀ P) :=
  (hP.image (ASDGeometry.normalUniformizingCoordinates_continuous nu)).measurableSet.inter
    (actualNormalComplementChart G C q₀).open_source.measurableSet

theorem actualNormalCover_compact_restrict_le (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G)
    (P : Set (Model 4)) (hsub : P ⊆ ASDGeometry.uniformizingSource G nu C) :
    volume.restrict P ≤ volume.restrict
      (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' actualCompactNormalCoordinates G nu C q₀ P) := by
  apply Measure.restrict_mono_ae
  filter_upwards [actualNormalProjection_ne_zero_ae] with z hn
  intro hz
  refine ⟨⟨z,hz,rfl⟩,?_⟩
  change z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
    (actualNormalComplementChart G C q₀).source
  rw [actualNormalCover_source_preimage]
  exact actualOffAxisSource_mem_of_normalProjection_ne_zero G nu C z (hsub hz) hn

variable {W V : Type*} [NormedAddCommGroup W] [NormedAddCommGroup V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- One compact geometric constant works for every actual physical
function and every measurable full-cover quantity bounded by it. -/
theorem actualNormalCover_fullCompact_eLpNorm_bound (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource G nu (D.normalCharts s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ →
      ∀ (F : Model 4 → W), AEStronglyMeasurable F (volume.restrict P) →
      ∀ (N : ASDGeometry.Complement G → V), AEStronglyMeasurable N
        (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ ''
          actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ P)) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s), z.val ∈ P →
        ‖F z.val‖ ≤ ‖N (ASDAdjoint.coverPoint nu (D.normalCharts s) z)‖) →
      eLpNorm F p (volume.restrict P) ≤
        (ENNReal.ofReal c ^ (1 / p.toReal))⁻¹ * eLpNorm N p
          (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ ''
            actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ P)) := by
  let Q := ASDGeometry.normalUniformizingCoordinates nu '' P
  have hQ : IsCompact Q := hP.image (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  let U := actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ P
  have hU : MeasurableSet U := actualCompactNormalCoordinates_measurable G nu (D.normalCharts s) q₀ P hP
  have hUQ : U ⊆ Q := inter_subset_left
  have hUsource : U ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source := inter_subset_right
  obtain ⟨c,hc,hbound⟩ := actualNormalCover_compact_eLpNorm_bound
    (W := V) G nu hnu D hD μ hμ q₀ s Q hQ
  refine ⟨c,hc,?_⟩
  intro p hp0 hptop F hF N hN hpoint
  have hmono : eLpNorm F p (volume.restrict P) ≤
      eLpNorm (fun z => N (actualNormalComplementChart G (D.normalCharts s) q₀
        (ASDGeometry.normalUniformizingCoordinates nu z))) p
          (volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' U)) := by
    apply (eLpNorm_mono_ae hF (g := fun z => N (actualNormalComplementChart G (D.normalCharts s) q₀
      (ASDGeometry.normalUniformizingCoordinates nu z))) ?_).trans
      (eLpNorm_mono_measure _ (actualNormalCover_compact_restrict_le G nu (D.normalCharts s) q₀ P hsub))
    filter_upwards [ae_restrict_mem hP.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s) :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero G nu (D.normalCharts s) z (hsub hz) hn⟩
    have h := hpoint zz hz
    rwa [← actualNormalCover_chart_point G nu (D.normalCharts s) q₀ zz] at h
  have hprod := (_root_.mul_le_mul_right hmono (ENNReal.ofReal c ^ (1 / p.toReal))).trans
    (hbound U hU hUQ hUsource p hp0 hptop N hN)
  have hpos : 0 < ENNReal.ofReal c ^ (1 / p.toReal) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top
  have htop : ENNReal.ofReal c ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  calc
    _ = (ENNReal.ofReal c ^ (1 / p.toReal))⁻¹ *
        ((ENNReal.ofReal c ^ (1 / p.toReal)) * eLpNorm F p (volume.restrict P)) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hpos.ne' htop,one_mul]
    _ ≤ _ := _root_.mul_le_mul_right hprod _

#print axioms actualNormalCover_compact_restrict_le
#print axioms actualNormalCover_fullCompact_eLpNorm_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
