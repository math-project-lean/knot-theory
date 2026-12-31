import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart
import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1290000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalEveryCompactSetOfTrueLiftsDominatesTheSamePhysicalMeasureInBothKindsOfChart OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison
open private uniformizing_fiber_distance_at_axis from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
set_option maxHeartbeats 1520000000
set_option maxRecDepth 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySingularFiberFitsOneStrongLiftAndItsOwnLocalPhysicalMeasureComparison

universe u

theorem a_unique_axis_fiber_localizes_the_native_measure_to_any_prescribed_regularized_inverse_neighborhood :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let V := Model 4
    let M := Completion.Ambient disk
    ∀ (s : Completion.Surface disk) (b : V) (R : ℝ) (L : V ≃L[ℝ] V)
      (Z : Set M) (p₀ : M),
      let Ch := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν Ch
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch
      let proj := ASDGeometry.uniformizingMap G ν Ch
      let α := fun z => b + L z
      let Y := (α ⁻¹' U) ∩ (proj ∘ α) ⁻¹' Z
      ASDGeometry.normalProjection b = 0 → 0 < R →
      Metric.closedBall b R ⊆ U →
      p₀ ∈ interior Z → IsCompact Y → (proj ∘ α) '' Y = Z →
      (∀ p : P, p.val ≠ p₀) →
      ∃ x ∈ Y, proj (α x) = p₀ ∧ ASDGeometry.normalProjection (α x) = 0 ∧
        ∀ K : Set V, x ∈ interior K → α '' K ⊆ Metric.ball b R →
          ∃ (D : Set M) (Q : Set V) (q : V → P),
            let ρ := (volume : Measure V).restrict Q
            IsOpen D ∧ p₀ ∈ D ∧ D ⊆ Z ∧ IsCompact Q ∧ Q ⊆ interior K ∧
            AEMeasurable q ρ ∧ Measure.map q ρ ≪ S.measure ∧
            (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ S.measure.restrict ((Subtype.val : P → M) ⁻¹' D)
              ≤ c • Measure.map q ρ) ∧
            ∀ᵐ z ∂ρ, z ∈ Q ∧ ∃ h : α z ∈ U₀,
              q z = ASDAdjoint.coverPoint ν Ch ⟨α z,h⟩ := by
  intro Knot disk ν omega S hg G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro V M s b R L Z p₀ Ch U U₀ proj α Y hb hR hU hp hY hsurj hsing
  obtain ⟨x, hx, hxp⟩ := (show p₀ ∈ (proj ∘ α) '' Y from by rw [hsurj]; exact interior_subset hp)
  change proj (α x) = p₀ at hxp
  have hxu : α x ∈ U := hx.1
  have haxis : ASDGeometry.normalProjection (α x) = 0 := by
    by_contra hn
    have hoff : α x ∈ U₀ := by
      refine ⟨hxu, ?_⟩
      intro hs
      have hz := (Ch.surface_iff (ASDGeometry.normalUniformizingCoordinates ν (α x)) hxu).1 hs
      apply KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_ne_zero ν hn
      let a := KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν
        (ASDGeometry.normalProjection (α x))
      change (ASDGeometry.tangentialProjection (α x) + ASDGeometry.normalInclusion a) 2 = 0 ∧
        (ASDGeometry.tangentialProjection (α x) + ASDGeometry.normalInclusion a) 3 = 0 at hz
      change a = 0
      have ha : a 0 = 0 ∧ a 1 = 0 := by
        simpa [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
          EuclideanSpace.inner_single_left] using hz
      ext i
      fin_cases i <;> simp [ha.1, ha.2]
    exact hsing (ASDAdjoint.coverPoint ν Ch ⟨α x, hoff⟩) hxp
  have hcoord : α x 2 = 0 ∧ α x 3 = 0 := by
    have h0 := congrFun (congrArg WithLp.ofLp haxis) (0 : Fin 2)
    have h1 := congrFun (congrArg WithLp.ofLp haxis) (1 : Fin 2)
    constructor
    · simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using h0
    · simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using h1
  have huniq : ∀ y ∈ Y, (proj ∘ α) y = p₀ → y = x := by
    intro y hy he
    have hd := uniformizing_fiber_distance_at_axis G ν Ch hcoord
      (show α y ∈ U from hy.1) hxu (he.trans hxp.symm)
    rw [dist_self] at hd
    exact L.injective (add_left_cancel (show b + L y = b + L x from dist_eq_zero.mp hd))
  refine ⟨x, hx, hxp, haxis, ?_⟩
  intro K hxK hK
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxK)
  let Q := Metric.closedBall x (r / 2)
  have hcQ : IsCompact Q := isCompact_closedBall _ _
  have hQK : Q ⊆ interior K := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hxQ : x ∈ interior Q :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hr))
  let D := interior Z \ (proj ∘ α) '' (Y \ interior Q)
  have hf : ContDiff ℝ ∞ α := contDiff_const.add L.contDiff
  have hc : ContinuousOn (proj ∘ α) Y := by
    have hpj : ContinuousOn proj U :=
      Ch.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ h => h)
    exact hpj.comp hf.continuous.continuousOn (fun _ h => h.1)
  have ho : IsOpen D := isOpen_interior.sdiff
    (((hY.diff isOpen_interior).image_of_continuousOn (hc.mono (fun _ h => h.1))).isClosed)
  have hpD : p₀ ∈ D := by
    refine ⟨hp, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hy.2 ((huniq y hy.1 he).symm ▸ hxQ)
  have hDZ : D ⊆ Z := fun _ h => interior_subset h.1
  have hlocal : ∀ y ∈ Y, (proj ∘ α) y ∈ D → y ∈ Q := by
    intro y hy hd
    apply interior_subset (s := Q)
    by_contra hh
    exact hd.2 ⟨y, ⟨hy, hh⟩, rfl⟩
  let W := Metric.ball b R
  let A := (Subtype.val : P → M) ⁻¹' D
  have hoA : IsOpen A := ho.preimage continuous_subtype_val
  have hA : @MeasurableSet P (borel P) A := MeasurableSpace.measurableSet_generateFrom hoA
  have hQW : α '' Q ⊆ W := (image_mono (hQK.trans interior_subset)).trans hK
  have him : ∀ p ∈ A, p.val ∈ proj '' W := by
    intro p hp'
    have hex : p.val ∈ (proj ∘ α) '' Y := by rw [hsurj]; exact hDZ hp'
    obtain ⟨y, hy, he⟩ := hex
    have hd : (proj ∘ α) y ∈ D := he.symm ▸ (show p.val ∈ D from hp')
    exact ⟨α y, hQW (mem_image_of_mem α (hlocal y hy hd)), he⟩
  let β := fun z : V => L.symm (z - b)
  have hab : ∀ z, α (β z) = z := by
    intro z
    change b + L (L.symm (z - b)) = z
    rw [L.apply_symm_apply, add_comm, sub_add_cancel]
  have hba : ∀ z, β (α z) = z := by
    intro z
    simp [α, β]
  have hl : ∀ z ∈ W, ∀ p ∈ A, proj z = p.val → z ∈ α '' Q := by
    intro z hz p hp' he
    have hd : (proj ∘ α) (β z) ∈ D := by
      rw [Function.comp_apply, hab, he]
      exact hp'
    have hy : β z ∈ Y := by
      refine ⟨?_, hDZ hd⟩
      change α (β z) ∈ U
      rw [hab]
      exact hU (Metric.ball_subset_closedBall hz)
    exact ⟨β z, hlocal _ hy hd, hab z⟩
  obtain ⟨q, hqm, hraw, hcmp⟩ :=
    (the_actual_ordinary_and_full_axis_volume_laws_bound_each_base_patch_by_the_flat_measure_of_all_its_lifts
      S hg).2 s b R hb hR hU
  have hphys := hcmp (α '' Q) A (hcQ.image hf.continuous) hQW hA him hl
  let σ := (volume : Measure V).restrict (α '' Q)
  let ρ := (volume : Measure V).restrict Q
  change AEMeasurable q (((volume : Measure V).restrict W).restrict (α '' Q)) ∧
    Measure.map q (((volume : Measure V).restrict W).restrict (α '' Q)) ≪ S.measure ∧
    ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ S.measure.restrict A ≤
      a • Measure.map q (((volume : Measure V).restrict W).restrict (α '' Q)) at hphys
  rw [Measure.restrict_restrict_of_subset hQW] at hphys
  obtain ⟨hmq, hqa, a, ha, hdom⟩ := hphys
  have hβ : ContDiff ℝ ∞ β := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨_, _, _, hm, hac, c, hc', hbound⟩ :=
    coordinate_change_and_its_local_inverse_control_the_same_flat_pushforward_on_any_compact_lift
      univ Q α β isOpen_univ hcQ (subset_univ _) hf.contDiffOn
      (fun z _ => ⟨hβ.contDiffAt, hba z, Eventually.of_forall hab⟩)
  have hqm' : AEMeasurable q (Measure.map α ρ) := hmq.mono_ac hac
  have hmap : Measure.map q (Measure.map α ρ) = Measure.map (q ∘ α) ρ :=
    AEMeasurable.map_map_of_aemeasurable hqm' hm
  refine ⟨D, Q, q ∘ α, ho, hpD, hDZ, hcQ, hQK,
    (hqm.comp hf.continuous.measurable).aemeasurable, ?_, ?_, ?_⟩
  · rw [← hmap]
    exact (hac.map_of_aemeasurable hmq).trans hqa
  · refine ⟨a * c, ENNReal.mul_ne_top ha hc', ?_⟩
    rw [← hmap]
    apply hdom.trans
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply_of_aemeasurable hmq ht,
      Measure.map_apply_of_aemeasurable hqm' ht, smul_eq_mul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound (q ⁻¹' t)) (show 0 ≤ a from bot_le)
  · have hs : σ ≤ (volume : Measure V).restrict W := Measure.restrict_mono hQW le_rfl
    have hh := ae_of_ae_map hm (hac.ae_le (ae_mono hs hraw))
    exact (ae_restrict_mem hcQ.measurableSet).and hh

end KnotHolonomy.ProofExecution20261113.OriginalEverySingularFiberFitsOneStrongLiftAndItsOwnLocalPhysicalMeasureComparison
