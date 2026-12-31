import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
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
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads
    split_actual_body_and_end_measures uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

private theorem weighted_time_integral {Y : Type*} [MeasurableSpace Y]
    (m : Measure Y) [SFinite m] (F : ℝ × Y → ℝ) (H : ℝ → Y → ℝ) (g : ℝ → ℝ)
    (hg : ∀ t ≤ 1, g t = 0)
    (hF : Integrable F (((volume : Measure ℝ).restrict (Ioi (1 : ℝ))).prod m))
    (heq : ∀ t, 1 < t → ∀ y, F (t,y) = g t * H t y) :
    Integrable (fun t => g t * ∫ y, H t y ∂m) volume ∧
      (∫ x, F x ∂(((volume : Measure ℝ).restrict (Ioi (1 : ℝ))).prod m)) =
        ∫ t, g t * ∫ y, H t y ∂m := by
  let b := fun t => g t * ∫ y, H t y ∂m
  have hoff (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : b t = 0 := by
    unfold b
    rw [hg t (le_of_not_gt ht), zero_mul]
  have hs : Function.support b ⊆ Ioi (1 : ℝ) := by
    intro t ht
    by_contra hn
    exact ht (hoff t hn)
  have ha : (fun t => ∫ y, F (t,y) ∂m) =ᵐ[(volume : Measure ℝ).restrict (Ioi (1 : ℝ))] b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (∫ y, F (t,y) ∂m) = g t * ∫ y, H t y ∂m
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (heq t ht))
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp
    (hF.integral_prod_left.congr ha), ?_⟩
  rw [integral_prod F hF]
  exact (integral_congr_ae ha).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hoff)

theorem the_original_physical_height_tests_disintegrate_on_the_two_actual_uncut_ends :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    S.GeometryConditions →
    let h := fun p : P => actualCompletedHeight d p.val
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase K e) => (c e (endTimeCylinder K e (t,y))).val
      let slice := fun (f : P → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume K ν e
      (∀ e t y, 1 < t → h (pt e t y) = t) ∧
      (∀ A : P → Prop, (∀ᵐ p ∂S.measure, A p) →
        ∀ᵐ t : ℝ, 1 < t → ∀ e, ∀ᵐ y ∂endBaseVolume K ν e, A (pt e t y)) ∧
      ∀ (H : P → ℝ) (g : ℝ → ℝ), (∀ t ≤ 1, g t = 0) →
        Integrable (fun p => g (h p) * H p) S.measure →
        (∀ e, Integrable (fun t => g t * slice H e t) volume) ∧
        (∫ p, g (h p) * H p ∂S.measure) =
          ∫ t, g t * (slice H false t + slice H true t) := by
  intro K d ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hS h
  obtain ⟨hOpen, hSep, c, hc⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  refine ⟨c, hc, ?_⟩
  intro pt slice
  have htime (e : Bool) (t : ℝ) (y : EndBase K e) (ht : 1 < t) : h (pt e t y) = t := by
    let x := endTimeCylinder K e (t,y)
    have hx : x.2.val = t := by simp only [x, endTimeCylinder, dite_eq_left ht]
    have hp : ((c e x).val).val = canonicalEndPoint (disk := d) e x := (hc e).1 x
    change actualCompletedHeight d ((c e x).val).val = t
    rw [hp]
    unfold canonicalEndPoint
    rw [actualCompletedHeight_openEnd]
    exact hx
  refine ⟨htime, ?_, ?_⟩
  · intro A hA
    have each (e : Bool) : ∀ᵐ t : ℝ, 1 < t → ∀ᵐ y ∂endBaseVolume K ν e, A (pt e t y) := by
      let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
      obtain ⟨_, hT, hj, hmapT, hmapJ⟩ := hc e
      have ha : ∀ᵐ x ∂uncutRealTimeProduct K ν e, A (pt e x.1 x.2) := by
        rw [← hmapT, hT.ae_map_iff]
        have hb : ∀ᵐ x ∂nativeEndCylinderVolume K ν e, A (c e x).val := by
          apply (hj.ae_map_iff (p := A)).mp
          rw [hmapJ]
          exact ae_restrict_of_ae hA
        filter_upwards [hb] with x hx
        change A (c e (endTimeCylinder K e (endTimeProduct K e x))).val
        rw [endTimeCylinder_endTimeProduct]
        exact hx
      unfold uncutRealTimeProduct at ha
      exact (ae_restrict_iff' measurableSet_Ioi).mp (Measure.ae_ae_of_ae_prod ha)
    have both : ∀ᵐ t : ℝ, ∀ e, 1 < t → ∀ᵐ y ∂endBaseVolume K ν e, A (pt e t y) :=
      ae_all_iff.mpr each
    filter_upwards [both] with t ht
    exact fun htime' e => ht e htime'
  · intro H g hg hf
    let f := fun p : P => g (h p) * H p
    let b := fun e t => g t * slice H e t
    have hside (e : Bool) : Integrable (b e) volume ∧
        (∫ p in nativeEndRegion G e, f p ∂S.measure) = ∫ t, b e t := by
      let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
      obtain ⟨hi, he⟩ := uncut_signed_curvature_transport S e (c e) (hc e) f hf
      have hw := weighted_time_integral (endBaseVolume K ν e)
        (fun x => f (pt e x.1 x.2)) (fun t y => H (pt e t y)) g hg hi
        (fun t ht y => by unfold f; rw [htime e t y ht])
      exact ⟨hw.1, he.trans hw.2⟩
    have hcore : (∫ p in nativeCore G, f p ∂S.measure) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro p hp
      have hlo : h p ≤ 1 := by
        by_contra! hhigh
        obtain ⟨e, z, _, hz⟩ :=
          actual_completed_height_above_core_is_on_an_original_end d 1 (by norm_num) p.val hhigh
        change ASDGeometry.openEndMap (d := d) e z = p.val at hz
        have ht : 1 < z.2.val := by
          change 1 < actualCompletedHeight d p.val at hhigh
          rwa [← hz, actualCompletedHeight_openEnd] at hhigh
        have hm : p ∈ nativeEndRegion G e := ⟨z, ht, hz⟩
        cases e
        · exact hp (Or.inl hm)
        · exact hp (Or.inr hm)
      unfold f
      rw [hg _ hlo, zero_mul]
    refine ⟨fun e => (hside e).1, ?_⟩
    have hfC : Integrable f (S.measure.restrict (nativeCore G)) := hf.integrableOn
    have hfL : Integrable f (S.measure.restrict (nativeEndRegion G false)) := hf.integrableOn
    have hfU : Integrable f (S.measure.restrict (nativeEndRegion G true)) := hf.integrableOn
    calc
      _ = ∫ p, f p ∂(S.measure.restrict (nativeCore G) +
          (S.measure.restrict (nativeEndRegion G false) +
           S.measure.restrict (nativeEndRegion G true))) :=
        congrArg (fun μ : Measure P => ∫ p, f p ∂μ)
          (split_actual_body_and_end_measures S hOpen hSep)
      _ = (∫ t, b false t) + (∫ t, b true t) := by
        rw [integral_add_measure hfC (hfL.add_measure hfU), integral_add_measure hfL hfU,
          hcore, zero_add, (hside false).2, (hside true).2]
      _ = _ := by
        rw [← integral_add (hside false).1 (hside true).1]
        exact integral_congr_ae (Eventually.of_forall fun t => (mul_add _ _ _).symm)

end KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
