import KnotHolonomy.ProofExecution20261113.OriginalPhysicalL1LimitsGiveStrongSlicesAboveTheCore
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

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

open KnotHolonomy.ProofExecution20261113.OriginalPhysicalL1LimitsGiveStrongSlicesAboveTheCore

namespace KnotHolonomy.ProofExecution20261113.OriginalBothUncutEndsReadOneCommonStrongSliceSubsequence

universe u

open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

theorem one_subsequence_reads_both_actual_uncut_ends_strongly_on_almost_every_height :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ (A : ℕ → NativeP S → ℝ) (L : NativeP S → ℝ),
        (∀ n, Integrable (A n) S.measure) → Integrable L S.measure →
        Tendsto (fun n => ∫ q, |A n q - L q| ∂S.measure) atTop (𝓝 0) →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ᵐ t : ℝ, 1 < t → ∀ e : Bool,
          Integrable (fun y => L (pt e t y)) (endBaseVolume Knot ν e) ∧
          (∀ n, Integrable (fun y => A n (pt e t y)) (endBaseVolume Knot ν e)) ∧
          Tendsto (fun n => slice (fun q => |A (k n) q - L q|) e t) atTop (𝓝 0) ∧
          Tendsto (fun n => slice (A (k n)) e t) atTop (𝓝 (slice L e t)) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro c hc pt slice A L hA hL hlim
  let _ : SFinite (endBaseVolume Knot ν false) := by dsimp [endBaseVolume]; infer_instance
  let _ : SFinite (endBaseVolume Knot ν true) := by dsimp [endBaseVolume]; infer_instance
  obtain ⟨k, hk, hleft⟩ :=
    one_end_of_the_original_lone_limit_has_actual_integrable_slices_and_strong_convergence
      S.measure (endBaseVolume Knot ν false) (nativeEndRegion S.completion false) (pt false)
      (uncut_signed_curvature_transport S false (c false) (hc false)) A L hA hL hlim
  obtain ⟨j, hj, hright⟩ :=
    one_end_of_the_original_lone_limit_has_actual_integrable_slices_and_strong_convergence
      S.measure (endBaseVolume Knot ν true) (nativeEndRegion S.completion true) (pt true)
      (uncut_signed_curvature_transport S true (c true) (hc true))
      (fun n => A (k n)) L (fun n => hA (k n)) hL (hlim.comp hk.tendsto_atTop)
  have hall : ∀ᵐ t : ℝ, 1 < t → ∀ n,
      Integrable (fun y => A n (pt true t y)) (endBaseVolume Knot ν true) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mp
    apply ae_all_iff.mpr
    intro n
    have hi := (uncut_signed_curvature_transport S true (c true) (hc true) (A n) (hA n)).1
    unfold uncutRealTimeProduct at hi
    exact hi.prod_right_ae
  refine ⟨k ∘ j, hk.comp hj, ?_⟩
  filter_upwards [hleft, hright, hall] with t hl hr ha
  intro ht e
  cases e with
  | false =>
    obtain ⟨hi, hseq, hstrong, hint⟩ := hl ht
    exact ⟨hi, hseq, hstrong.comp hj.tendsto_atTop, hint.comp hj.tendsto_atTop⟩
  | true =>
    obtain ⟨hi, _, hstrong, hint⟩ := hr ht
    exact ⟨hi, ha ht, hstrong, hint⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothUncutEndsReadOneCommonStrongSliceSubsequence
