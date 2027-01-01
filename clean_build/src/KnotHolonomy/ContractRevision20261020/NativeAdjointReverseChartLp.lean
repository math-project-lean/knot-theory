import KnotHolonomy.ContractRevision20261020.NativeReverseChartTensorBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp

/-! Original adjoint-bundle reverse estimates. The required fixed chart
isometry is derived from the same prescribed J, and the Lp inequality uses
the literal original weightedTensor array. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors ASDAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : SmoothMetric (n := 4) (ASDGeometry.Complement G))
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

theorem actualAdjointWeightedTensor_compact_reverse_bound :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber E) q →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ a : Tensor (n := 4) (V := Fiber E) p,
        ‖CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)‖ ≤
        B * ∑ indices : Fin p → Fin 4, ∑ out : Fin r,
          |CovariantWeakSobolev.tensorCoefficient AdjointModel b a q indices out z| := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  exact actualWeightedTensor_compact_reverse_bound AdjointModel g b q p C hC hsub
    (fun z hz v => NativeAdjointChartIsometry.continuousLinearEquivAt_norm E J q _ hz.2 v)

/-- This finite-array estimate is used only on the already specified true
chart. The two measurability conditions are explicit analytic prerequisites. -/
theorem actualAdjointWeightedTensor_eLpNorm_chart_reverse_bound :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ a : Tensor (n := 4) (V := Fiber E) p,
        ∀ e : ℝ≥0∞, 1 ≤ e →
        AEStronglyMeasurable (fun z =>
          CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
            ((extChartAt (𝓡 4) q).symm z)) (volume.restrict C) →
        (∀ indices out, AEStronglyMeasurable
          (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q indices out)
          (volume.restrict C)) →
        eLpNorm (fun z => CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)) e (volume.restrict C) ≤
          L * ∑ indices : Fin p → Fin 4, ∑ out : Fin r,
            eLpNorm (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q indices out)
              e (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  obtain ⟨B, hB, hbound⟩ := actualAdjointWeightedTensor_compact_reverse_bound E J g b q p C hC hsub
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro a e he ha hcoef
  let f (indices : Fin p → Fin 4) (out : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient AdjointModel b a q indices out
  have houter : (fun z => ∑ indices : Fin p → Fin 4, ∑ out : Fin r, |f indices out z|) =
      ∑ indices : Fin p → Fin 4, (fun z => ∑ out : Fin r, |f indices out z|) := by
    funext z
    simp only [Finset.sum_apply]
  have hinner (indices : Fin p → Fin 4) :
      (fun z => ∑ out : Fin r, |f indices out z|) =
        ∑ out : Fin r, (fun z => |f indices out z|) := by
    funext z
    simp only [Finset.sum_apply]
  calc
    _ ≤ ENNReal.ofReal B * eLpNorm
        (fun z => ∑ indices : Fin p → Fin 4, ∑ out : Fin r, |f indices out z|)
        e (volume.restrict C) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ha
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)))]
      exact hbound z hz a
    _ ≤ _ := by
      apply mul_le_mul_right
      rw [houter]
      apply (eLpNorm_sum_le he).trans
      apply Finset.sum_le_sum
      intro indices hi
      rw [hinner]
      apply (eLpNorm_sum_le he).trans
      apply Finset.sum_le_sum
      intro out ho
      have hm := eLpNorm_norm (f indices out) (hcoef indices out) (p := e)
      simpa only [Real.norm_eq_abs] using hm.le

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
