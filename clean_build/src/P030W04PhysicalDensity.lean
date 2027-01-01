import P030ActualW04FiniteNorms

/-! The W04 finite-jet density is the existing normalized GG09 chart measure.
Its chart pushforwards reproduce the original GG11 physical measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open scoped Topology BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance p030W04DensityTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030W04DensityMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) :=
  borel _
local instance p030W04DensityBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p030W04DensityT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q

namespace Analytic.W04

/-- Literal GG09 density, with precisely the original isotropy order. -/
theorem originalDensity_ennreal (i : (A).Chart) (z : E4) :
    ENNReal.ofReal (ρ i z) = ((A).order i : ℝ≥0∞)⁻¹ *
      gg09_1048GramDensity (Q.D8.metric.tensor i) z := by
  rw [originalDensity, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr ((A).order_pos i)),
    ENNReal.ofReal_natCast]
  rfl

theorem originalDensity_original_chart_order (i : (A).Chart) (z : E4) :
    ENNReal.ofReal (ρ i z) = ((Q.D7.charts.chart i).order : ℝ≥0∞)⁻¹ *
      gg09_1048GramDensity (Q.D8.metric.tensor i) z := by
  rw [originalDensity_ennreal, (Q.D11.native.chartOrder i).2]

/-- Push forward the exact W04 real density on the full native chart. -/
def originalDensityPushforward (i : (A).Chart) :
    Measure (ActualTwoCapAttachment x d S.completion) :=
  Measure.map ((A).projection i)
    ((volume.restrict ((A).domain i)).withDensity (fun z => ENNReal.ofReal (ρ i z)))

theorem originalDensityPushforward_eq_GG09 (i : (A).Chart) :
    originalDensityPushforward x d n S anchor hn Q i =
      GG09Selected1061.actualNormalizedChartGram x d n S hn Q.g Q.D7 Q.D8 i := by
  have hp : AEMeasurable ((A).projection i)
      ((volume.restrict ((A).domain i)).withDensity
        (gg09_1048GramDensity (Q.D8.metric.tensor i))) :=
    ((A).projection_continuous i).aemeasurable ((A).domain_open i).measurableSet |>.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hz : ((A).order i : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt ((A).order_pos i))
  have hfinite : ((A).order i : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hz
  have hd : (fun z => ENNReal.ofReal (ρ i z)) =
      ((A).order i : ℝ≥0∞)⁻¹ • gg09_1048GramDensity (Q.D8.metric.tensor i) := by
    funext z
    exact originalDensity_ennreal x d n S anchor hn Q i z
  have hwd := congrArg
    (fun f : E4 → ℝ≥0∞ => ((volume : Measure E4).restrict ((A).domain i)).withDensity f) hd
  have hscale := hwd.trans (withDensity_smul' _ _ hfinite)
  have hmap := congrArg
    (fun μ : Measure E4 => Measure.map ((A).projection i) μ) hscale
  exact hmap.trans (Measure.map_smul _ hp)

/-- The same physical measure on the entire original native chart footprint. -/
theorem originalDensity_fullChartReadback (i : (A).Chart) :
    (originalDensityPushforward x d n S anchor hn Q i).restrict
      ((A).projection i '' (A).domain i) =
    Q.mu.restrict ((A).projection i '' (A).domain i) := by
  rw [originalDensityPushforward_eq_GG09]
  exact Q.D11.native.fullChartReadback i

/-- The existing GG11 disjoint cells assemble these densities into Q.mu. -/
theorem originalDensity_physical_measure :
    (Measure.sum fun i => (originalDensityPushforward x d n S anchor hn Q i).restrict
      (Q.D11.native.cell i)) = Q.mu := by
  have h : (Measure.sum fun i : (A).Chart =>
      (GG09Selected1061.actualNormalizedChartGram x d n S hn Q.g Q.D7 Q.D8 i).restrict
        (Q.D11.native.cell i)) = Q.mu := Q.D11.native.integrationReadback
  have hf :
      (fun i : (A).Chart => (originalDensityPushforward x d n S anchor hn Q i).restrict
        (Q.D11.native.cell i)) =
      (fun i : (A).Chart =>
        (GG09Selected1061.actualNormalizedChartGram x d n S hn Q.g Q.D7 Q.D8 i).restrict
          (Q.D11.native.cell i)) := by
    funext i
    exact congrArg (fun μ : Measure (ActualTwoCapAttachment x d S.completion) =>
      μ.restrict (Q.D11.native.cell i))
      (originalDensityPushforward_eq_GG09 x d n S anchor hn Q i)
  exact (congrArg
    (fun f : (A).Chart → Measure (ActualTwoCapAttachment x d S.completion) => Measure.sum f)
    hf).trans h

theorem originalDensity_physical_lintegral
    (f : ActualTwoCapAttachment x d S.completion → ℝ≥0∞) :
    (∫⁻ y, f y ∂(Measure.sum fun i =>
      (originalDensityPushforward x d n S anchor hn Q i).restrict (Q.D11.native.cell i))) =
      ∫⁻ y, f y ∂Q.mu := by
  rw [originalDensity_physical_measure]

#print axioms originalDensity_ennreal
#print axioms originalDensity_original_chart_order
#print axioms originalDensityPushforward_eq_GG09
#print axioms originalDensity_fullChartReadback
#print axioms originalDensity_physical_measure
#print axioms originalDensity_physical_lintegral
end Analytic.W04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
