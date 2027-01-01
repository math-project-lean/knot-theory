import ChartSlice
import ChartBalance
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 11500

open Set
open Function
open Filter
open MeasureTheory
open Topology
open scoped Topology BigOperators ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open P053E28
open P038.Cutoffs

section
open P053
private theorem chart_slice_family {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : NativeAtlasData X) (μ : Measure X)
    (ρ : A.Chart → A.Model → ℝ)
    {E H V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (i : (A).Chart) (u : E →ₗ[ℝ] H) (f : (A).Chart → E → A.Model → V)
    (D : E → X → ℝ)
    (hd : DenseRange u)
    (hl : ∀ j, ∀ s t : E, ∀ c : ℝ, ∀ z, f j (s + c • t) z = f j s z + c • f j t z)
    (hc : ∀ s, ContDiffOn ℝ ∞ (f i s) ((A).domain i)) (hi : ∀ s, Integrable (D s) μ)
    (he : ∀ s, ‖u s‖ ^ 2 = ∫ p, D s p ∂μ)
    (hq : ∀ j s, ∀ z ∈ (A).domain j, ‖f j s z‖ ^ 2 = ρ j z * D s ((A).projection j z))
    (hρ : ∀ j z, z ∈ A.domain j → 0 < ρ j z)
    (hr : ContinuousOn (ρ i) (A.domain i))
    (hm : Measure.map (A.projection i) (NativeChartMeasure.coordinateMeasure A i (ρ i)) =
      μ.restrict (A.projection i '' A.domain i))
    (ha : AEMeasurable (A.projection i) (NativeChartMeasure.coordinateMeasure A i (ρ i))) :
    ∃ R : H →L[ℝ] Lp V 2 (volume.restrict (A.domain i)), ‖R‖ ≤ 1 ∧
      (∀ s, (R (u s) : A.Model → V) =ᵐ[volume.restrict (A.domain i)] f i s) ∧
      (∀ s (w : Lp V 2 (volume.restrict (A.domain i))), inner ℝ (u s) (R.adjoint w) =
        ∫ z in (A).domain i, inner ℝ (f i s z) (w z)) ∧
      ∀ s t, (∀ j z, z ∈ (A).domain j →
        (A).projection j z ∉ (A).projection i '' (A).domain i → f j t z = 0) →
        inner ℝ (u s) (u t) = ∫ z in (A).domain i, inner ℝ (f i s z) (f i t z) := by
  have hnon (s : E) (y : X) : 0 ≤ D s y := by
    obtain ⟨j,z,hz,rfl⟩ := (A).covers y
    exact nonneg_of_mul_nonneg_right (by rw [← hq j s z hz]; exact sq_nonneg _) (hρ j z hz)
  obtain ⟨R,hR,hf,hadj,hpair⟩ :=
    chart_slice (A) i μ (ρ i) u (f i) D hr (fun z hz => (hρ i z hz).le)
      hm ha hd (hl i) (fun s => (hc s).continuousOn.aestronglyMeasurable
        ((A).domain_open i).measurableSet) hi hnon he (hq i)
  refine ⟨R,hR,hf,hadj,?_⟩
  intro s t ht
  apply hpair
  intro y hy
  obtain ⟨j,z,hz,rfl⟩ := (A).covers y
  have hz0 := ht j z hz hy
  have hz1 : f j (s+t) z = f j s z := by
    simpa only [one_smul,hz0,add_zero] using hl j s t 1 z
  have hu := (hρ j z hz).ne'
  constructor
  · apply mul_left_cancel₀ hu
    rw [← hq j (s+t) z hz,← hq j s z hz,hz1]
  · apply mul_left_cancel₀ hu
    rw [← hq j t z hz,hz0,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]

end

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)

local notation "X" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace X := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space X := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace X := actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
local notation "A" => Q.D7.native

local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "V" => (EuclideanSpace ℝ (Fin 12))
local notation "ν" j:arg => (volume.restrict ((A).domain j))

variable {E H : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem physical_slice (i : (A).Chart) (u : E →ₗ[ℝ] H) (f : (A).Chart → E → E4 → V)
    (D : E → X → ℝ)
    (hd : DenseRange u)
    (hl : ∀ j, ∀ s t : E, ∀ c : ℝ, ∀ z, f j (s + c • t) z = f j s z + c • f j t z)
    (hc : ∀ s, ContDiffOn ℝ ∞ (f i s) ((A).domain i)) (hi : ∀ s, Integrable (D s) Q.mu)
    (he : ∀ s, ‖u s‖ ^ 2 = ∫ p, D s p ∂Q.mu)
    (hq : ∀ j s, ∀ z ∈ (A).domain j, ‖f j s z‖ ^ 2 = ρ j z * D s ((A).projection j z)) :
    ∃ R : H →L[ℝ] Lp V 2 (ν i), ‖R‖ ≤ 1 ∧
      (∀ s, (R (u s) : E4 → V) =ᵐ[ν i] f i s) ∧
      (∀ s (w : Lp V 2 (ν i)), inner ℝ (u s) (R.adjoint w) =
        ∫ z in (A).domain i, inner ℝ (f i s z) (w z)) ∧
      ∀ s t, (∀ j z, z ∈ (A).domain j →
        (A).projection j z ∉ (A).projection i '' (A).domain i → f j t z = 0) →
        inner ℝ (u s) (u t) = ∫ z in (A).domain i, inner ℝ (f i s z) (f i t z) := by
  have hρ := P038Geometry.originalDensity_pos x d n S anchor hn Q
  have hr := (P038Geometry.originalDensity_smooth x d n S anchor hn Q i).continuousOn
  have hm : Measure.map ((A).projection i)
      (P053.NativeChartMeasure.coordinateMeasure (A) i (ρ i)) =
      Q.mu.restrict ((A).projection i '' (A).domain i) := by
    k036_done P038Geometry.originalFullChart_measure x d n S anchor hn Q i
  have ha := P038Geometry.originalProjection_aemeasurable x d n S anchor hn Q i
  exact chart_slice_family A Q.mu ρ i u f D hd hl hc hi he hq hρ hr hm ha

#print axioms physical_slice
end Knot036.Chart
end
