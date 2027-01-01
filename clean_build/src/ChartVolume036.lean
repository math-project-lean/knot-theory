import P053N12OriginalNativeCompleteness
import LocalPair
import P053ChartDensityIntegral
import ChartSlice
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry

open P036OriginalTargetDensity
open Geometry.GG37
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "A" => D.atlas
local notation "E" => D.atlas.Model
local notation "m" => D.atlas.dimension
local notation "U" i:arg => D.atlas.domain i
local notation "V" => D.colour
local notation "G" => D.metric
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053
open P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

def chartVolume : Prop := ∀ i,
  Measure.map (D.atlas.projection i) (DeckPhysicalMeasure.chartMeasure D.atlas D.metric i) =
  D.measure.restrict (D.atlas.projection i '' D.atlas.domain i)

def rootDensity (i : D.atlas.Chart) (z : E) : ℝ := Real.sqrt ((rho) i z)

theorem rho_positive (i : D.atlas.Chart) (z : E) (hz : z ∈ U i) :
    0 < (rho) i z := by
  rw [density_normalized]
  exact NormalizedChartDensity.density_pos D.metric i z hz

theorem rho_smooth (i : D.atlas.Chart) : ContDiffOn ℝ ∞ ((rho) i) (U i) := by
  exact (NormalizedChartDensity.density_smooth D.metric i).congr
    (fun z _ => density_normalized D.atlas D.metric i z)

theorem root_pos (i : D.atlas.Chart) (z : E) (hz : z ∈ U i) :
    0 < rootDensity D i z := Real.sqrt_pos.mpr (rho_positive D i z hz)

theorem root_smooth (i : D.atlas.Chart) :
    ContDiffOn ℝ ∞ (rootDensity D i) (U i) :=
  (rho_smooth D i).sqrt (fun z hz => (rho_positive D i z hz).ne')

theorem root_sq (i : D.atlas.Chart) (z : E) (hz : z ∈ U i) :
    rootDensity D i z ^ 2 = (rho) i z := Real.sq_sqrt (rho_positive D i z hz).le

theorem root_norm (i : D.atlas.Chart) (z : E) (hz : z ∈ U i) (v : Fibre) :
    ‖rootDensity D i z • v‖ ^ 2 = (rho) i z * ‖v‖ ^ 2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,root_sq D i z hz]

theorem projection_ae (i : D.atlas.Chart) :
    AEMeasurable (D.atlas.projection i) (DeckPhysicalMeasure.chartMeasure D.atlas D.metric i) := by
  apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
  exact (D.atlas.projection_continuous i).aemeasurable (D.atlas.domain_open i).measurableSet

variable {J H : Type*} [AddCommGroup J] [Module ℝ J] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

def restrictionLaw (ι : J →ₗ[ℝ] H) (f : D.atlas.Chart → J → E → Fibre)
    (i : D.atlas.Chart) (R : H →L[ℝ] Lp Fibre 2 (nu i)) : Prop :=
  ‖R‖ ≤ 1 ∧
  (∀ s : J, (R (ι s) : E → Fibre) =ᵐ[nu i] f i s) ∧
  ∀ s t : J, (∀ j z, z ∈ U j →
    D.atlas.projection j z ∉ D.atlas.projection i '' D.atlas.domain i → f j t z = 0) →
    inner ℝ (ι s) (ι t) = ∫ z in U i, inner ℝ (f i s z) (f i t z)

theorem restrict_frame (hm : chartVolume D)
    (ι : J →ₗ[ℝ] H) (f : D.atlas.Chart → J → E → Fibre) (q : J → D.Base → ℝ)
    (hd : DenseRange ι) (hl : ∀ j, ∀ s t : J, ∀ c : ℝ, ∀ z,
      f j (s + c • t) z = f j s z + c • f j t z)
    (hc : ∀ i s, ContDiffOn ℝ ∞ (f i s) (U i)) (hi : ∀ s, Integrable (q s) D.measure)
    (he : ∀ s, ‖ι s‖ ^ 2 = ∫ p, q s p ∂D.measure)
    (hq : ∀ j s, ∀ z ∈ U j, ‖f j s z‖ ^ 2 = (rho) j z * q s (D.atlas.projection j z))
    (i : D.atlas.Chart) : ∃ R, restrictionLaw D ι f i R := by
  have hnon (s : J) (y : D.Base) : 0 ≤ q s y := by
    obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers y
    exact nonneg_of_mul_nonneg_right (by rw [← hq j s z hz]; exact sq_nonneg _) (rho_positive D j z hz)
  obtain ⟨R,hR,hf,_,hpair⟩ :=
    chart_slice D.atlas i D.measure ((rho) i) ι (f i) q (rho_smooth D i).continuousOn
      (fun z hz => (rho_positive D i z hz).le) (hm i) (projection_ae D i) hd (hl i)
      (fun s => (hc i s).continuousOn.aestronglyMeasurable
        (D.atlas.domain_open i).measurableSet) hi hnon he (hq i)
  refine ⟨R,hR,hf,?_⟩
  intro s t ht
  apply hpair
  intro y hy
  obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers y
  have hz0 := ht j z hz hy
  have hz1 : f j (s+t) z = f j s z := by
    simpa only [one_smul,hz0,add_zero] using hl j s t 1 z
  have hu := (rho_positive D j z hz).ne'
  constructor
  · apply mul_left_cancel₀ hu
    rw [← hq j (s+t) z hz,← hq j s z hz,hz1]
  · apply mul_left_cancel₀ hu
    rw [← hq j t z hz,hz0,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]

#print axioms chartVolume
#print axioms rootDensity
#print axioms rho_positive
#print axioms rho_smooth
#print axioms root_pos
#print axioms root_smooth
#print axioms root_sq
#print axioms root_norm
#print axioms projection_ae
#print axioms restrictionLaw
#print axioms restrict_frame
end Knot036.Tail
end
