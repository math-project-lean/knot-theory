import LimitDensity036
import ChartVolume036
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
open P043NativeChannelCores
open Geometry.GG37
open P039OriginalChannelDensity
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

theorem root_diff_le {H : Type*} [NormedAddCommGroup H]
    {c a b d : ℝ} (hc : 0 < c) (x y : H)
    (hx : ‖x‖ ^ 2 = c * a) (hy : ‖y‖ ^ 2 = c * b)
    (hd : ‖x-y‖ ^ 2 = c * d) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ d := by
  have hx' : Real.sqrt c * Real.sqrt a = ‖x‖ := by
    rw [← Real.sqrt_mul hc.le,← hx,Real.sqrt_sq (norm_nonneg _)]
  have hy' : Real.sqrt c * Real.sqrt b = ‖y‖ := by
    rw [← Real.sqrt_mul hc.le,← hy,Real.sqrt_sq (norm_nonneg _)]
  apply le_of_mul_le_mul_left _ hc
  conv_lhs => lhs; rw [← Real.sq_sqrt hc.le]
  rw [← mul_pow,mul_sub,hx',hy',← hd]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2

variable {J H : Type*} [AddCommGroup J] [Module ℝ J]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem global_limit (a : J →ₗ[ℝ] H) (f : D.atlas.Chart → J → E → Fibre)
    (e : J → D.Base → ℝ)
    (hl : ∀ i, ∀ s t : J, ∀ c : ℝ, ∀ z,
      f i (s + c • t) z = f i s z + c • f i t z)
    (hi : ∀ s, Integrable (e s) D.measure) (hn : ∀ s, ‖a s‖ ^ 2 = ∫ p, e s p ∂D.measure)
    (hq : ∀ j s, ∀ z ∈ U j, ‖f j s z‖ ^ 2 = (rho) j z * e s (D.atlas.projection j z))
    (u : ℕ → J) (x : H) (hx : Tendsto (fun n => a (u n)) atTop (𝓝 x)) :
    ∃ g : D.Base → ℝ, Integrable g D.measure ∧ (∀ p, 0 ≤ g p) ∧
      (∫ p, g p ∂D.measure) = ‖x‖ ^ 2 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂D.measure, Tendsto (fun k => e (u (φ k)) p) atTop (𝓝 (g p)) := by
  refine limit_density D.measure a e hi ?_ hn ?_ u x hx
  · intro s p
    obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers p
    exact nonneg_of_mul_nonneg_right (by rw [← hq j s z hz]; exact sq_nonneg _)
      (rho_positive D j z hz)
  · intro s t p
    obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers p
    apply root_diff_le (rho_positive D j z hz) (f j s z) (f j t z) (hq j s z hz) (hq j t z hz)
    rw [← hq j (s-t) z hz]
    have hs : f j (s-t) z = f j s z - f j t z := by
      simpa only [sub_eq_add_neg, neg_one_smul] using hl j s t (-1) z
    rw [hs]

#print axioms root_diff_le
#print axioms global_limit
end Knot036.Tail
end
