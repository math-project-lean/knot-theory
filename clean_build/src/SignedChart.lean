import ChartBalance
import CutRows

noncomputable section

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

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 11500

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
local notation "K" => (Set.univ : Set X)
local notation "hK" => (isCompact_univ : IsCompact (K))
local notation "I" => P053E28.CompactAtlasIndex (A) (K) (hK)
local notation "i" a:arg => (GG39bNativeLocallyFinite.closures (A) (K) (hK)).chart a
local notation "χ" a:arg => P053E28.compactAtlasNativeChi (A) (K) (hK) a
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q

theorem chart_continuous (E : X → ℝ)
    (he : ∀ j, ContinuousOn (fun z => E ((A).projection j z)) ((A).domain j)) :
    Continuous E := by
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨j, z, hz, rfl⟩ := (A).covers p
  let W := (A).domain j ∩ (E ∘ (A).projection j) ⁻¹' V
  have hW : IsOpen W := (continuousOn_open_iff ((A).domain_open j)).mp (he j) V hV
  have hImage : IsOpen ((A).projection j '' W) := (A).projection_open j W hW inter_subset_left
  have hzW : z ∈ W := ⟨hz, hp⟩
  refine mem_of_superset (hImage.mem_nhds (mem_image_of_mem ((A).projection j) hzW)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

private def chart_weight (E : X → ℝ) (a : (I)) (z : (A).Model) : ℝ :=
  (χ a) z ^ 2 * ((ρ) (i a) z * E ((A).projection (i a) z))

local notation "Ψ" => chart_weight x d n S anchor hn Q

private theorem chart_weight_integrable (E : X → ℝ) (hc : Continuous E) (a : (I)) :
    IntegrableOn ((Ψ) E a) ((A).domain (i a)) volume := by
  have hχ : Continuous (χ a) := (factor_smooth (A) Q.D7.laws a).continuous
  have hρ : ContinuousOn ((ρ) (i a)) ((A).domain (i a)) :=
    (P038Geometry.originalDensity_smooth x d n S anchor hn Q (i a)).continuousOn
  have hE : ContinuousOn (fun z => E ((A).projection (i a) z)) ((A).domain (i a)) :=
    hc.comp_continuousOn ((A).projection_continuous (i a))
  have hOn : ContinuousOn ((Ψ) E a) ((A).domain (i a)) :=
    (hχ.continuousOn.pow 2).mul (hρ.mul hE)
  have hSupport : tsupport ((Ψ) E a) ⊆ tsupport (χ a) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hnz
    exact hz (by simp only [chart_weight, image_eq_zero_of_notMem_tsupport hnz,
      zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hCompact : HasCompactSupport ((Ψ) E a) :=
    (factor_compact (A) a).of_isClosed_subset (isClosed_tsupport _) hSupport
  have hContinuous : Continuous ((Ψ) E a) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ (A).domain (i a)
    · exact hOn.continuousAt (((A).domain_open (i a)).mem_nhds hz)
    · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (factor_support (A) a (hSupport h))))
  exact (hContinuous.integrable_of_hasCompactSupport hCompact).integrableOn

theorem chart_signed (E : X → ℝ) (hc : Continuous E) (hi : Integrable E Q.mu) :
    (∑ a : (I), ∫ z in (A).domain (i a), (χ a) z ^ 2 * ((ρ) (i a) z * E ((A).projection (i a) z))) =
      ∫ p, E p ∂Q.mu := by
  let N : X → ℝ := fun p => |E p|
  let P : X → ℝ := fun p => E p + N p
  have hcN : Continuous N := hc.abs
  have hcP : Continuous P := hc.add hcN
  have hiN : Integrable N Q.mu := by
    simpa only [N, Real.norm_eq_abs] using hi.norm
  have hiP : Integrable P Q.mu := hi.add hiN
  have hN (p : X) : 0 ≤ N p := abs_nonneg _
  have hP (p : X) : 0 ≤ P p := by
    change 0 ≤ E p + |E p|
    linarith only [neg_abs_le (E p)]
  have hSplit (p : X) : E p = P p - N p := by
    dsimp [P, N]
    ring
  have hLocal (a : (I)) :
      (∫ z in (A).domain (i a), (Ψ) E a z) =
        (∫ z in (A).domain (i a), (Ψ) P a z) -
          (∫ z in (A).domain (i a), (Ψ) N a z) := by
    rw [← integral_sub (chart_weight_integrable x d n S anchor hn Q P hcP a)
      (chart_weight_integrable x d n S anchor hn Q N hcN a)]
    apply setIntegral_congr_fun ((A).domain_open (i a)).measurableSet
    intro z _
    simp only [chart_weight]
    rw [hSplit ((A).projection (i a) z)]
    ring
  have hGlobal : (∫ p, E p ∂Q.mu) = (∫ p, P p ∂Q.mu) - (∫ p, N p ∂Q.mu) := by
    rw [← integral_sub hiP hiN]
    exact integral_congr_ae (Eventually.of_forall hSplit)
  change (∑ a : (I), ∫ z in (A).domain (i a), (Ψ) E a z) = _
  calc
    _ = ∑ a : (I), ((∫ z in (A).domain (i a), (Ψ) P a z) -
                    (∫ z in (A).domain (i a), (Ψ) N a z)) :=
      Finset.sum_congr rfl (fun a _ => hLocal a)
    _ = (∑ a : (I), ∫ z in (A).domain (i a), (Ψ) P a z) -
          (∑ a : (I), ∫ z in (A).domain (i a), (Ψ) N a z) :=
      Finset.sum_sub_distrib _ _
    _ = _ := by
      rw [show (∑ a : (I), ∫ z in (A).domain (i a), (Ψ) P a z) = (∫ p, P p ∂Q.mu)
          from chart_balance x d n S anchor hn Q P hcP hP hiP,
        show (∑ a : (I), ∫ z in (A).domain (i a), (Ψ) N a z) = (∫ p, N p ∂Q.mu)
          from chart_balance x d n S anchor hn Q N hcN hN hiN,
        ← hGlobal]

#print axioms chart_continuous
#print axioms chart_signed

end Knot036.Chart
end
