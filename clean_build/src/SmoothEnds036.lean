import PhysicalControls
import MassPair036
import MassStrip036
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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : ℝ → BaseWeight D.atlas)
  {J : Type*} [AddCommGroup J] [Module ℝ J] [FiniteDimensional ℝ J]
  (C : J →ₗ[ℝ] D.TargetCore)
local notation "P" t:arg => weighted D B w t
local notation "Wt" t:arg => weakTest D B w t

def Observed (a : OneRaw D) (r : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, IntegralValue D
    (fun j z => strip D w r n (D.atlas.projection j z) ^ 2 * oneSq D a j z) (F n ^ 2)

def primSmooth : Prop :=
  ∃ r : ℝ, ∀ (a : OneRaw D) (u : J), matchesOne D a →
    (∀ j z, z ∈ U j → outputAt D j (a j) z = targetField D (C u) j z) →
    ∀ F : ℕ → ℝ, Observed D w a r F →
      slowBound F ∧ ((∀ n, F n ^ 2 ≤ F 0 ^ 2) → (∀ j z, z ∈ U j → a j z = 0) ∧ u = 0)

def pairsZero (b : TwoRaw D) (t : D.TargetCore) :=
  IntegralValue D (twoPair D b (targetField D t)) 0

def dualSmooth : Prop :=
  ∀ t, 0 < t → ∀ b : TwoRaw D, matchesTwo D b →
    (∃ c, IntegralValue D (twoSq D (weightedT D (w t) b)) c) →
    (∀ s, pairsZero D b (plain D B s)) → (∀ u, pairsZero D b (C u)) →
    ∀ j z, z ∈ U j → b j z = 0

def testSmooth (L : Type*) [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L] : Prop :=
  ∃ C : L →ₗ[ℝ] D.TargetCore, primSmooth D w C ∧ dualSmooth D B w C

theorem dense_sequence {I X : Type*} [MetricSpace X] (v : I → X)
    (hd : DenseRange v) (x : X) :
    ∃ a : ℕ → I, Tendsto (fun k => v (a k)) atTop (𝓝 x) := by
  obtain ⟨a,ha,hx⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose b hb using fun k => (show ∃ i, v i = a k from ha k)
  exact ⟨b,hx.congr (fun k => (hb k).symm)⟩

theorem primal_smooth [SigmaCompactSpace D.Base] (h : capLaws D) (hp : primSmooth D w C) :
    primal D B w C := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨r,?_⟩
  intro t ht x u hx F hF
  obtain ⟨s,hs⟩ := dense_sequence (P t).src (P t).source_dense x
  obtain ⟨a,ha,hw,hq⟩ := global_one D B (w t) h x (C u) hx s hs
  have ho : Observed D w a r (fun n => ‖F n‖) := by
    intro n
    exact window_read D h.2.1 _ a ha hw (strip D w r n)
      (strip_smooth D w r n) (fun _ => curtain.nonneg) (F n) (hF s hs n)
  obtain ⟨hl,hk⟩ := hr a u ha hq _ ho
  refine ⟨hl,fun hm => ?_⟩
  obtain ⟨h0,rfl⟩ := hk (fun n => pow_le_pow_left₀ (norm_nonneg _) (hm n) 2)
  have hc (j) : ContinuousOn (weightedS D (w t) a j) (U j) :=
    (((w t).smooth j).continuousOn.inv₀ (fun z _ => ((w t).pos _).ne')).smul
      (ha.1 j).continuousOn
  have hm' := one_integral (replaceWeight D (w t)) h.2.1 s ((P t).J x)
    ((P t).J.continuous.continuousAt.tendsto.comp hs) _ hc (wS_read D (w t) s a hw)
  have hj : (P t).J x = 0 := by
    apply piece_zero (replaceWeight D (w t)) _ hm'
    intro j z hz
    change ‖sFrame D j z (((w t).val (D.atlas.projection j z))⁻¹ • a j z)‖^2 = _
    rw [h0 j z hz,smul_zero,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hd : (P t).D x = 0 := by rw [hx,map_zero,map_zero]
  have hh := (P t).control x
  rw [hj,hd,norm_zero,norm_zero,add_zero] at hh
  exact ⟨norm_le_zero_iff.mp hh,rfl⟩

theorem dual_smooth [SigmaCompactSpace D.Base] (h : capLaws D)
    (hd : dualSmooth D B w C) : dual D B w C := by
  intro t ht y hy hu
  obtain ⟨s,hs⟩ := dense_sequence (P t).tgt (P t).target_dense y
  obtain ⟨b,hb,hw⟩ := global_two D B (w t) h y hy s hs
  have hc (j) : ContinuousOn (weightedT D (w t) b j) (U j) :=
    (((w t).smooth j).smul (hb.1 j)).continuousOn
  have hm := two_integral (replaceWeight D (w t)) h s y hs _ hc
    (wT_read D (w t) s b hw)
  have hp (q : D.TargetCore) (hq : inner ℝ y ((Wt t) q) = 0) : pairsZero D b q := by
    have he : IntegralValue D (twoPair D b (targetField D q)) (inner ℝ y ((Wt t) q)) :=
      dual_read_integral D B (w t) h s y hs b hb hw q
    rw [hq] at he
    exact he
  have h0 := hd t ht b hb ⟨_,hm⟩ (fun a => hp _ (hy a)) (fun u => hp _ (hu u))
  apply piece_zero (replaceWeight D (w t)) _ hm
  intro j z hz
  change ‖tFrame D j z (((w t).val (D.atlas.projection j z)) • b j z)‖^2 = _
  rw [h0 j z hz,smul_zero,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem smooth_suffices [SigmaCompactSpace D.Base] (h : capLaws D) (hh : testSmooth D B w J) :
    testEnd D B w J := by
  obtain ⟨C,hp,hd⟩ := hh
  exact ⟨C,primal_smooth D B w C h hp,dual_smooth D B w C h hd⟩

#print axioms Observed
#print axioms primSmooth
#print axioms pairsZero
#print axioms dualSmooth
#print axioms testSmooth
#print axioms dense_sequence
#print axioms primal_smooth
#print axioms dual_smooth
#print axioms smooth_suffices
end Knot036.Tail
end
