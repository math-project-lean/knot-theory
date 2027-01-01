import KnotHolonomy.ContractRevision20261020.NativeWeightedLocalSobolevJets
import KnotHolonomy.ContractRevision20261020.NativeCoreJetConvergence
import KnotHolonomy.ContractRevision20261020.NativeChartLpConvergence
import KnotHolonomy.ContractRevision20261020.NativeLpCauchyLimit

/-! Compact L4 convergence of the SAME actual original smooth core sequence
to the zeroth coordinate of its SAME original limiting full jet. Its original
first jet supplies the difference estimate. No independent L4 limit is chosen. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeCoreLocalL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeCoreLocalL4Borel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeCore_zero_L4_compact_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (p k : ℕ), 0 < k →
      ∀ (sequence : ℕ → SmoothFiniteNormCore ASDAdjoint.AdjointModel g A basis μ (fun _ => 1) p k)
        (u : JetL2 (n := 4) (r := r) μ p k),
      Tendsto (fun N => jetLpMap ASDAdjoint.AdjointModel g A basis μ (fun _ => 1) p k
        (sequence N)) atTop (𝓝 u) →
      ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm (fun z =>
        (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val 0 -
          (u ⟨0, Nat.zero_lt_succ k⟩ : ASDGeometry.Complement G → _)) ((extChartAt (𝓡 4) q).symm z))
        4 (volume.restrict C)) atTop (𝓝 0) ∧
      MemLp (fun z => u ⟨0, Nat.zero_lt_succ k⟩ ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA p k hk sequence u hconv q C hC hCU
  let f0 := fun N => weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val 0
  let f1 := fun N => weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val 1
  let a0 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) p 0 := u ⟨0, Nat.zero_lt_succ k⟩
  let a1 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) p 1 :=
    u ⟨1, Nat.succ_lt_succ hk⟩
  have hm0 (N : ℕ) : MemLp (f0 N) 2 μ := (sequence N).property.2 ⟨0, Nat.zero_lt_succ k⟩
  have hm1 (N : ℕ) : MemLp (f1 N) 2 μ :=
    (sequence N).property.2 ⟨1, Nat.succ_lt_succ hk⟩
  have ha0 : MemLp a0 2 μ := Lp.memLp (u ⟨0, Nat.zero_lt_succ k⟩)
  have h0 : Tendsto (fun N => eLpNorm (f0 N - a0) 2 μ) atTop (𝓝 0) := by
    simpa only [nativeJetClassTensorFamily_weighted] using
      nativeCoreJet_weightedJet_tendsto ASDAdjoint.AdjointModel g A basis μ p k sequence u hconv ⟨0, Nat.zero_lt_succ k⟩
  have h1 : Tendsto (fun N => eLpNorm (f1 N - a1) 2 μ) atTop (𝓝 0) := by
    simpa only [nativeJetClassTensorFamily_weighted] using
      nativeCoreJet_weightedJet_tendsto ASDAdjoint.AdjointModel g A basis μ p k sequence u hconv
        ⟨1, Nat.succ_lt_succ hk⟩
  let error := fun N => eLpNorm (f0 N - a0) 2 μ + eLpNorm (f1 N - a1) 2 μ
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa only [add_zero] using h0.add h1
  obtain ⟨L, hL, hpair⟩ := nativeWeightedJet_zero_L4_compact_difference_bound
    G g μ E J basis hμ A hA q p C hC hCU
  obtain ⟨L0, hL0, hsingle⟩ := nativeWeightedJet_zero_L4_compact_bound
    G g μ E J basis hμ A hA q p C hC hCU
  let f := fun N z => f0 N ((extChartAt (𝓡 4) q).symm z)
  let a := fun z => a0 ((extChartAt (𝓡 4) q).symm z)
  have hmf (N : ℕ) : MemLp (f N) 4 (volume.restrict C) :=
    (hsingle (sequence N).val (sequence N).property.1 (hm0 N) (hm1 N)).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL0) (ENNReal.add_lt_top.mpr ⟨hm0 N, hm1 N⟩))
  have hmeasure : TendstoInMeasure (volume.restrict C) f atTop a :=
    actualCompactChart_pullback_tendstoInMeasure G g μ hμ q C hC
      (fun z hz => (hCU hz).1) f0 a0 (fun N => (hm0 N).aestronglyMeasurable)
      ha0.aestronglyMeasurable h0
  have hbound (N M : ℕ) : eLpNorm (f N - f M) 4 (volume.restrict C) ≤
      L * (error N + error M) := by
    have hp0 : eLpNorm (f0 N - f0 M) 2 μ ≤
        eLpNorm (f0 N - a0) 2 μ + eLpNorm (f0 M - a0) 2 μ := by
      have heq : f0 N - f0 M = (f0 N - a0) - (f0 M - a0) := by abel
      rw [heq]
      exact eLpNorm_sub_le (f := f0 N - a0) (g := f0 M - a0) (by norm_num)
    have hp1 : eLpNorm (f1 N - f1 M) 2 μ ≤
        eLpNorm (f1 N - a1) 2 μ + eLpNorm (f1 M - a1) 2 μ := by
      have heq : f1 N - f1 M = (f1 N - a1) - (f1 M - a1) := by abel
      rw [heq]
      exact eLpNorm_sub_le (f := f1 N - a1) (g := f1 M - a1) (by norm_num)
    have hmem (t : ℕ) (ht : t ∈ ({0,1} : Finset ℕ)) :
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val t) 2 μ ∧
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence M).val t) 2 μ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨hm0 N, hm0 M⟩
      · exact ⟨hm1 N, hm1 M⟩
    exact (hpair (sequence N).val (sequence M).val (sequence N).property.1
      (sequence M).property.1 hmem).trans (mul_le_mul_right
        ((add_le_add hp0 hp1).trans_eq (by simp only [error]; ac_rfl)) L)
  exact ⟨nativeLp_tendsto_of_uniform_error_control (volume.restrict C) 4 f a
      (fun N => (hmf N).aestronglyMeasurable) hmeasure L hL error herror hbound,
    nativeMemLp_of_uniform_error_control (volume.restrict C) 4 (by norm_num)
      f a hmf hmeasure L hL error herror hbound⟩

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
