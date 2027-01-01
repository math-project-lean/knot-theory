import KnotHolonomy.ContractRevision20261020.NativeSmoothSequenceLocalL4

/-! Every native jet with one remaining original derivative converges in
local L4 to its SAME canonical jet. This uses only adjacent coordinates of
one original full core sequence, respecting the original derivative budget. -/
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
local instance nativeCoreHigherL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeCoreHigherL4Borel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeCoreJet_L4_compact_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (p k : ℕ)
        (sequence : ℕ → SmoothFiniteNormCore ASDAdjoint.AdjointModel g A basis μ (fun _ => 1) p k)
        (u : JetL2 (n := 4) (r := r) μ p k),
      Tendsto (fun N => jetLpMap ASDAdjoint.AdjointModel g A basis μ (fun _ => 1) p k
        (sequence N)) atTop (𝓝 u) →
      ∀ (j : ℕ) (hj : j < k) (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm (fun z =>
        (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val j -
          weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
            (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
              g basis μ p k u ⟨j, Nat.lt_succ_of_lt hj⟩))
            ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C)) atTop (𝓝 0) ∧
      MemLp (fun z => weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
        (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
          g basis μ p k u ⟨j, Nat.lt_succ_of_lt hj⟩) ((extChartAt (𝓡 4) q).symm z))
        4 (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA p k sequence u hconv j hj q C hC hCU
  let ja : Fin (k+1) := ⟨j,Nat.lt_succ_of_lt hj⟩
  let jb : Fin (k+1) := ⟨j+1,Nat.succ_lt_succ hj⟩
  let T (N : ℕ) := nativeSmoothTensorJet ASDAdjoint.AdjointModel basis g A hA
    (sequence N).val (sequence N).property.1 j
  let a0 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) (tensorRank p j) 0 :=
    weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
    (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g basis μ p k u ja)
  let a1 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) (tensorRank p j) 1 :=
    weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
    (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g basis μ p k u jb)
  have hzero (N : ℕ) :
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 0 =
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val j := by
    calc
      _ = weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) (T N).val :=
        (nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA
          (T N).val (T N).property (fun _ => 1) 0).symm
      _ = _ := nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA
        (sequence N).val (sequence N).property.1 (fun _ => 1) j
  have hone (N : ℕ) :
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 1 =
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (sequence N).val (j+1) := by
    calc
      _ = weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel basis g A hA
            (sequence N).val (sequence N).property.1 (j+1)).val :=
        (nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA
          (T N).val (T N).property (fun _ => 1) 1).symm
      _ = _ := nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA
        (sequence N).val (sequence N).property.1 (fun _ => 1) (j+1)
  have hm0 (N : ℕ) : MemLp
      (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 0) 2 μ := by
    rw [hzero]
    exact (sequence N).property.2 ja
  have hm1 (N : ℕ) : MemLp
      (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 1) 2 μ := by
    rw [hone]
    exact (sequence N).property.2 jb
  have ha0 : MemLp a0 2 μ := by
    change MemLp (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
      (nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
        g basis μ p k u ja)) 2 μ
    rw [nativeJetClassTensorFamily_weighted]
    exact Lp.memLp (u ja)
  have h0 : Tendsto (fun N => eLpNorm
      (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 0 - a0) 2 μ)
      atTop (𝓝 0) := by
    simpa only [hzero] using nativeCoreJet_weightedJet_tendsto
      ASDAdjoint.AdjointModel g A basis μ p k sequence u hconv ja
  have h1 : Tendsto (fun N => eLpNorm
      (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (T N).val 1 - a1) 2 μ)
      atTop (𝓝 0) := by
    simpa only [hone] using nativeCoreJet_weightedJet_tendsto
      ASDAdjoint.AdjointModel g A basis μ p k sequence u hconv jb
  simpa only [hzero] using nativeSmoothSequence_zero_L4_compact_tendsto G g μ E J basis hμ
    A hA (tensorRank p j) (fun N => (T N).val) (fun N => (T N).property)
    a0 a1 hm0 hm1 ha0 h0 h1 q C hC hCU

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
