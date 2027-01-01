import KnotHolonomy.ContractRevision20261020.NativeCoreLocalL4Convergence

/-! Local L4 convergence for a sequence of actual smooth tensors whose SAME
literal zero and first jets converge in original L2. This form also applies
to each higher native tensor in one original core sequence. -/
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
local instance nativeSmoothSequenceL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeSmoothSequenceL4Borel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeSmoothSequence_zero_L4_compact_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (p : ℕ) (aSeq : ℕ → Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      (∀ N, SmoothTensor ASDAdjoint.AdjointModel (aSeq N)) →
      ∀ (a0 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) p 0)
        (a1 : ASDGeometry.Complement G → JetValue (n := 4) (r := r) p 1),
      (∀ N, MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 0) 2 μ) →
      (∀ N, MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 1) 2 μ) →
      MemLp a0 2 μ →
      Tendsto (fun N => eLpNorm
        (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 0 - a0) 2 μ)
        atTop (𝓝 0) →
      Tendsto (fun N => eLpNorm
        (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 1 - a1) 2 μ)
        atTop (𝓝 0) →
      ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm (fun z =>
        (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 0 - a0)
          ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C)) atTop (𝓝 0) ∧
      MemLp (fun z => a0 ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA p aSeq hSmooth a0 a1 hm0 hm1 ha0 h0 h1 q C hC hCU
  let f0 := fun N => weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 0
  let f1 := fun N => weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) 1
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
    (hsingle (aSeq N) (hSmooth N) (hm0 N) (hm1 N)).trans_lt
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
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq N) t) 2 μ ∧
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) (aSeq M) t) 2 μ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨hm0 N, hm0 M⟩
      · exact ⟨hm1 N, hm1 M⟩
    exact (hpair (aSeq N) (aSeq M) (hSmooth N)
      (hSmooth M) hmem).trans (mul_le_mul_right
        ((add_le_add hp0 hp1).trans_eq (by simp only [error]; ac_rfl)) L)
  exact ⟨nativeLp_tendsto_of_uniform_error_control (volume.restrict C) 4 f a
      (fun N => (hmf N).aestronglyMeasurable) hmeasure L hL error herror hbound,
    nativeMemLp_of_uniform_error_control (volume.restrict C) 4 (by norm_num)
      f a hmf hmeasure L hL error herror hbound⟩


end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
