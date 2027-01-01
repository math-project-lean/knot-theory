import KnotHolonomy.ContractRevision20261020.NativeWeightedLocalSobolev
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorSubtraction

/-! The actual compact L4 estimate in the literal original weightedJet
coordinates, and its uniform difference estimate for the original core. -/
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
local instance nativeLocalSobolevJetsMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeLocalSobolevJetsBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeWeightedJet_zero_L4_compact_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
        SmoothTensor ASDAdjoint.AdjointModel a →
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0) 2 μ →
        MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 1) 2 μ →
        eLpNorm (fun z => weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0
          ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) ≤
        L * (eLpNorm (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0) 2 μ +
          eLpNorm (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 1) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hCU
  obtain ⟨L,hL,hbound⟩ := nativeAdjointWeightedTensor_L4_compact_bound G g μ E J basis hμ
    A hA q p C hC hCU
  refine ⟨L,hL,?_⟩
  intro a ha hw0 hw1
  have h0 : weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) a =
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0 :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA a ha (fun _ => 1) 0
  have h1 : weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha) =
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 1 :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel basis g A hA a ha (fun _ => 1) 1
  have hw0' : MemLp (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) a) 2 μ := by
    rw [h0]
    exact hw0
  have hw1' : MemLp (weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ := by
    rw [h1]
    exact hw1
  simpa only [h0,h1] using hbound a ha hw0' hw1'

/-- The SAME compact constant controls every pair of actual smooth core
tensors. All quantities are literal original jet differences. -/
theorem nativeWeightedJet_zero_L4_compact_difference_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a b : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
        SmoothTensor ASDAdjoint.AdjointModel a → SmoothTensor ASDAdjoint.AdjointModel b →
        (∀ t ∈ ({0,1} : Finset ℕ),
          MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a t) 2 μ ∧
          MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) b t) 2 μ) →
        eLpNorm (fun z =>
          (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0 -
            weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) b 0)
              ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) ≤
        L * (eLpNorm (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 0 -
            weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) b 0) 2 μ +
          eLpNorm (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a 1 -
            weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) b 1) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hCU
  obtain ⟨L,hL,hbound⟩ := nativeWeightedJet_zero_L4_compact_bound G g μ E J basis hμ
    A hA q p C hC hCU
  refine ⟨L,hL,?_⟩
  intro a b ha hb hmem
  let diff : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p := fun x => a x - b x
  have hd : SmoothTensor ASDAdjoint.AdjointModel diff := smoothTensor_sub ASDAdjoint.AdjointModel a b ha hb
  have heq (t : ℕ) : weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) diff t =
      weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) a t -
        weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) b t :=
    weightedJet_sub_of_smoothTensor ASDAdjoint.AdjointModel g A basis (fun _ => 1) hA a b ha hb t
  have hm (t : ℕ) (ht : t ∈ ({0,1} : Finset ℕ)) :
      MemLp (weightedJet ASDAdjoint.AdjointModel g A basis (fun _ => 1) diff t) 2 μ := by
    rw [heq t]
    exact (hmem t ht).1.sub (hmem t ht).2
  simpa only [heq] using hbound diff hd (hm 0 (by simp)) (hm 1 (by simp))

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
