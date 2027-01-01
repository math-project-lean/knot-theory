import KnotHolonomy.ContractRevision20261020.NativeRestrictedPatchSobolev

/-! The actual ordinary chart gives a neighborhood Sobolev estimate inside
any specified open set. All support choices and constants precede the
tensor, and both right-hand terms use the SAME original restricted measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
local instance nativeOrdinaryPatchMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeOrdinaryPatchBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeAdjointTensor_L4_neighborhood_within
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (W : Set (ASDGeometry.Complement G)),
      IsOpen W → q ∈ W →
      ∃ V : Set (ASDGeometry.Complement G), IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧
        ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (ha : SmoothTensor ASDAdjoint.AdjointModel a),
          AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
          AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
          eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 4 (μ.restrict V) ≤
            L * (eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 (μ.restrict W) +
              eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
                (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 (μ.restrict W)) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p W hW hqW
  let e := extChartAt (𝓡 4) q
  let U := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q ∩
    e.symm ⁻¹' W
  have hU : IsOpen U :=
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => hz.1)).isOpen_inter_preimage
      (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q) hW
  have hqe : e.symm (e q) = q := e.left_inv (mem_extChartAt_source q)
  have hcenter : e q ∈ U := by
    refine ⟨⟨mem_extChartAt_target q, ?_⟩, ?_⟩
    · change e.symm (e q) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet
      rw [hqe]
      exact mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
    · change e.symm (e q) ∈ W
      rw [hqe]
      exact hqW
  obtain ⟨C,hC,hqC,hCU⟩ := exists_compact_subset hU hcenter
  obtain ⟨D,hD,hDU,L,hL,hbound⟩ := nativeAdjointTensor_L4_compact_within
    G g μ E J b hμ A hA q p C U hC hU hCU (fun _ hz => hz.1)
  let V := e.source ∩ e ⁻¹' interior C
  have hV : IsOpen V := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqV : q ∈ V := ⟨mem_extChartAt_source q,hqC⟩
  have hVC : V ⊆ e.symm '' C := by
    intro x hx
    exact ⟨e x,interior_subset hx.2,e.left_inv hx.1⟩
  have hCW : e.symm '' C ⊆ W := by
    rintro x ⟨z,hz,rfl⟩
    exact (hCU hz).2
  have hDW : e.symm '' D ⊆ W := by
    rintro x ⟨z,hz,rfl⟩
    exact (hDU hz).2
  refine ⟨V,hV,hqV,hVC.trans hCW,L,hL,?_⟩
  intro a ha hwa hwd
  calc
    _ ≤ eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 4
        (μ.restrict (e.symm '' C)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hVC)
    _ ≤ L * (eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2
        (μ.restrict (e.symm '' D)) + eLpNorm
          (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
              (μ.restrict (e.symm '' D))) := hbound a ha hwa hwd
    _ ≤ _ := mul_le_mul_right (add_le_add
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hDW))
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hDW))) L

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
