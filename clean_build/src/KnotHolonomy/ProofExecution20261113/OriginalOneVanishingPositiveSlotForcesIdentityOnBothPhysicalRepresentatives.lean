import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneVanishingPositiveSlotForcesIdentityOnBothPhysicalRepresentatives

universe u

open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

theorem one_vanishing_positive_slot_forces_identity_on_both_physical_representatives :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let End := S.endGeometry;
  letI := End.fiberBundle;
  letI := End.vectorBundle;
  letI := End.smoothBundle;
  let m := S.order;
  let Phys := fun (z : S.Configuration) (Z : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) z Z;
  ∀ (w : S.Gauge) (x y : S.Configuration) (X Y : ASDAdjoint.CovariantTensor E 1),
    Phys x X → Phys y Y →
    ASDWeightedGauge.Intertwines E End S.atlas g μ m J S.reference
      Dref S.nativeEnd (fun _ => 1) w x y →
    ∀ T : ASDWeightedGauge.WeakJets E m,
      ASDWeightedGauge.WeakJetRealization E End g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
      ∀ hm : 0 < m, ∀ᵐ q ∂μ,
        (∀ s : E.Fiber q, w.val.1.map q s = s) →
        (Y q = X q ↔ ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s = 0) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ End
  let _ := End.fiberBundle
  let _ := End.vectorBundle
  let _ := End.smoothBundle
  intro m Phys w x y X Y hX hY hw T hT hm
  obtain ⟨A, B, U, hA, hB, hU, _, hLaw⟩ := hw
  have hSameRead {z : S.Configuration} {C D : ASDAdjoint.CovariantTensor E 1}
      (hC : Phys z C) (hD : Phys z D) : ∀ᵐ q ∂μ, C q = D q := by
    let coord (Z : ASDAdjoint.CovariantTensor E 1) :=
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) Z
    have he : coord C =ᵐ[μ] coord D := hC.trans hD.symm
    filter_upwards [he] with q hq
    apply first_metric_read_injective g ASDDomains.coefficientBasis q
    simpa only [coord, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  have hFirst : ∀ᵐ q ∂μ, U ⟨1, by omega⟩ q = T ⟨1, by omega⟩ q := by
    let i : Fin m := ⟨0, hm⟩
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    filter_upwards [hU.2.2 i, hT.2.2 i] with q hu ht
    have he : CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (U i.succ) q =
      CovariantWeakSobolev.weightedTensor F (V := V) (p := 1) g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (T i.succ) q :=
      hu.trans ht.symm
    change U i.succ q = T i.succ q
    apply first_metric_read_injective g ASDWeightedGauge.endCoefficientBasis q
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using he
  filter_upwards [hSameRead hA hX, hSameRead hB hY, hFirst, hLaw hm] with
    q ha hb ht hl
  intro hid
  have hpoint (v : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (Y q (fun _ => v)) s =
        ASDAdjoint.AdjointFiber.toEnd _ (X q (fun _ => v)) s := by
    have he := hl v s
    rw [ha, hb, ht, hid, hid] at he
    exact he
  constructor
  · intro he v s
    have hr := hpoint v s
    rw [he] at hr
    exact add_right_cancel (hr.trans (zero_add _).symm)
  · intro hz
    apply ContinuousMultilinearMap.ext
    intro vs
    have hv : (fun _ : Fin 1 => vs 0) = vs := by
      funext j
      fin_cases j
      rfl
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    have hr := hpoint (vs 0) s
    rw [hz, zero_add] at hr
    simpa only [hv, ASDAdjoint.AdjointFiber.toEnd] using hr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let End := S.endGeometry;
  letI := End.fiberBundle;
  letI := End.vectorBundle;
  letI := End.smoothBundle;
  let m := S.order;
  let Phys := fun (z : S.Configuration) (Z : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) z Z;
  ∀ (w : S.Gauge) (x y : S.Configuration) (X Y : ASDAdjoint.CovariantTensor E 1),
    Phys x X → Phys y Y →
    ASDWeightedGauge.Intertwines E End S.atlas g μ m J S.reference
      Dref S.nativeEnd (fun _ => 1) w x y →
    ∀ T : ASDWeightedGauge.WeakJets E m,
      ASDWeightedGauge.WeakJetRealization E End g μ Aref S.nativeEnd m w.val.1 w.val.2 T →
      ∀ hm : 0 < m, ∀ᵐ q ∂μ,
        (∀ s : E.Fiber q, w.val.1.map q s = s) →
        (Y q = X q ↔ ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) s = 0) := one_vanishing_positive_slot_forces_identity_on_both_physical_representatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneVanishingPositiveSlotForcesIdentityOnBothPhysicalRepresentatives
