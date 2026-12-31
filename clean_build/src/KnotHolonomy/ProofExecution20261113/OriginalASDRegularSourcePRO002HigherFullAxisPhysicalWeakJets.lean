import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
universe u

/-- An original unweighted native representative of any tensor, including the
actual rough connection, has all its existing ordered weak jets on the actual
full-axis cover. The literal zero read is identified in the same original
physical cover measure. No smooth off-axis representative or frame
measurability premise is introduced. -/
theorem same_original_unweighted_physical_tensor_has_its_actual_full_axis_ordered_weak_jets :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions → 0 < ν →
  let Aref := S.reference.val.val;
  ∀ (s : Completion.Surface disk),
    let chart := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν chart.chart;
    let Off := ASDAdjoint.OffAxisSource ν chart.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν chart.chart z;
    let ρ := OriginalASDDataToCoulombQuotient.originalConeVolumeDensity ν
      (S.metricData.surfaceMetrics s);
    let bF := stdOrthonormalBasis ℝ ad;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (q0 : P) (p k : ℕ) (W : Set V),
      let ec := OriginalASDDataToCoulombQuotient.originalComplementAdaptedChart G chart.chart q0;
      let F := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ad) p);
      let flat := (volume : Measure V).restrict W;
      let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
      let mZ := (((volume : Measure V).comap (Subtype.val : Off → V)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
      let native0 := fun (T : ASDAdjoint.CovariantTensor E p) (q : P) =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T q);
      let pulled := fun (T : ASDAdjoint.CovariantTensor E p) (z : Off) =>
        (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
          bF.repr (chart.fiberIsometry z (T (pc z)
            (fun j => ASDAdjoint.coverTangent ν chart.chart z (dir (i.1 j))))) i.2) : F);
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      (∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target) →
      ∃ D > (0 : ℝ),
        ∀ (a : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k)
          (T : ASDAdjoint.CovariantTensor E p),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) a T →
          ∃ read : List (Fin 4) → Lp F 2 flat,
            OrderedWeakJets W k read ∧
            (∀ word, word.length ≤ k → ‖read word‖ ≤ D * ‖a.val‖) ∧
            ((fun z : Off => read [] z.val) =ᵐ[mZ] pulled T) ∧
            (∀ word, word.length ≤ k → ∃ f : Lp F 2 phys,
              (fun z => f z) =ᵐ[phys] fun z => read word z) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad hGeom hν
  intro Aref s chart V U Off pc ρ bF dir q0 p k W ec F flat phys mZ native0 pulled
    hW hCompact hWU hTarget
  let X := originalNativeSobolevSubmodule S p k
  have hX : (X : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  obtain ⟨D,hD,read,hBound,hCore,hWeak,hZero,hPhysical⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q0 p k W hW hCompact hWU hTarget X hX
  refine ⟨D,hD,?_⟩
  intro a T hPhys
  let x : X := ⟨a.val,by
    change a.val ∈ (X : Set (ASDDomains.JetSpace μ p k))
    rw [hX]
    exact a.property⟩
  have hNative : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 T :=
    same_original_unweighted_physical_realization_has_its_actual_zero_read S p k a T hPhys
  refine ⟨fun word => read word x,hWeak x,?_,hZero x T hNative.symm,?_⟩
  · intro word hw
    exact hBound word hw x
  · intro word hw
    exact hPhysical x word hw

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
