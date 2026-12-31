import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
universe u

/-- The same original unweighted physical representative, including a rough
connection tensor, has the literal all-order ordinary coordinate weak jets.
The actual native read and the actual chart measure are retained. -/
theorem same_original_unweighted_physical_tensor_has_its_actual_ordinary_ordered_weak_jets :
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
  S.GeometryConditions →
  let Aref := S.reference.val.val;
  let vol := (volume : Measure (Model 4));
  let V := Model 4;
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := AdjointTensorChartReadout.chartDomain E J a₀;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ΩO := c.source ∩ c ⁻¹' (coord '' O);
    let flat := vol.restrict O;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    Uhat ⊆ coord ⁻¹' U →
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
    Measure.map qMap phys = μ.restrict ΩO →
    let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    ∀ (p k : ℕ),
      let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0;
      let I := TensorHSReadout.Index 4 (Module.finrank ℝ ad) p;
      let F := EuclideanSpace ℝ I;
      let Tensor := ASDAdjoint.CovariantTensor E p;
      let Jet := ASDDomains.JetSpace μ p k;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
          ad g q ASDDomains.coefficientBasis (T q);
      let literal := fun (T : Tensor) (x : V) =>
        (WithLp.toLp 2 (fun i : I => b.repr
          (fiber x (T (qMap x) (fun j => dir x (i.1 j)))) i.2) : F);
      let δ := fun (i : Fin 4) (f : V → F) (x : V) => fderiv ℝ f x (d i);
      let iter := fun (word : List (Fin 4)) (f : V → F) => word.foldr δ f;
      ∀ (a : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k) (T : Tensor),
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) a T →
        ∃ D > 0, ∃ read : List (Fin 4) → Lp F 2 flat,
          ((fun z => read [] z) =ᵐ[phys] literal T) ∧
          (∀ word, word.length ≤ k → ‖read word‖ ^ 2 ≤
            D * ∑ j : Fin (k+1), ∫ q in ΩO, ‖a.val.ofLp j q‖ ^ 2 ∂μ) ∧
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
            ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
              (∫ z : V, inner ℝ (read (i :: word) z) (v z) ∂flat) =
                -(∫ z : V, inner ℝ (read word z) (δ i v z) ∂flat)) ∧
          ∀ word, word.length ≤ k →
            ∃ f : Lp F 2 phys, (fun z : V => f z) =ᵐ[phys] fun z => read word z := by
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
  intro E J g Dref μ ad hGeom
  intro Aref vol V b d hWeight hWeightPos a₀ L Uhat O c coord qMap U jac ρ ΩO flat phys
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber p k Z I F Tensor Jet Native Core native0 literal δ iter a T hPhys
  let X := originalNativeSobolevSubmodule S p k
  have hX : (X : Set Jet) = Native :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let x : X := ⟨a.val,by
    change a.val ∈ (X : Set Jet)
    rw [hX]
    exact a.property⟩
  obtain ⟨D,change₀,read,hD,hChange,hZero,hBound,hCore,hWeak,hPhysical⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub
        hρ hρpos hMeasured p k X hX
  have hNative : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 T :=
    same_original_unweighted_physical_realization_has_its_actual_zero_read S p k a T hPhys
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hTarget (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hChartSub hz).1
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn hTarget
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ z ∂phys, z ∈ O := hPhysAC.ae_le (ae_restrict_mem hO.measurableSet)
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal, (Measure.map_congr hqEq).trans hMeasured⟩
  have hqQMP : Measure.QuasiMeasurePreserving qLocal phys μ :=
    ⟨hqLocal, hqMP.map_eq ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  have hLiteral : (fun z => read [] x z) =ᵐ[phys] literal T := by
    filter_upwards [hZero x,hqQMP.ae hNative,hqEq,hAEPhys] with z hz hn hq ho
    change x.val.ofLp 0 (qLocal z) = native0 T (qLocal z) at hn
    rw [hq] at hn
    exact hz.trans ((congrArg (change₀ z) hn).trans (hChange z ho T))
  exact ⟨D,hD,fun word => read word x,hLiteral,(fun word hw => hBound word hw x),hWeak x,hPhysical x⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
