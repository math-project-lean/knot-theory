import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
universe u

/-- Every higher original native source, through the given literal inclusion,
has exactly the same zeroth and four first physical reads as the given low
completed Pa row.  All higher weak words use the original core closure. -/
theorem same_original_higher_source_has_the_same_low_physical_first_reads :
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
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
        b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
    ∀ (hcolor : Module.finrank ℝ ad = 3) (k : ℕ) (hk : 1 ≤ k)
      (SX1 : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
      (SXk : Submodule ℝ (ASDLinearization.SourceSpace μ k))
      (hSXk : (SXk : Set _) = ASDLinearization.SourceSet E J S.atlas g μ S.reference Dref k)
      (inclusion : SXk →L[ℝ] SX1),
      (∀ x : SXk, (inclusion x).val = actualOriginalJetRestriction S 1 1 k hk x.val) →
    ∀ (J0 : SX1 →L[ℝ] Lp Twelve 2 flat)
      (JD : Fin 4 → SX1 →L[ℝ] Lp Twelve 2 flat),
      (∀ (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref 1) (x : SX1),
        x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 1 b0 →
        (fun z => J0 x z) =ᵐ[flat] fun z => oneReadTwelve hcolor (lit 1 b0.val.val z)) →
      (∀ (x : SX1) (i : Fin 4) (v : V → Twelve),
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
        (∫ z, inner ℝ (JD i x z) (v z) ∂flat) =
          -(∫ z, inner ℝ (J0 x z) (fderiv ℝ v z (d i)) ∂flat)) →
      ∀ x : SXk, ∃ jets : List (Fin 4) → Lp Twelve 2 flat,
        OrderedWeakJets O k jets ∧ jets [] = J0 (inclusion x) ∧
          ∀ i : Fin 4, jets [i] = JD i (inclusion x) := by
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
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber
    lit hcolor k hk SX1 SXk hSXk inclusion hIncl J0 JD hCore0 hWeak0 x
  obtain ⟨Dk,chk,rk,hDk,hchk,hzk,hbk,hck,hwk,hpk⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        1 k SXk hSXk
  let tau := (oneReadTwelve hcolor).toContinuousLinearEquiv.toContinuousLinearMap
  let highRead : SXk →L[ℝ] Lp Twelve 2 flat := (tau.compLpL 2 flat).comp (rk [])
  have hHighCore (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 k)
      (z : SXk) (hz : z.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b0) :
      (fun q => highRead z q) =ᵐ[flat] fun q => tau (lit 1 b0.val.val q) := by
    filter_upwards [tau.coeFn_compLpL (rk [] z),(hck b0 z hz).2 [] (by simp)] with q ht hq
    change (tau.compLpL 2 flat (rk [] z)) q = tau (lit 1 b0.val.val q)
    change (tau.compLpL 2 flat (rk [] z)) q = tau (rk [] z q) at ht
    exact ht.trans (congrArg tau hq)
  have hReads : J0.comp inclusion = highRead :=
    same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
      S 1 1 k hk SX1 SXk hSXk inclusion hIncl flat J0 highRead
      (fun T q => tau (lit 1 T q)) hCore0 hHighCore
  let jets := fun word => tau.compLpL 2 flat (rk word x)
  have hJets : OrderedWeakJets O k jets :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau O k
      (fun word => rk word x) (hwk x)
  have hZero : jets [] = J0 (inclusion x) :=
    (congrArg (fun M => M x) hReads).symm
  let low : List (Fin 4) → Lp Twelve 2 flat := fun word => match word with
    | [] => J0 (inclusion x)
    | i::_ => JD i (inclusion x)
  have hLow : OrderedWeakJets O 1 low := by
    intro word i hi v hv hc hs
    have he : word = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst word
    exact hWeak0 (inclusion x) i v hv hc hs
  have hOne : OrderedWeakJets O 1 jets :=
    same_original_ordered_weak_jets_restrict_in_order O 1 k hk jets hJets
  have hSame := same_original_zero_read_determines_every_available_physical_weak_word
    O hO hCompact 1 jets low hOne hLow hZero
  exact ⟨jets,hJets,hZero,fun i => hSame [i] (by simp)⟩

/-- The original unweighted native representative of the actual rough
connection gives the literal twelve-coordinate H^s coefficient.  The weight
operator consumer supplies this unweighted representative from SOURCE aHigher;
no smoothness of a and no measurable-frame premise are required here. -/
theorem same_original_rough_physical_connection_has_its_literal_twelve_weak_jets :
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
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
        b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
    ∀ (hcolor : Module.finrank ℝ ad = 3) (s : ℕ)
      (aOrdinary : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (a : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
        (fun _ => 1) aOrdinary a →
      ∃ jets : List (Fin 4) → Lp Twelve 2 flat,
        OrderedWeakJets O s jets ∧
          ((fun z => jets [] z) =ᵐ[flat] fun z => oneReadTwelve hcolor (lit 1 a z)) := by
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
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber
    lit hcolor s aOrdinary a ha
  obtain ⟨D,hD,read,hZero,hNorm,hWeak,hPhys⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets.same_original_unweighted_physical_tensor_has_its_actual_ordinary_ordered_weak_jets
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        1 s aOrdinary a ha
  let tau := (oneReadTwelve hcolor).toContinuousLinearEquiv.toContinuousLinearMap
  let jets := fun word => tau.compLpL 2 flat (read word)
  have hAEFlat : ∀ᵐ z ∂flat, z ∈ O := ae_restrict_mem hO.measurableSet
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  let rhoLocal := O.piecewise ρ (fun _ => 0)
  have hRhoLocal : Measurable rhoLocal :=
    measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hRhoEq : (fun z => ENNReal.ofReal (rhoLocal z)) =ᵐ[flat]
      fun z => ENNReal.ofReal (ρ z) := hAEFlat.mono fun z hz =>
    congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hz)
  have hRhoAE : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) flat :=
    (hRhoLocal.ennreal_ofReal.aemeasurable).congr hRhoEq
  have hFlatAC : flat ≪ phys := withDensity_absolutelyContinuous' hRhoAE
    (hAEFlat.mono fun z hz => (ENNReal.ofReal_pos.mpr (hρpos z (hOU hz))).ne')
  refine ⟨jets,same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    tau O s read hWeak,?_⟩
  filter_upwards [tau.coeFn_compLpL (read []),hFlatAC.ae_le hZero] with z ht hz
  change (tau.compLpL 2 flat (read [])) z = tau (lit 1 a z)
  change (tau.compLpL 2 flat (read [])) z = tau (read [] z) at ht
  exact ht.trans (congrArg tau hz)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
