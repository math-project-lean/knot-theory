import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs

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
open private weak_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
universe u

/-- The original high rank-zero/rank-two native components are read as physical
ordered weak forcing whose zero word is exactly the given low target read.
The low read is identified on the original target core and closure, without
introducing a new higher paired carrier or changing the original restriction. -/
theorem same_original_higher_target_components_have_the_same_low_physical_forcing :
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
    ∀ (hcolor : Module.finrank ℝ ad = 3)
      (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1)
      (Rlow : TY →L[ℝ] Lp Twelve 2 flat),
      (∀ (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
        (b2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 0) (y : TY),
        y.val = WithLp.toLp 2
          (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0,
           ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2) →
        (fun z => Rlow y z) =ᵐ[flat] fun z =>
          scalarReadTwelve hcolor (lit 0 b0.val.val z) +
            twoReadTwelve hcolor (lit 2 b2.val.val z)) →
      ∀ (k : ℕ)
        (f0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k)
        (f2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 k) (y : TY),
        y.val = WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
        ∃ jets : List (Fin 4) → Lp Twelve 2 flat,
          OrderedWeakJets O k jets ∧ jets [] = Rlow y := by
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
    lit hcolor TY hTY Rlow hRlow k f0 f2 y hy
  let Xlo (p : ℕ) := originalNativeSobolevSubmodule S p 0
  let Xhi (p : ℕ) := originalNativeSobolevSubmodule S p k
  have hlo (p : ℕ) := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p 0
  have hhi (p : ℕ) := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let down (p : ℕ) : Xhi p →L[ℝ] Xlo p :=
    ((actualOriginalJetRestriction S p 0 k (Nat.zero_le k)).comp (Xhi p).subtypeL).codRestrict
      (Xlo p) (fun x => by
        change actualOriginalJetRestriction S p 0 k (Nat.zero_le k) x.val ∈ (Xlo p : Set _)
        rw [hlo p]
        apply actual_original_jet_restriction_maps_sobolev_set S p 0 k (Nat.zero_le k)
        rw [←hhi p]
        exact x.property)
  have hdown (p : ℕ) (x : Xhi p) :
      (down p x).val = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) x.val := rfl
  let Y0 : TY →L[ℝ] Xlo 0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict (Xlo 0)
      (fun y => by
        change (WithLp.ofLp y.val).1 ∈ (Xlo 0 : Set _)
        rw [hlo 0]
        apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
        rw [←hTY]
        exact y.property)
  let Y2 : TY →L[ℝ] Xlo 2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict (Xlo 2)
      (fun y => by
        change (WithLp.ofLp y.val).2 ∈ (Xlo 2 : Set _)
        rw [hlo 2]
        apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
        rw [←hTY]
        exact y.property)
  obtain ⟨D00,ch00,r00,hD00,hch00,hz00,hb00,hc00,hw00,hp00⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        0 0 (Xlo 0) (hlo 0)
  obtain ⟨D20,ch20,r20,hD20,hch20,hz20,hb20,hc20,hw20,hp20⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        2 0 (Xlo 2) (hlo 2)
  obtain ⟨D0k,ch0k,r0k,hD0k,hch0k,hz0k,hb0k,hc0k,hw0k,hp0k⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        0 k (Xhi 0) (hhi 0)
  obtain ⟨D2k,ch2k,r2k,hD2k,hch2k,hz2k,hb2k,hc2k,hw2k,hp2k⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        2 k (Xhi 2) (hhi 2)
  let tau0 := scalarReadTwelve hcolor
  let tau2 := twoReadTwelve hcolor
  let Rcanon : TY →L[ℝ] Lp Twelve 2 flat :=
    (tau0.compLpL 2 flat).comp ((r00 []).comp Y0) +
      (tau2.compLpL 2 flat).comp ((r20 []).comp Y2)
  have hRcanonCore (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
      (b2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 0) (y : TY)
      (hy : y.val = WithLp.toLp 2
        (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0,
         ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2)) :
      (fun z => Rcanon y z) =ᵐ[flat] fun z =>
        tau0 (lit 0 b0.val.val z) + tau2 (lit 2 b2.val.val z) := by
    have hy0 : (Y0 y).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0 := by
      change (WithLp.ofLp y.val).1 = _
      rw [hy]
    have hy2 : (Y2 y).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2 := by
      change (WithLp.ofLp y.val).2 = _
      rw [hy]
    have hr0 := (hc00 b0 (Y0 y) hy0).2 [] (by simp)
    have hr2 := (hc20 b2 (Y2 y) hy2).2 [] (by simp)
    filter_upwards [Lp.coeFn_add (tau0.compLpL 2 flat (r00 [] (Y0 y)))
      (tau2.compLpL 2 flat (r20 [] (Y2 y))),
      tau0.coeFn_compLpL (r00 [] (Y0 y)),tau2.coeFn_compLpL (r20 [] (Y2 y)),hr0,hr2]
      with z hadd h0 h2 hr0 hr2
    change (tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _
    change (tau0.compLpL 2 flat (r00 [] (Y0 y))) z = tau0 (r00 [] (Y0 y) z) at h0
    change (tau2.compLpL 2 flat (r20 [] (Y2 y))) z = tau2 (r20 [] (Y2 y) z) at h2
    change (tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _ at hadd
    rw [hadd]
    change (tau0.compLpL 2 flat (r00 [] (Y0 y))) z +
      (tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _
    rw [h0,h2,hr0,hr2]
    rfl
  have hR : Rlow = Rcanon := by
    have h := same_literal_Lp_target_reads_commute_with_the_given_original_target_restriction
      S 1 1 le_rfl TY TY hTY (ContinuousLinearMap.id ℝ TY)
      (fun y => by rfl) flat Rlow Rcanon
      (fun T0 T2 z => tau0 (lit 0 T0 z) + tau2 (lit 2 T2 z)) hRlow hRcanonCore
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun M : TY →L[ℝ] Lp Twelve 2 flat => M z) h
    change Rlow z = Rcanon z at hz
    exact hz
  have hcoh0 : (r00 []).comp (down 0) = r0k [] :=
    same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
      S 0 0 k (Nat.zero_le k) (Xlo 0) (Xhi 0) (hhi 0) (down 0) (hdown 0)
      flat (r00 []) (r0k []) (lit 0)
      (fun b x hx => (hc00 b x hx).2 [] (by simp))
      (fun b x hx => (hc0k b x hx).2 [] (by simp))
  have hcoh2 : (r20 []).comp (down 2) = r2k [] :=
    same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
      S 2 0 k (Nat.zero_le k) (Xlo 2) (Xhi 2) (hhi 2) (down 2) (hdown 2)
      flat (r20 []) (r2k []) (lit 2)
      (fun b x hx => (hc20 b x hx).2 [] (by simp))
      (fun b x hx => (hc2k b x hx).2 [] (by simp))
  let x0 : Xhi 0 := ⟨f0.val,by
    change f0.val ∈ (originalNativeSobolevSubmodule S 0 k : Set _)
    rw [hhi 0]
    exact f0.property⟩
  let x2 : Xhi 2 := ⟨f2.val,by
    change f2.val ∈ (originalNativeSobolevSubmodule S 2 k : Set _)
    rw [hhi 2]
    exact f2.property⟩
  have hy0 : Y0 y = down 0 x0 := by
    apply Subtype.ext
    change (WithLp.ofLp y.val).1 = actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val
    rw [hy]
  have hy2 : Y2 y = down 2 x2 := by
    apply Subtype.ext
    change (WithLp.ofLp y.val).2 = actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val
    rw [hy]
  let jets0 := fun word => tau0.compLpL 2 flat (r0k word x0)
  let jets2 := fun word => tau2.compLpL 2 flat (r2k word x2)
  have hw0 : OrderedWeakJets O k jets0 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau0 O k
      (fun word => r0k word x0) (hw0k x0)
  have hw2 : OrderedWeakJets O k jets2 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau2 O k
      (fun word => r2k word x2) (hw2k x2)
  refine ⟨fun word => jets0 word + jets2 word,weak_add hCompact k hw0 hw2,?_⟩
  rw [hR]
  change tau0.compLpL 2 flat (r0k [] x0) + tau2.compLpL 2 flat (r2k [] x2) =
    tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))
  rw [hy0,hy2]
  have hc0 := congrArg (fun M => M x0) hcoh0
  have hc2 := congrArg (fun M => M x2) hcoh2
  change r00 [] (down 0 x0) = r0k [] x0 at hc0
  change r20 [] (down 2 x2) = r2k [] x2 at hc2
  rw [hc0,hc2]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
