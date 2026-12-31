import KnotHolonomy.ProofExecution20261113.OriginalBothActualCartanColumnsHaveTheirExactAnnihilator
import KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelHasItsActualCompactAxisMember
import KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel
import KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails
import KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualExtendedLineBorel111
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelIsItsActualSingleAxis
universe u
open private constant_zero_of_infinite_tail from KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
open private core_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace



private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

/-- The only limit needed is that of the pair, not of a primitive in the graph norm. -/
private theorem closePair
    {X Y H Z G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : X →L[ℝ] Y) (col : Bool → ℝ →L[ℝ] Y) (axis : Y)
    (ann : L.rangeᗮ ⊓ (ℝ ∙ col false 1)ᗮ ⊓ (ℝ ∙ col true 1)ᗮ = ℝ ∙ axis)
    (read : Y →L[ℝ] Z) (zero : H →L[ℝ] Z) (D : H →L[ℝ] G)
    (T : X → G) (J : Bool → G) (M : G →L[ℝ] G)
    (hpos : ∀ g, inner ℝ g (M g) = 0 → g = 0)
    (hr : ∀ a b, inner ℝ a b = inner ℝ (read a) (read b))
    (hz : ∀ v, zero v ∈ Set.range read)
    (hl : ∀ q v, inner ℝ (read (L q)) (zero v) = inner ℝ (T q) (D v))
    (hc : ∀ e v, inner ℝ (J e) (D v) = inner ℝ (read (col e 1)) (zero v))
    (x : X) (s t : ℝ) (u : Z)
    (heq : L x + col false s + col true t = 0)
    (hpair : (u, M (T x + s • J false + t • J true)) ∈
      closure (Set.range (fun v : H => (zero v, D v)))) :
    ∃ r : ℝ, u = r • read axis := by
  let F := T x + s • J false + t • J true
  have hi : Isometry read := by
    refine isometry_iff_dist_eq.mpr ?_
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    have h := hr (a-b) (a-b)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
  have hzero : ∀ v, inner ℝ F (D v) = 0 := by
    intro v
    have h := congrArg (fun y => inner ℝ (read y) (zero v)) heq
    have hcol (e : Bool) (a : ℝ) : col e a = a • col e 1 := by
      rw [← map_smul,smul_eq_mul,mul_one]
    change inner ℝ (read (L x + col false s + col true t)) (zero v) =
      inner ℝ (read 0) (zero v) at h
    rw [hcol false s,hcol true t,map_zero,inner_zero_left,map_add,map_add,
      map_smul,map_smul,inner_add_left,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,hl,← hc,← hc] at h
    simpa only [F,inner_add_left,real_inner_smul_left] using h
  have hF : F = 0 := by
    apply hpos
    have hcl : IsClosed {p : Z × G | inner ℝ F p.2 = 0} :=
      isClosed_eq (continuous_const.inner continuous_snd) continuous_const
    refine closure_minimal ?_ hcl hpair
    rintro _ ⟨v,rfl⟩
    exact hzero v
  have hmem : u ∈ Set.range read := by
    have hcl : IsClosed {p : Z × G | p.1 ∈ Set.range read} :=
      hi.isClosedEmbedding.isClosed_range.preimage continuous_fst
    refine closure_minimal ?_ hcl hpair
    rintro _ ⟨v,rfl⟩
    exact hz v
  obtain ⟨y,hy⟩ := hmem
  have hin (a : Y) (g : G)
      (hh : ∀ v, inner ℝ (read a) (zero v) = inner ℝ g (D v)) :
      inner ℝ a y = 0 := by
    have hcl : IsClosed {p : Z × G | inner ℝ (read a) p.1 = inner ℝ g p.2} :=
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
    have he : inner ℝ (read a) u = inner ℝ g (M F) := by
      refine closure_minimal ?_ hcl hpair
      rintro _ ⟨v,rfl⟩
      exact hh v
    rw [hr,hy,he,hF,map_zero,inner_zero_right]
  have h₁ : y ∈ L.rangeᗮ := by
    rintro _ ⟨q,rfl⟩
    exact hin (L q) (T q) (hl q)
  have h₂ (e : Bool) : y ∈ (ℝ ∙ col e 1)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [real_inner_comm]
    exact hin _ (J e) (fun v => (hc e v).symm)
  have ha : y ∈ ℝ ∙ axis := by
    rw [← ann]
    exact ⟨⟨h₁,h₂ false⟩,h₂ true⟩
  obtain ⟨r,hr'⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨r,by rw [← hy,← hr',map_smul]⟩

private theorem squareFaithful
    {P G : Type*} [MeasurableSpace P] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (μ : Measure P) (φ : P → ℝ) (hp : ∀ p, 0 < φ p)
    (A M : Lp G 2 μ →L[ℝ] Lp G 2 μ)
    (hA : ∀ z, ∀ᵐ p ∂μ, A z p = φ p • z p)
    (hM : ∀ z, ∀ᵐ p ∂μ, M z p = (φ p * φ p) • z p)
    (z : Lp G 2 μ) (h : inner ℝ z (M z) = 0) : z = 0 := by
  have hnorm : ‖A z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,← h,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA z,hM z] with p ha hm
    rw [ha,hm,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,mul_assoc]
  have h0 : A z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply Lp.ext
  filter_upwards [hA z,Lp.coeFn_zero G 2 μ] with p ha hp0
  rw [h0] at ha
  have he : φ p • z p = 0 := ha.symm.trans hp0
  exact ((smul_eq_zero.mp he).resolve_left (hp p).ne').trans hp0.symm

theorem the_same_actual_extension_has_precisely_the_compact_axis_and_weighted_annihilator :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ (col : Bool → ℝ →L[ℝ] Y) (yJ : Y),
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) ∧
    (∀ᵐ p : P ∂μ, zeroY yJ p = φ p • coef j p) ∧
    ‖yJ‖ ^ 2 = (∫ p : P, φ p ^ 2 ∂μ) ∧ yJ ≠ 0 ∧
    (L.rangeᗮ ⊓ (ℝ ∙ col false 1)ᗮ ⊓ (ℝ ∙ col true 1)ᗮ = ℝ ∙ yJ) ∧
  ∃ (c : Core) (x₀ : X),
    c.val.val = (fun q => (φ q)⁻¹ • ((1 - χ false q - χ true q) • j q)) ∧
    (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → c.val.val q = 0) ∧
    x₀.val = coreJet c ∧
    ∀ (x : X) (s t : ℝ), L x + col false s + col true t = 0 ↔ s = t ∧ x = s • x₀
:= by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  obtain ⟨C,hC,hupper⟩ :=
    OriginalBothActualCartanColumnsHaveTheirExactAnnihilator.the_same_both_actual_cartan_columns_and_low_range_have_precisely_the_weighted_axis
      S₀ ell z₀ hν he ho hu hflat hcollar
  refine ⟨C,hC,?_⟩
  intro S hs hgap G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro c₀ hc₀ L hL
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨col,yJ,hcol,hread,hmass,hne,hline⟩ :=
    hupper S hs hgap hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL
  obtain ⟨c,x₀,hc,hcompact,hx,hmem⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelHasItsActualCompactAxisMember.the_same_two_end_scalar_extension_has_its_actual_compact_axis_member
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom L hL
  have hker :=
    KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel.the_same_scalar_kernel_vanishes_on_the_actual_two_reducible_ends
      S hS hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  refine ⟨col,yJ,hcol,hread,hmass,hne,hline,c,x₀,hc,hcompact,hx,?_⟩
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension))
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p)
  obtain ⟨lower,Dp,Dm,hLower,hd,hr,hg⟩ :=
    OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing.the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  obtain ⟨Gc,hGc,_,hflux⟩ :=
    OriginalCartanTransitionsHaveTheirActualGreenFlux.the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom Dp Dm hr col hcol
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
  obtain ⟨hunit,hpar,profile,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  obtain ⟨U,readTime,p₀,hU,hDisj,hopen,hreg,ht,hm,hrtime,hp,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let r := ASDDomains.coefficientDimension
  let Jt (p k : ℕ) (T : Tensor p) : P → JVal r p k :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T k
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 2)
  have hJet (x : H) (a : Core₁) (hx : x.val = jet₁ a) (i : Fin 2) :
      (fun q : P => originalJetComponent μ F i x q) =ᵐ[μ] Jt 0 i.val a.val.val := by
    rw [originalJetComponent_value]
    change (fun q : P => x.val.ofLp i q) =ᵐ[μ] _
    rw [hx]
    exact (show MemLp (Jt 0 i.val a.val.val) 2 μ from a.val.property.2 i).coeFn_toLp
  have hZero (V : T) (p : P) : Jt 0 0 V p = coef V p := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hzCore (a : Core₁) (z : H) (hz : z.val = jet₁ a) :
      ∀ᵐ p ∂μ, Z0 z p = coef a.val.val p := by
    filter_upwards [hJet z a hz 0] with p h
    exact h.trans (hZero _ _)
  let read : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1)
  have innerY (x y : Y) : inner ℝ x y = inner ℝ (zeroY x) (zeroY y) := by
    change inner ℝ x.val y.val = _
    rw [PiLp.inner_apply]
    exact Fin.sum_univ_one _
  have cy : IsClosed (Y : Set (Jet 0)) := by
    rw [hY]
    exact isClosed_closure
  letI : CompleteSpace Y := cy.completeSpace_coe
  let encH : H ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 1 := Homeomorph.setCongr hH
  obtain ⟨res,_,_,hres,_,_⟩ :=
    original_scalar_sobolev_restriction E J S.atlas g μ Aref Dref hS.volume 0 1 (by decide)
  have hRange (v : H) : Z0 v ∈ Set.range read := by
    have hv : scalarJetRestrict μ (show 0 ≤ 1 by decide) v.val ∈ Y := by
      change scalarJetRestrict μ (show 0 ≤ 1 by decide) v.val ∈ (Y : Set (Jet 0))
      rw [hY]
      change scalarJetRestrict μ (show 0 ≤ 1 by decide) (encH v).val ∈ Native 0
      rw [← hres]
      exact (res (encH v)).property
    exact ⟨⟨_,hv⟩,rfl⟩
  let lift (a : Core₁) : H := ⟨jet₁ a,by
    change jet₁ a ∈ (H : Set (Jet 1))
    rw [hH]
    exact subset_closure (mem_range_self a)⟩
  let down (c : Core) : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan R readTime (fun _ => True) hopen hDisj hreg ht
      (fun e => (hm e).1) (fun e => ⟨p₀ e,(hp e).1⟩) hstr hWeight 1 H hH
  have enter :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  let w := fun p : P => φ p * φ p
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w := hφ.mul hφ
  have hφTop : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hφBound)
  have hwTop : MemLp w ∞ μ := memLp_top_of_bound hw.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by
      change ‖φ p * φ p‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφBound p)).trans (hφBound p))
  let scl : ℝ →L[ℝ] GradF →L[ℝ] GradF :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ GradF)
  let scz : ℝ →L[ℝ] Z →L[ℝ] Z :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Z)
  obtain ⟨M,hM⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ scl w hwTop
  obtain ⟨N,hN⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ scz w hwTop
  obtain ⟨Aφ,hAφ⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ scl φ hφTop
  have hpos := squareFaithful μ φ hPos Aφ M hAφ hM
  have mEq (v : Lp GradF 2 μ) : ∀ᵐ p ∂μ, M v p = (φ p * φ p) • v p := hM v
  have nEq (v : Lp Z 2 μ) : ∀ᵐ p ∂μ, N v p = (φ p * φ p) • v p := hN v
  have coefSmul (f : P → ℝ) (v : T) (p : P) :
      coef (fun q => f q • v q) p = f p • coef v p := map_smul _ _ _
  -- Cut the given high core by the actual end partition. Its difference
  -- from the column profile is supported only in the band [2,3].
  have hord : 4 ≤ S.order := hS.order_admissible
  let a₁ : Core₁ := ⟨⟨c₀.val.val,c₀.val.property.1,
    fun i => c₀.val.property.2 ⟨i.val, by omega⟩⟩,c₀.property⟩
  let ρ₀ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))
  obtain ⟨hρ,_,_,_,hlo,hhi,_,_,_,ρ,_,_,_,_,_,_,heq,_,_,_,hsub,hcut⟩ :=
    OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets.the_actual_end_and_body_square_cutoffs_preserve_all_three_native_sobolev_domains
      S hS hAdj hTan
  obtain ⟨_,_,_,_,_,_,_,_,_,hact⟩ := hcut 1 H hH
  have haxis (e : Bool) : ∃ a : Core₁, a.val.val = (fun p => φ p • (χ e p • j p)) := by
    obtain ⟨aFirst,_,hfirst,_⟩ := (hact a₁ (lift a₁) rfl).1 e
    let η := fun t : ℝ => Real.exp (-(S.delta e) * t) ^ 2 *
      (Real.smoothTransition (t - 2) - ρ₀ t)
    have hη : ContDiff ℝ ∞ η :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).pow 2).mul
        ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub hρ)
    have hsup : tsupport η ⊆ Set.Icc 2 3 := by
      refine closure_minimal ?_ isClosed_Icc
      intro t h
      constructor
      · by_contra! hlt
        have hr₀ : ρ₀ t = 0 := (hlo t hlt.le).1
        exact h (by simp [η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le),hr₀])
      · by_contra! hgt
        have hr₀ : ρ₀ t = 1 := (hhi t hgt.le).1
        exact h (by simp [η,Real.smoothTransition.one_of_one_le (by linarith only [hgt] : 1 ≤ t - 2),hr₀])
    have hcomp : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsup
    have he : tsupport η ⊆ Set.Ioi 1 := fun _ h => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hsup h).1
    obtain ⟨f,hf,hfs,hfx,⟨Kc,hK,hk⟩,hfw,hfo⟩ := profile e η hη hcomp he
    obtain ⟨d,hd'⟩ := enter _ _ hK hk hfw hfo
    refine ⟨core_add E J S.atlas g μ Aref Dref 0 1 aFirst (down d),?_⟩
    funext p
    change aFirst.val.val p + d.val.val p = φ p • (χ e p • j p)
    rw [hfirst,hd']
    change ρ e p.val • c₀.val.val p + (φ p)⁻¹ • (f p • j p) = _
    rw [hc₀]
    have hcorr : f p = φ p ^ 2 * (χ e p - ρ e p.val) := by
      by_cases hpe : p ∈ R e
      · rw [hfx p hpe]
        change η (height p.val) = _
        obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 hpe
        have ez := (ht e _).symm.trans (hrtime e z hz ha)
        change height (ASDGeometry.endPoint S.completion e z hz).val = z.2.val at ez
        have hexp : φ (ASDGeometry.endPoint S.completion e z hz) = Real.exp (-(S.delta e) * z.2.val) :=
          (hW.1.2.2.2 e z ha hz).trans (if_pos trivial)
        have hρ' : ρ e (ASDGeometry.endPoint S.completion e z hz).val = ρ₀ z.2.val := (heq e z).1
        simp only [η,χ,if_pos hpe,ez,hexp,hρ']
      · have hρ' : ρ e p.val = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h
          obtain ⟨z,hz,he'⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp
            (hsub e h)
          exact hpe ⟨z,lt_of_lt_of_le (by norm_num) hz,he'⟩
        have hf' : f p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hpe (hfs h))
        simp only [χ,if_neg hpe,hρ',hf',sub_zero,mul_zero]
    rw [hcorr,smul_smul,smul_smul,smul_smul,← add_smul]
    congr 1
    field_simp [hNe p] <;> ring
  choose ax hax using haxis
  let W := fun e => lift (ax e)
  have hZ (e : Bool) : ∀ᵐ p ∂μ, Z0 (W e) p = (φ p * χ e p) • coef j p := by
    filter_upwards [hzCore (ax e) (W e) rfl] with p hz
    rw [hz,hax]
    exact (coefSmul φ (fun q => χ e q • j q) p).trans
      ((congrArg (fun y : Z => φ p • y) (coefSmul (χ e) j p)).trans
        (smul_smul (φ p) (χ e p) (coef j p)))
  have hG (e : Bool) : Dm (W e) = M (Gc e) := by
    have he : (fun q => (φ q)⁻¹ • (ax e).val.val q) = (fun q => χ e q • j q) := by
      funext q
      rw [hax,inv_smul_smul₀ (hNe q)]
    apply Lp.ext
    filter_upwards [hr (ax e) (W e) rfl,hGc e,mEq (Gc e)] with p hd' he' hm'
    change Dm (W e) p = M (Gc e) p
    rw [hd'.2,he,hm',he',smul_smul]
    congr 1
    change φ p = φ p * φ p * (φ p)⁻¹
    rw [mul_assoc,mul_inv_cancel₀ (hNe p),mul_one]
  have hOrbW (a : Core₁) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (fun q => w q • a.val.val q) := by
    intro s
    let Cₛ := S.atlas.charts s
    obtain ⟨η,hη,hηRead,hηDeck⟩ := a.property s
    obtain ⟨f,hf,hfRead,hfDeck,_⟩ := hReg.2.2.2 s
    refine ⟨fun z => (f z * f z) • η z, (hf.mul hf).smul hη, ?_, ?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change (f z.val * f z.val) • η z.val t = Cₛ.fiberIsometry z
        ((φ q * φ q) • a.val.val q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul,hηRead z t,hfRead z]
    · intro k z hz t
      change (f (ASDAdjoint.deckCoordinates ν k z) * f (ASDAdjoint.deckCoordinates ν k z)) •
        η (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (t i)) =
        Cₛ.isotropy k ((f z * f z) • η z t)
      rw [map_smul,hfDeck k z hz,hηDeck k z hz t]
  have hpair (s t : ℝ) (v : H) :
      (N (Z0 v) + s • Z0 (W false) + t • Z0 (W true), M (Dp v + s • Gc false + t • Gc true)) ∈
        closure (Set.range (fun z : H => (Z0 z, Dm z))) := by
    let pair := fun u : H =>
      (N (Z0 u) + s • Z0 (W false) + t • Z0 (W true), M (Dp u + s • Gc false + t • Gc true))
    have hp' : Continuous pair :=
      (((N.continuous.comp Z0.continuous).add continuous_const).add continuous_const).prodMk
        (M.continuous.comp ((Dp.continuous.add continuous_const).add continuous_const))
    have hcl : IsClosed (pair ⁻¹' closure (Set.range (fun z : H => (Z0 z,Dm z)))) :=
      isClosed_closure.preimage hp'
    refine closure_minimal ?_ hcl (hdense v)
    rintro z ⟨a,q,hz,hKz,_⟩
    let V : T := fun p => w p • a.val.val p
    have hSmV : CovariantSobolev.SmoothTensor ad V :=
      original_smooth_scalar_mul_tensor E J w hw 0 a.val.val a.val.property.1
    obtain ⟨d,hv⟩ := enter V _ (original_completion_compact_body_isCompact disk q)
      (fun p hp => by change w p • a.val.val p = 0; rw [hKz p hp,smul_zero]) hSmV (hOrbW a)
    have hz' : Z0 (lift (down d)) = N (Z0 z) := by
      apply Lp.ext
      filter_upwards [hzCore (down d) (lift (down d)) rfl,nEq (Z0 z),hzCore a z hz] with p h₁ h₂ h₃
      change Z0 (lift (down d)) p = N (Z0 z) p
      rw [h₁,h₂,h₃]
      change coef d.val.val p = _
      rw [hv]
      exact coefSmul w a.val.val p
    have hd' : Dm (lift (down d)) = M (Dp z) := by
      have he : (fun p => (φ p)⁻¹ • (down d).val.val p) = (fun p => φ p • a.val.val p) := by
        funext p
        change (φ p)⁻¹ • d.val.val p = _
        rw [hv]
        change (φ p)⁻¹ • ((φ p * φ p) • a.val.val p) = _
        rw [← smul_smul,inv_smul_smul₀ (hNe p)]
      apply Lp.ext
      filter_upwards [hr (down d) (lift (down d)) rfl,mEq (Dp z),hr a z hz] with p h₁ h₂ h₃
      change Dm (lift (down d)) p = M (Dp z) p
      rw [h₁.2,he,h₂,h₃.1,smul_smul]
      congr 1
      change φ p = φ p * φ p * (φ p)⁻¹
      rw [mul_assoc,mul_inv_cancel₀ (hNe p),mul_one]
    change pair z ∈ closure _
    apply subset_closure
    refine ⟨lift (down d) + s • W false + t • W true,?_⟩
    simp only [pair,map_add,map_smul,hz',hd',hG]
  obtain ⟨_, hTail⟩ :=
    OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hS R readTime hopen hreg hrtime (fun e => (hm e).2)
  intro x s t
  have diag : L (s • x₀) + col false s + col true s = 0 := by
    have h := congrArg (fun v : Y => s • v) (hmem col hcol)
    change s • (L x₀ + col false 1 + col true 1) = s • (0 : Y) at h
    have hs (e : Bool) : col e s = s • col e 1 := by
      rw [← map_smul,smul_eq_mul,mul_one]
    rw [map_smul,hs false,hs true]
    simpa only [smul_add,smul_zero] using h
  constructor
  · intro heq
    let v := lower x
    let u := N (Z0 v) + s • Z0 (W false) + t • Z0 (W true)
    obtain ⟨r₀,hr₀⟩ := closePair L col yJ hline read Z0 Dm (fun q => Dp (lower q)) Gc M
      hpos innerY hRange hg hflux x s t u heq (hpair s t v)
    have hu' : ∀ᵐ p ∂μ, φ p • Z0 v p =
        (r₀ - (s * χ false p + t * χ true p)) • coef j p := by
      have hEq : ∀ᵐ p ∂μ, u p = r₀ • zeroY yJ p := by
        rw [hr₀]
        exact Lp.coeFn_smul r₀ (zeroY yJ)
      filter_upwards [hEq,hread,nEq (Z0 v),hZ false,hZ true,
        Lp.coeFn_add (N (Z0 v) + s • Z0 (W false)) (t • Z0 (W true)),
        Lp.coeFn_add (N (Z0 v)) (s • Z0 (W false)),
        Lp.coeFn_smul s (Z0 (W false)),Lp.coeFn_smul t (Z0 (W true))]
        with p he hy hn hf ht' ha hb hc' hd'
      change ((N (Z0 v) + s • Z0 (W false)) + t • Z0 (W true)) p = _ at he
      rw [ha,Pi.add_apply,hb,Pi.add_apply,hc',Pi.smul_apply,hd',Pi.smul_apply,hn,hf,ht',hy] at he
      let u₀ : Z := Z0 v p
      let k₀ : Z := coef j p
      change φ p • u₀ = (r₀ - (s * χ false p + t * χ true p)) • k₀
      change (φ p * φ p) • u₀ + s • ((φ p * χ false p) • k₀) +
        t • ((φ p * χ true p) • k₀) = r₀ • (φ p • k₀) at he
      have he' : φ p • (φ p • u₀) =
          φ p • ((r₀ - (s * χ false p + t * χ true p)) • k₀) := by
        rw [smul_smul,smul_smul]
        rw [smul_smul s,smul_smul t,smul_smul r₀,add_assoc,← add_smul] at he
        rw [← sub_eq_iff_eq_add.mpr he.symm]
        rw [← sub_smul]
        congr 1
        ring
      have he'' := congrArg (fun y : Z => (φ p)⁻¹ • y) he'
      simpa only [inv_smul_smul₀ (hNe p)] using he''
    have hEnds (e : Bool) (a : ℝ)
        (hχ : ∀ p ∈ R e, 3 ≤ readTime e p → s * χ false p + t * χ true p = a) :
        r₀ = a := by
      let Ue := {p : P | p ∈ R e ∧ 3 ≤ readTime e p}
      have hUe : MeasurableSet Ue ∧ μ Ue = ⊤ := hTail e 3
      apply sub_eq_zero.mp
      apply constant_zero_of_infinite_tail μ Ue hUe.2 (Z0 v) (r₀ - a)
      filter_upwards [ae_restrict_mem hUe.1,
        hu'.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le] with p hp' hu
      rw [hχ p hp'.1 hp'.2] at hu
      calc
        |r₀ - a| = ‖(r₀ - a) • coef j p‖ := by rw [norm_smul,hunit,mul_one,Real.norm_eq_abs]
        _ = ‖φ p • Z0 v p‖ := congrArg norm hu.symm
        _ ≤ ‖Z0 v p‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hφBound p)
    have hst : s = t := by
      have hcχ (e : Bool) (p : P) (hp' : p ∈ R e) (h : 3 ≤ readTime e p) : χ e p = 1 := by
        rw [ht] at h
        simp only [χ,if_pos hp',Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ height p.val - 2)]
      have h₁ := hEnds false s (by
        intro p hp' h
        rw [hcχ false p hp' h,show χ true p = 0 from if_neg (fun ht' => Set.disjoint_left.mp hDisj hp' ht')]
        ring)
      have h₂ := hEnds true t (by
        intro p hp' h
        rw [hcχ true p hp' h,show χ false p = 0 from if_neg (fun hf => Set.disjoint_left.mp hDisj hf hp')]
        ring)
      exact h₁.symm.trans h₂
    refine ⟨hst,?_⟩
    rw [← hst] at heq
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel (add_right_cancel (heq.trans diag.symm))
  · rintro ⟨hst,hx'⟩
    rw [← hst,hx']
    exact diag

end KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelIsItsActualSingleAxis

end

attribute [local instance high] actualExtendedLineBorel111
