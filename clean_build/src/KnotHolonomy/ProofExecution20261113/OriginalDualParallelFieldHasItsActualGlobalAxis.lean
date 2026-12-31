import KnotHolonomy.ProofExecution20261113.OriginalDualEnergyAbsorbsItsActualMeanFreeTails
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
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
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualParallelAxisBorelMain
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private local_chart_L2 lower_density_le_map chart_norm_limit norm_from_finite_coordinates opNorm_le_of_finite_orthonormal_columns scalarCoordinate_chain from KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
open private pull_ball_ae_const_to_actual_volume from KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
open private ae_constant_of_locally_ae_constant from KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
open private actual_scalar_zero_and_first_jet_coordinates from KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
open private weightedJet_smul weightedJet_add smooth_add smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalDualParallelFieldHasItsActualGlobalAxis

universe u

theorem the_same_actual_dual_is_the_weighted_parallel_axis_from_one_positive_tail :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let Base := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => Base e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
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
  let M := Completion.Ambient disk;
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  let good := fun (w : P → ℝ) =>
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z)) ∧
        ∀ j : ℤ, ∀ z ∈ U, f (ASDAdjoint.deckCoordinates ν j z) = f z;
  let α := fun (w : P → ℝ) (p : P) => (φ p * φ p) * w p;
  let «ω» := fun (w : P → ℝ) (p : P) (i : Fin 4) =>
    ((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) (α w) p (CovariantSobolev.metricFrame g p i);
  let time := fun p : P => height p.val;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∀ τ : ℝ, 5 ≤ τ →
  ∀ C : ℝ, 0 < C → (∀ e, 8 * S.delta e * C < 1) →
  let axis : Bool → P → Z := fun (e : Bool) (p : P) => (φ p * χ e p) • coef j p;
  let center := fun (h : H) (a : Bool → ℝ) (p : P) =>
    (show Z from h.val.ofLp 0 p) - (a false / (baseVol false).real Set.univ) • axis false p -
      (a true / (baseVol true).real Set.univ) • axis true p;
  let projection := fun (v : P → Z) (p : P) =>
    inner ℝ ((φ p)⁻¹ • v p) (coef j p);
  let Candidate := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (y : Y) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    zeroY y = h.val.ofLp 0 ∧ reads Dp Dm ∧
    (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) ∧
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), time (cyl e p).val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    (∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => projection (h.val.ofLp 0) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (h.val.ofLp 0) (cyl e (x,t)).val ∂baseVol e) = a e ∧
      Integrable (fun x : Base e => projection (center h a) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (center h a) (cyl e (x,t)).val ∂baseVol e) = 0);
  let Slices := fun (Dm : H →L[ℝ] Lp GradF 2 μ) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    ∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => ‖center h a (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      Integrable (fun x : Base e => ‖Dm h (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      (∫ x : Base e, ‖center h a (cyl e (x,t)).val‖ ^ 2 ∂baseVol e) ≤
        4 * C ^ 2 * (∫ x : Base e, ‖Dm h (cyl e (x,t)).val‖ ^ 2 ∂baseVol e);
  ∃ (Dp Dm : H →L[ℝ] Lp GradF 2 μ), reads Dp Dm ∧
  ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
  ∀ y : Y, y ∈ L.rangeᗮ → (∀ e, inner ℝ y (col e 1) = 0) →
  ∃ (h : H) (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ),
    Candidate Dp Dm y h cyl a ∧
    (Slices Dm h cyl a → Dm h = 0 ∧
      ∀ᵐ p : P ∂μ, (show Z from h.val.ofLp 0 p) =
        φ p • ((a false / (baseVol false).real Set.univ) • coef j p)) := by
  classical
  intro K disk ν omega S G P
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
  intro timeSet Time Base Cyl baseVol timeVol cylVol
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro M H Core₁ jet₁ GradF grad reads good α «ω» time L hL τ h5 C hC0 hgap axis center projection Candidate Slices
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨w,_,_,_,_,Dp,Dm,hr,hcand⟩ :=
    OriginalDualEnergyAbsorbsItsActualMeanFreeTails.the_same_actual_dual_has_one_physical_candidate_whose_slice_bounds_kill_the_gradient
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom L hL τ h5 C hC0 hgap
  refine ⟨Dp,Dm,hr,?_⟩
  intro col hcol y hy horth
  obtain ⟨u,cyl,α₀,hu,ha⟩ := hcand col hcol y hy horth
  refine ⟨u,cyl,α₀,hu,?_⟩
  intro hslices
  have hneg : Dm u = 0 := (ha hslices).2
  refine ⟨hneg,?_⟩
  obtain ⟨hzero,hReads,_,_,hTime,hVol,_⟩ := hu
  let θ := α₀ false / (baseVol false).real Set.univ
  let rA := ASDDomains.coefficientDimension
  let z0 : H → Lp Z 2 μ := fun x : H => x.val.ofLp 0
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  have hClosure : u.val ∈ closure (Set.range jet₁) := by
    change u.val ∈ Native 1
    rw [← hH]
    exact u.property
  obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp hClosure
  choose tN htN using hseq
  have hJet (n : ℕ) : jet₁ (tN n) ∈ H := by
    change jet₁ (tN n) ∈ (H : Set (Jet 1))
    rw [hH]
    exact subset_closure (mem_range_self (tN n))
  let uN : ℕ → H := fun n => ⟨jet₁ (tN n), hJet n⟩
  have hUlim : Tendsto uN atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Function.comp_def, uN, htN] using hlim
  have hZcont : Continuous z0 :=
    (PiLp.continuous_apply (p := 2) (β := fun i : Fin 2 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := rA) 0 i.val) 2 μ) (0 : Fin 2)).comp
      continuous_subtype_val
  have hDiffL : Tendsto (fun n => ‖z0 (uN n) - z0 u‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,enorm_zero] using
      ((hZcont.continuousAt.tendsto.comp hUlim).sub (tendsto_const_nhds (x := z0 u))).enorm
  have hGradL : Tendsto (fun n => ‖Dm (uN n)‖ₑ) atTop (𝓝 0) := by
    have hD : Tendsto (fun n => Dm (uN n)) atTop (𝓝 (Dm u)) :=
      Dm.continuous.continuousAt.tendsto.comp hUlim
    rw [hneg] at hD
    simpa only [enorm_zero] using hD.enorm

  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hNe (q : P) : φ q ≠ 0 := (hW.1.2.1 q).1.ne'
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  let neg (V : T) : T := fun q => (φ q)⁻¹ • V q
  have hSmoothInv (a : Core₁) : CovariantSobolev.SmoothTensor ad (neg a.val.val) :=
    original_smooth_scalar_mul_tensor E J _ hφInv 0 a.val.val a.val.property.1
  let JT (V : T) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0
  have hZero (V : T) (p : P) : JT V p = coef V p := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  let zero : T → P → Z := coef
  have hZeroNorm (v : T) (q : P) : ‖zero v q‖ = ‖v q 0‖ :=
    original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (v q)
  have hJM : @Measurable P Z (borel P) (borel Z) (coef j) := by
    have hm : @Measurable P Z (borel P) (borel Z) (JT j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 j hj (fun _ => 1) measurable_const 0
    rw [show JT j = coef j from funext (hZero j)] at hm
    exact hm
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  obtain ⟨Aactual,hAc,_⟩ :=
    OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S β hSmoothA
  let smoothA : E.SmoothConnection := ⟨A, by
    have hAeq : Aactual.val.val = A := hAc
    rw [← hAeq]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  let jet (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1
  obtain ⟨_,hpar,_,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  have hj1 (p : P) : jet j p = 0 := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) j 1 p = 0
    rw [original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A DA 0 j hj 1 p]
    have he : AdjointHigherCovariantJets.smoothJetTensor E J g A DA j hj 1 p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      refine (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA j hj 1 p) v).trans ?_
      rw [actual_scalar_first_jet_is_native_derivative E J g A DA j p v,hpar]
      rfl
    rw [he,map_zero]
  let TN := fun n => neg (tN n).val.val + (-θ) • j
  let wx : P → Z := fun q : P => (φ q)⁻¹ • z0 u q + (-θ) • (show Z from coef j q)
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ad (TN n) :=
    smooth_add E J _ _ (hSmoothInv (tN n)) (smooth_smul E J j hj (-θ))
  have hVal (n : ℕ) : ∀ᵐ q : P ∂μ,
      zero (TN n) q = (φ q)⁻¹ • z0 (uN n) q + (-θ) • (show Z from coef j q) := by
    have hc : (fun q => z0 (uN n) q) =ᵐ[μ] JT (tN n).val.val :=
      (show MemLp (JT (tN n).val.val) 2 μ from (tN n).val.property.2 (0 : Fin 2)).coeFn_toLp
    filter_upwards [hc] with q hq
    change z0 (uN n) q = JT (tN n).val.val q at hq
    rw [hq,hZero]
    change CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
      ((φ q)⁻¹ • (tN n).val.val q + (-θ) • j q) = _
    rw [map_add,map_smul,map_smul]
  have hGval (n : ℕ) : ∀ᵐ q : P ∂μ, grad (TN n) q = (φ q)⁻¹ • Dm (uN n) q := by
    filter_upwards [hReads (tN n) (uN n) rfl] with q hq
    rw [hq.2,inv_smul_smul₀ (hNe q)]
    have hh : jet (TN n) q = jet (neg (tN n).val.val) q := by
      have he := congrFun (weightedJet_add E J g A DA (neg (tN n).val.val) ((-θ) • j)
        (hSmoothInv (tN n)) (smooth_smul E J j hj (-θ)) 1) q
      rw [weightedJet_smul E J g A DA j hj (-θ) 1, Pi.add_apply, Pi.smul_apply] at he
      change jet (TN n) q = jet (neg (tN n).val.val) q + (-θ) • jet j q at he
      simpa only [hj1,smul_zero,add_zero] using he
    exact congrArg (originalScalarGradientCoefficientIsometry rA) hh
  have hCharts :
    ∀ a : P,
      let e := extChartAt (𝓡 4) a;
      let center := e a;
      ∃ r : ℝ, 0 < r ∧
        let B := Metric.ball center r;
        let C := Metric.closedBall center r;
        let μB := (volume : Measure (Model 4)).restrict B;
        let v := fun z : Model 4 => ‖wx (e.symm z)‖ ^ 2;
        let vN := fun (n : ℕ) (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2;
        C ⊆ e.target ∧
        Integrable v μB ∧
        (∀ n, ContDiffOn ℝ ∞ (vN n) C) ∧
        Tendsto (fun n => ∫ z : Model 4, |vN n z - v z| ∂μB) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z : Model 4, ‖fderivWithin ℝ (vN n) C z‖ ∂μB) atTop (𝓝 0) := by
    intro a e center
    let ρ := AdjointCoordinateDensity.density S.completion g a
    let lower := ρ center / 2
    have hTarget : IsOpen e.target := isOpen_extChartAt_target a
    have hCenter : center ∈ e.target := mem_extChartAt_target a
    have hρ := AdjointCoordinateDensity.density_contDiffOn (G := S.completion) g a
    have hρCenter : 0 < ρ center :=
      AdjointCoordinateDensity.density_pos (G := S.completion) g a center hCenter
    let V := e.target ∩ ρ ⁻¹' Ioi lower
    have hVOpen : IsOpen V := hρ.continuousOn.isOpen_inter_preimage hTarget isOpen_Ioi
    have hVCenter : center ∈ V := ⟨hCenter, half_lt_self hρCenter⟩
    obtain ⟨r₀,hr₀,hrV⟩ := Metric.mem_nhds_iff.mp (hVOpen.mem_nhds hVCenter)
    refine ⟨r₀ / 2,half_pos hr₀,?_⟩
    intro B C μB v vN
    have hBC : B ⊆ C := Metric.ball_subset_closedBall
    have hCV : C ⊆ V := Metric.closedBall_subset_ball (half_lt_self hr₀) |>.trans hrV
    have hC : C ⊆ e.target := fun _ hz => (hCV hz).1
    have hB : B ⊆ e.target := hBC.trans hC
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    refine ⟨hC,?_⟩

    let m : Measure (Model 4) := volume
    let η := Measure.map e (μ.restrict e.source)
    let κ : ℝ≥0∞ := ENNReal.ofReal lower
    have hκ₀ : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hρCenter)).ne'
    have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hη : η = (m.restrict e.target).withDensity (fun z => ENNReal.ofReal (ρ z)) :=
      AdjointCoordinateDensity.metricVolume_map_density (G := S.completion) g a μ hS.volume
    have hmη : μB ≤ κ⁻¹ • η := by
      rw [hη]
      exact lower_density_le_map m hBm hB hκ₀ hκ (fun z hz =>
        ENNReal.ofReal_le_ofReal (hCV (hBC hz)).2.le)
    have hInv : AEMeasurable e.symm η := by
      rw [hη]
      exact ((continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable hTarget.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hMap : Measure.map e.symm η = μ.restrict e.source := by
      have hChart : AEMeasurable e (μ.restrict e.source) :=
        MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := S.completion) a μ
      rw [AEMeasurable.map_map_of_aemeasurable hInv hChart]
      have heq : e.symm ∘ e =ᵐ[μ.restrict e.source] id := by
        filter_upwards [ae_restrict_mem (μ := μ) ((isOpen_extChartAt_source a).measurableSet)] with q hq
        exact e.left_inv hq
      rw [Measure.map_congr heq,Measure.map_id]
    let R := κ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
    have hκInv : κ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hκ₀
    have hR : R ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg _ hκInv
      positivity
    have hRH (F : Type) [NormedAddCommGroup F] {f : P → F} (hf : MemLp f 2 μ) :
        MemLp (f ∘ e.symm) 2 μB ∧ eLpNorm (f ∘ e.symm) 2 μB ≤ R * eLpNorm f 2 μ :=
      local_chart_L2 hκInv hmη hInv hMap hf
    let f := wx ∘ e.symm
    let fN : ℕ → Model 4 → Z := fun n => zero (TN n) ∘ e.symm
    let gN : ℕ → Model 4 → GradF := fun n => grad (TN n) ∘ e.symm
    let ψ := fun z : Model 4 => (φ (e.symm z))⁻¹
    have hψc : ContinuousOn ψ C :=
      hφInv.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hC)
    obtain ⟨Kψ,hKψ⟩ := (isCompact_closedBall center (r₀ / 2)).exists_bound_of_continuousOn hψc
    have hψ : MemLp ψ ∞ μB :=
      memLp_top_of_bound ((hψc.mono hBC).aestronglyMeasurable hBm) Kψ
        ((ae_restrict_mem (μ := m) hBm).mono (fun _ hz => hKψ _ (hBC hz)))
    have hAC : μB ≪ η := Measure.absolutelyContinuous_of_le_smul hmη
    have hpull {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂μB, p (e.symm z) := by
      have hh : ∀ᵐ q ∂(Measure.map e.symm η), p q := by rw [hMap]; exact ae_restrict_of_ae hp
      exact (ae_of_ae_map hInv hh).filter_mono hAC.ae_le
    have hJM₂ : MemLp ((coef j) ∘ e.symm) 2 μB := by
      letI : MeasurableSpace Z := borel Z
      letI : BorelSpace Z := ⟨rfl⟩
      letI : IsFiniteMeasure μB := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hBC) (isCompact_closedBall center (r₀ / 2)).measure_lt_top
      refine MemLp.of_bound (hJM.comp_aemeasurable (hInv.mono_ac hAC)).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun z => ((hZeroNorm j _).trans (hj0 (e.symm z))).le
    have hf : MemLp f 2 μB :=
      (hψ.smul (hRH Z (Lp.memLp (z0 u))).1).add (hJM₂.const_smul (-θ))
    have hfn (n : ℕ) : MemLp (fN n) 2 μB := by
      have hfval : fN n =ᵐ[μB] (fun z => ψ z • z0 (uN n) (e.symm z) + (-θ) • (show Z from coef j (e.symm z))) := by
        filter_upwards [hpull (hVal n)] with z hz using hz
      refine (memLp_congr_ae hfval).mpr ?_
      exact (hψ.smul (hRH Z (Lp.memLp (z0 (uN n)))).1).add (hJM₂.const_smul (-θ))
    have hgn (n : ℕ) : MemLp (gN n) 2 μB := by
      have hgval : gN n =ᵐ[μB] ψ • (Dm (uN n) ∘ e.symm) := by
        filter_upwards [hpull (hGval n)] with z hz using hz
      refine (memLp_congr_ae hgval).mpr ?_
      exact hψ.smul (hRH GradF (Lp.memLp (Dm (uN n)))).1
    have hSmall (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (Zₙ : ℕ → Lp F 2 μ) (rN : ℕ → Model 4 → F)
        (hrN : ∀ n, rN n =ᵐ[μB] ψ • (Zₙ n ∘ e.symm))
        (hL : Tendsto (fun n => ‖Zₙ n‖ₑ) atTop (𝓝 0)) :
        Tendsto (fun n => eLpNorm (rN n) 2 μB) atTop (𝓝 0) := by
      let K := eLpNorm ψ ∞ μB
      have hK : K ≠ ⊤ := hψ.eLpNorm_ne_top
      have h := (ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp
        ((ENNReal.continuous_const_mul hR).continuousAt.tendsto.comp hL)
      have hh : Tendsto (fun n => K * (R * ‖Zₙ n‖ₑ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,mul_zero] using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hh (fun _ => bot_le) ?_
      intro n
      change eLpNorm (rN n) 2 μB ≤ K * (R * ‖Zₙ n‖ₑ)
      rw [eLpNorm_congr_ae (hrN n),Lp.enorm_def]
      exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := Zₙ n ∘ e.symm) 2 hψ.aestronglyMeasurable).trans
        (mul_le_mul_right (hRH F (Lp.memLp (Zₙ n))).2 K)
    have hfLim : Tendsto (fun n => eLpNorm (fN n - f) 2 μB) atTop (𝓝 0) := by
      refine hSmall Z (fun n => z0 (uN n) - z0 u) (fun n => fN n - f) ?_ hDiffL
      intro n
      filter_upwards [hpull (hVal n), hpull (Lp.coeFn_sub (z0 (uN n)) (z0 u))] with z hz hs
      let q := e.symm z
      change zero (TN n) q - ((φ q)⁻¹ • z0 u q + (-θ) • (show Z from coef j q)) =
        (φ q)⁻¹ • (z0 (uN n) - z0 u) q
      change (z0 (uN n) - z0 u) q = z0 (uN n) q - z0 u q at hs
      change zero (TN n) q = (φ q)⁻¹ • z0 (uN n) q + (-θ) • (show Z from coef j q) at hz
      rw [hz,hs,smul_sub,add_sub_add_right_eq_sub]
    have hgLim : Tendsto (fun n => eLpNorm (gN n) 2 μB) atTop (𝓝 0) :=
      hSmall GradF (fun n => Dm (uN n)) gN (fun n => hpull (hGval n)) hGradL
    let sN := fun n (q : P) => (TN n) q 0
    let F := fun n (q : P) => ‖sN n q‖ ^ 2
    have hMetric (n : ℕ) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (F n) ∧
        ∀ q : P, ∀ w : Tan q,
          mvfderiv (𝓡 4) (F n) q w =
            2 * inner ℝ (DA.val (sN n) q w) (sN n q) := by
      have hs := original_smooth_scalar_tensor_has_smooth_native_section E J (TN n) (hT n)
      have hh :=
        OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct.same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
          S Aphys DA (sN n) (sN n) hs hs
      simp only [real_inner_self_eq_norm_sq] at hh
      refine ⟨hh.1,?_⟩
      intro q w
      rw [hh.2]
      rw [real_inner_comm (sN n q)]
      ring
    have hSmooth (n : ℕ) : ContDiffOn ℝ ∞ (vN n) C :=
      (((hMetric n).1.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a)).contDiffOn).mono hC
    have hDiffMeas (n : ℕ) : AEStronglyMeasurable
        (fun z => ‖fderivWithin ℝ (vN n) C z‖) μB := by
      have hU : UniqueDiffOn ℝ C := uniqueDiffOn_convex (convex_closedBall center (r₀ / 2))
        ((Metric.nonempty_ball.mpr (half_pos hr₀)).mono Metric.ball_subset_interior_closedBall)
      exact (((hSmooth n).continuousOn_fderivWithin hU (by simp)).norm.mono hBC).aestronglyMeasurable hBm
    have hGram : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C, ∀ i : Fin 4,
        (chartMetric g a z) i i ≤ M := by
      classical
      let ϕ := fun z => ∑ i : Fin 4, |(chartMetric g a z) i i|
      have hϕ : ContinuousOn ϕ C := by
        apply continuousOn_finsetSum _ fun i _ => ?_
        exact ((ChartMetricCoefficients.chartMetric_smooth g a i i).continuousOn.mono hC).abs
      obtain ⟨M,hM⟩ := (isCompact_closedBall center (r₀ / 2)).bddAbove_image hϕ
      refine ⟨max 0 M,le_max_left _ _,?_⟩
      intro z hz i
      have hsum : |(chartMetric g a z) i i| ≤ ϕ z :=
        Finset.single_le_sum (f := fun j : Fin 4 => |(chartMetric g a z) j j|)
          (fun j _ => abs_nonneg ((chartMetric g a z) j j)) (Finset.mem_univ i)
      exact ((le_abs_self _).trans hsum).trans
        ((hM (mem_image_of_mem ϕ hz)).trans (le_max_right _ _))
    obtain ⟨M,hM,hGramBound⟩ := hGram
    let K₁ := (4 : ℝ) * (rA : ℝ)
    have hNativeNorm (n : ℕ) (q : P) (w : PhysicalTangent g q) :
        ‖DA.val (sN n) q (toNative g q w)‖ ≤ K₁ * ‖grad (TN n) q‖ * ‖w‖ := by
      let eM := CFCMetricReadout.originalMetricONB g q
      let Dₙ : PhysicalTangent g q →L[ℝ] ASDAdjoint.Fiber E q :=
        (DA.val (sN n) q).comp (toNativeCL g q).toContinuousLinearMap
      have hL (j : Fin 4) : ‖Dₙ (eM j)‖ ≤ (rA : ℝ) * ‖grad (TN n) q‖ := by
        let CFC := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
        have he : toNative g q (eM j) = metricFrame g q j := by
          have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j
          exact (congrArg (toNative g q) h).trans ((toNative g q).apply_symm_apply _)
        have hcoord (k : Fin rA) : ‖CFC (Dₙ (eM j)) k‖ ≤ ‖grad (TN n) q‖ := by
          let i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 := (fun _ => j,k)
          have hRead := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val (TN n) q).2 i
          change ‖CFC (DA.val (sN n) q (toNative g q (eM j))) k‖ ≤ _
          rw [he]
          change jet (TN n) q i = CFC (DA.val (sN n) q (metricFrame g q j)) k at hRead
          rw [← hRead]
          exact (PiLp.norm_apply_le (jet (TN n) q) i).trans_eq
            ((originalScalarGradientCoefficientIsometry rA).norm_map (jet (TN n) q)).symm
        calc
          ‖Dₙ (eM j)‖ = ‖CFC (Dₙ (eM j))‖ := (CFC.norm_map _).symm
          _ ≤ _ := by simpa only [Fintype.card_fin] using norm_from_finite_coordinates _ hcoord
      have hb := opNorm_le_of_finite_orthonormal_columns eM Dₙ (by positivity) hL
      exact (Dₙ.le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (by simpa [K₁, mul_assoc] using hb) (norm_nonneg _))

    let K₂ := 4 * (2 * K₁ * Real.sqrt M)
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂,K₁]; positivity
    have hDerivative (n : ℕ) : ∀ᵐ z ∂μB, 0 ≤ ‖fderivWithin ℝ (vN n) C z‖ ∧
        ‖fderivWithin ℝ (vN n) C z‖ ≤ K₂ * (‖fN n z‖ * ‖gN n z‖) := by
      filter_upwards [ae_restrict_mem (μ := m) hBm] with z hz
      have hzE : z ∈ e.target := hB hz
      let q := e.symm z
      have hCnhds : C ∈ 𝓝 z := mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hBC
      refine ⟨norm_nonneg _,?_⟩
      rw [fderivWithin_of_mem_nhds hCnhds]
      let J := EuclideanSpace.basisFun (Fin 4) ℝ
      have hCol (i : Fin 4) : ‖fderiv ℝ (vN n) z (J i)‖ ≤
          (2 * K₁ * Real.sqrt M) * (‖sN n q‖ * ‖grad (TN n) q‖) := by
        let w : PhysicalTangent g q := (toNative g q).symm (chartFrame a z i)
        have hw : ‖w‖ ≤ Real.sqrt M := by
          have h := norm_sq_eq_g g q w
          have h₀ : ‖w‖ ^ 2 = (chartMetric g a z) i i := by
            change ‖w‖ ^ 2 = g.tensor q (chartFrame a z i) (chartFrame a z i)
            have hwval : w.val = chartFrame a z i := rfl
            simpa only [hwval] using h
          exact (Real.le_sqrt (norm_nonneg _) hM).2 (h₀.le.trans (hGramBound z (hBC hz) i))
        have hi : nativeChartCoordinateField (𝓡 4) a (J i) q = chartFrame a z i := by
          rw [nativeChartCoordinateField_inverseChart (𝓡 4) a (J i) hzE]
          rfl
        have hchain := scalarCoordinate_chain (G := S.completion) a (F n) z hzE
          ((hMetric n).1.mdifferentiableAt (by simp)) (J i)
        rw [hi,(hMetric n).2] at hchain
        change 2 * inner ℝ (DA.val (sN n) q (chartFrame a z i)) (sN n q) =
          fderiv ℝ (vN n) z (J i) at hchain
        rw [← hchain, norm_mul]
        have hd : ‖DA.val (sN n) q (chartFrame a z i)‖ ≤
            K₁ * ‖grad (TN n) q‖ * Real.sqrt M := by
          have hb := hNativeNorm n q w
          have he : toNative g q w = chartFrame a z i := (toNative g q).apply_symm_apply _
          rw [he] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hw (by dsimp [K₁]; positivity))
        calc
          _ ≤ ‖(2 : ℝ)‖ * (‖DA.val (sN n) q (chartFrame a z i)‖ * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ‖(2 : ℝ)‖ * ((K₁ * ‖grad (TN n) q‖ * Real.sqrt M) * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by norm_num; ring
      have hL := opNorm_le_of_finite_orthonormal_columns J (fderiv ℝ (vN n) z)
        (by dsimp [K₁]; positivity) hCol
      simpa only [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc, K₂, fN, gN,
        Function.comp_apply, hZeroNorm, q, sN] using hL

    have hLimit := chart_norm_limit hf hfn hgn hfLim hgLim hDiffMeas hK₂ hDerivative
    refine ⟨?_,hSmooth,?_,hLimit.2.2⟩
    · simpa only [f,Function.comp_apply,hZeroNorm,v] using hLimit.1
    · simpa only [f,fN,Function.comp_apply,hZeroNorm,v,vN] using hLimit.2.1
  have hBlowup : PreconnectedSpace (GlobalBlowup disk) :=
    (OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell.same_actual_global_blowup_is_connected_over_the_same_shell disk).2.2.2.2
  have hConn : PreconnectedSpace P :=
    (OriginalASDCompletedComplementPreservesNativeCoreConnectedness.same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core S hBlowup).2.2.2
  have hLocal : ∀ a : P, ∃ (U : Set P) (c : ℝ), IsOpen U ∧ a ∈ U ∧
      ∀ᵐ q ∂(μ.restrict U), ‖wx q‖ = c := by
    intro a
    let e := extChartAt (𝓡 4) a
    let center := e a
    let f := fun q : P => ‖wx q‖
    let v := fun z : Model 4 => (f (e.symm z)) ^ 2
    let vN := fun n (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2
    obtain ⟨radius,hr,hC,hInt,hSmooth,hVal,hGrad⟩ := hCharts a
    let B := Metric.ball center radius
    let m := (volume : Measure (Model 4)).restrict B
    let avg := (∫ z, v z ∂m) / (m Set.univ).toReal
    have hMean : v =ᵐ[m] fun _ => avg :=
      (OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
        center radius hr).2.2 v vN hInt hSmooth hVal hGrad
    have hNorm : ∀ᵐ z ∂m, f (e.symm z) = Real.sqrt avg := by
      filter_upwards [hMean] with z hz
      have hs := congrArg Real.sqrt hz
      change Real.sqrt (‖wx (e.symm z)‖ ^ 2) = Real.sqrt avg at hs
      rw [Real.sqrt_sq (norm_nonneg _)] at hs
      exact hs
    obtain ⟨U,hU,ha,hq⟩ := pull_ball_ae_const_to_actual_volume S.completion g μ hS.volume f a radius
      (Real.sqrt avg) hr (Metric.ball_subset_closedBall.trans hC) hNorm
    exact ⟨U,Real.sqrt avg,hU,ha,hq⟩
  letI : PreconnectedSpace P := hConn
  letI : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  letI : BorelSpace P := ⟨rfl⟩
  letI : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hS.volume
  obtain ⟨a, hAe⟩ := ae_constant_of_locally_ae_constant S.measure
    (fun q : P => ‖wx q‖) hLocal
  obtain ⟨U,readTime,p₀,hU,hdis,hopen,hDescription,_,_,_,hp₀,_,_,_,_,hbox,Kb,hKb,hband⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  have hfinite (e : Bool) : IsFiniteMeasure (baseVol e) := by
    have hb' := hband e 0
    have eq := hbox e 3 4 (by norm_num) (by norm_num)
    norm_num [Real.volume_Icc] at hb' eq
    exact ⟨lt_of_le_of_lt (eq ▸ hb') hKb⟩
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = volume.restrict timeSet :=
    map_comap_subtype_coe measurableSet_Ioi volume
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  letI : IsFiniteMeasure (baseVol false) := hfinite false
  let c : Cyl false → P := fun z => (cyl false z).val
  have hc : Continuous c := continuous_subtype_val.comp (cyl false).continuous
  have hm : Measure.map c ((baseVol false).prod timeVol) = μ.restrict (R false) := hVol false
  have hbase : baseVol false Set.univ ≠ 0 := by
    intro he
    have h0 : baseVol false = 0 := Measure.measure_univ_eq_zero.mp he
    have hp : 0 < μ (R false) := (hopen false).measure_pos μ ⟨ASDGeometry.endPoint G false (p₀ false) (hp₀ false).1,
      (hDescription false _).mpr ⟨p₀ false,(hp₀ false).1,by rw [(hp₀ false).2]; norm_num,rfl⟩⟩
    rw [h0,Measure.zero_prod,Measure.map_zero] at hm
    exact hp.ne' <| (Measure.restrict_apply_univ (μ := μ) (R false)).symm.trans
      (congrArg (fun m₀ : Measure P => m₀ Set.univ) hm.symm)
  have hAfter : timeVol {t : Time | τ < t.val} ≠ 0 := by
    change timeVol (Subtype.val ⁻¹' Ioi τ) ≠ 0
    rw [← Measure.map_apply measurable_subtype_coe measurableSet_Ioi,hTimeMap,
      Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by linarith only [h5] : (1:ℝ) ≤ τ))]
    simp
  have hOn : ∀ᵐ p ∂μ, ‖wx p‖ = a ∧ Dm u p = 0 := by
    rw [hneg]
    exact hAe.and (Lp.coeFn_zero GradF 2 μ)
  have hp : ∀ᵐ z ∂((baseVol false).prod timeVol), ‖wx (c z)‖ = a ∧ Dm u (c z) = 0 := by
    refine ae_of_ae_map hc.measurable.aemeasurable (p := fun p => ‖wx p‖ = a ∧ Dm u p = 0) ?_
    rw [hm]
    exact ae_restrict_of_ae hOn
  have hswap : ∀ᵐ z ∂(timeVol.prod (baseVol false)),
      ‖wx (c z.swap)‖ = a ∧ Dm u (c z.swap) = 0 := by
    refine ae_of_ae_map measurable_swap.aemeasurable
      (p := fun z : Cyl false => ‖wx (c z)‖ = a ∧ Dm u (c z) = 0) ?_
    rw [Measure.prod_swap]
    exact hp
  obtain ⟨t,ht,hsl,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hAfter
    (ae_restrict_of_ae ((hslices false).and (Measure.ae_ae_of_ae_prod hswap)))
  change τ < t.val at ht
  obtain ⟨hi,_,hle⟩ := hsl ht
  have hz : (∫ x : Base false, ‖Dm u (cyl false (x,t)).val‖ ^ 2 ∂baseVol false) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs] with x hx
    change ‖Dm u (c (x,t))‖ ^ 2 = 0
    rw [show Dm u (c (x,t)) = 0 from hx.2,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [hz,mul_zero] at hle
  have hl := le_antisymm hle (integral_nonneg (fun _ => sq_nonneg _))
  have hc0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hl
  obtain ⟨x,_,hx,hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbase
    (ae_restrict_of_ae (hs.and hc0))
  let p := c (x,t)
  have hp0 : p ∈ R false := (cyl false (x,t)).property
  have hp1 : p ∉ R true := Set.disjoint_left.mp hdis hp0
  have htq : height p.val = t.val := hTime false (x,t)
  have χf : χ false p = 1 := by
    simp only [χ,if_pos hp0,htq,
      Real.smoothTransition.one_of_one_le (by linarith only [ht,h5] : 1 ≤ t.val - 2)]
  have χt : χ true p = 0 := by simp only [χ,if_neg hp1]
  have hcx : center u α₀ p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  simp only [center,axis,χf,χt,mul_one,mul_zero,zero_smul,smul_zero,sub_zero] at hcx
  have hpoint : z0 u p = θ • (φ p • coef j p) := sub_eq_zero.mp hcx
  have ha0 : a = 0 := by
    rw [← (show ‖wx p‖ = a from hx.1)]
    simp only [wx,hpoint,smul_comm θ (φ p),inv_smul_smul₀ (hNe p),neg_smul,add_neg_cancel,norm_zero]
  filter_upwards [hAe] with q hq
  have hq0 := norm_eq_zero.mp (hq.trans ha0)
  change (φ q)⁻¹ • z0 u q + (-θ) • (show Z from coef j q) = 0 at hq0
  rw [neg_smul,← sub_eq_add_neg,sub_eq_zero] at hq0
  change z0 u q = φ q • (θ • coef j q)
  rw [← hq0,smul_inv_smul₀ (hNe q)]

end KnotHolonomy.ProofExecution20261113.OriginalDualParallelFieldHasItsActualGlobalAxis
