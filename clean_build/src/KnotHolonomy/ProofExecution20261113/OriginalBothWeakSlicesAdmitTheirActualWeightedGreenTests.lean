import KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects
import KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.OriginalClosedCoulombGraphHasItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
import KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget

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

local instance (priority := high) actualBothWeakBorel142
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private compact_support_is_orbifold_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
open private originalNativeAdjoint_difference_on_smoothSection from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private physicalCutoff from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
open private fourFrameBound from KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift

namespace KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
universe u

private theorem finiteCutDrift (r : ℕ) (t : Fin 4 → ℝ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) :
    scalarFirstJetProductLower r t v =
      ∑ i : Fin 4, t i • scalarFirstJetProductLower r (Pi.single i 1) v := by
  classical
  apply PiLp.ext
  rintro ⟨l,j⟩
  let i₀ : Fin (tensorRank 0 1) := ⟨0,Nat.zero_lt_succ 0⟩
  let L := (PiLp.proj (𝕜 := ℝ) (p := 2)
    (β := fun _ : (Fin 1 → Fin 4) × Fin r => ℝ) (l,j))
  change t (l i₀) * v (Fin.elim0,j) =
    L (∑ i : Fin 4, t i • scalarFirstJetProductLower r (Pi.single i 1) v)
  rw [map_sum]
  refine Eq.trans ?_ (Finset.sum_eq_single_of_mem (l i₀) (Finset.mem_univ _) ?_).symm
  · change _ = t (l i₀) * ((Pi.single (l i₀) 1 : Fin 4 → ℝ) (l i₀) * v (Fin.elim0,j))
    simp
  · intro i _ hi
    change t i * ((Pi.single i 1 : Fin 4 → ℝ) (l i₀) * v (Fin.elim0,j)) = 0
    simp [Pi.single_eq_of_ne (Ne.symm hi)]

private theorem finiteAxisQuotient {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (j : Y) (hj : j ≠ 0) (v : Y) :
    ∃ (s : ℝ) (w : (ℝ ∙ j)ᗮ), (w : Y) = v - s • j ∧ inner ℝ (w : Y) v = ‖(w : Y)‖^2 := by
  let s := inner ℝ j v / ‖j‖^2
  have hn : ‖j‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hz : inner ℝ j (v - s • j) = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show s * ‖j‖^2 = inner ℝ j v from div_mul_cancel₀ _ hn,sub_self]
  refine ⟨s,⟨v - s • j,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz⟩,rfl,?_⟩
  change inner ℝ (v - s • j) v = ‖v - s • j‖ ^ 2
  have hz' : inner ℝ (v - s • j) j = 0 := (real_inner_comm _ _).trans hz
  rw [← real_inner_self_eq_norm_sq, inner_sub_right,real_inner_smul_right,hz',mul_zero,sub_zero]

private theorem testEnergyBound {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : Z) (p q : H)
    (B : ℝ) (hB : 0 ≤ B) (hp : ‖p‖ ≤ B * ‖x‖)
    (hx : inner ℝ p q = ‖x‖^2) :
    ‖x‖^2 ≤ (1 + B)^2 * ‖q‖^2 := by
  have he : ‖x‖ ^ 2 ≤ B * ‖x‖ * ‖q‖ := by
    rw [← hx]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hk : ‖x‖ ≤ (1+B) * ‖q‖ := by
    rcases (norm_nonneg x).eq_or_lt with hn | hn
    · rw [← hn]; positivity
    · refine (le_of_mul_le_mul_left ?_ hn)
      calc
        _ = ‖x‖ ^ 2 := (sq _).symm
        _ ≤ _ := he
        _ ≤ ‖x‖ * ((1 + B) * ‖q‖) := by
          rw [mul_assoc B, mul_left_comm B]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hn.le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg x) hk 2


def ExpectedActualBothWeakGreenTests : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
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
  let One := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
  let d := fun (V : T) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i)
  let energy := fun (V : T) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2
  let Fit := fun (V : T) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ
  let row := fun (a : ASDAdjoint.CovariantTensor E 1) (V : T) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i)
  let sliced := fun (a : ASDAdjoint.CovariantTensor E 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref S.order φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q
  ∃ H₀ : ℝ, 0 < H₀ ∧
    ∀ V : T, Fit V →
      (∃ s : ℝ,
        Integrable (fun q : P => φ q^2 * ‖V q 0 - s • j q 0‖^2) μ ∧
        (∫ q, φ q^2 * ‖V q 0 - s • j q 0‖^2 ∂μ) ≤ H₀ * (∫ q, energy V q ∂μ)) ∧
      ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
        E J S.atlas g μ S.reference Dref S.order A₀ β →
      ∀ a : ASDAdjoint.CovariantTensor E 1, sliced a →
        Integrable (row a V) μ ∧ (∫ q, row a V q ∂μ) = 0

theorem the_same_physical_inverse_controls_both_actual_decaying_slice_tests : ExpectedActualBothWeakGreenTests.{u} := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  refine Exists.elim (OriginalBothScalarRangesHaveTheirExactClosedDefects.the_same_actual_low_scalar_and_its_extension_have_closed_ranges_and_the_exact_two_and_one_defects
    S₀ ell z₀ hν he ho hu hflat hcollar) ?_
  intro C hC
  refine Exists.elim hC ?_
  intro M hM
  refine ⟨C,M,hM.1,hM.2.1,?_⟩
  intro S hs hgap hsmall G P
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
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro c₀ hc₀ L hL
  intro One d energy Fit row sliced
  refine Exists.elim (hM.2.2 S hs hgap hsmall hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted
    j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro col hyJ
  refine Exists.elim hyJ ?_
  intro yJ hLow
  have hcol := hLow.1
  have hAxis := hLow.2.1
  have hJne := hLow.2.2.2.1
  refine Exists.elim (hLow.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ?_
  intro coreAxis hext
  refine Exists.elim hext ?_
  intro x₀ hex
  refine Exists.elim (hex.2.2.2.2) ?_
  intro inv hInv
  refine Exists.elim (hInv.2.2.1) ?_
  intro B hB
  let H := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 1
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1
  let r := ASDDomains.coefficientDimension
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension))
  let iso := originalScalarGradientCoefficientIsometry r
  let grad := fun (V : T) (p : P) =>
    iso (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p)
  refine Exists.elim (OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing.the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing
    S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL) ?_
  intro lower hp
  refine Exists.elim hp ?_
  intro Dp hm
  refine Exists.elim hm ?_
  intro Dm hMix
  have hReads := hMix.2.2.1
  have hGreen := hMix.2.2.2
  refine Exists.elim (OriginalCartanTransitionsHaveTheirActualGreenFlux.the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout
    S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom Dp Dm hReads col hcol) ?_
  intro Gc hc
  have hFlux := hc.2.2
  let bound := (‖Dp.comp lower‖ + ‖Gc true‖) * B
  have hBound : 0 ≤ bound := mul_nonneg (add_nonneg (norm_nonneg (Dp.comp lower)) (norm_nonneg (Gc true))) hB.1.le
  refine ⟨(1+bound)^2,by positivity,?_⟩
  intro V hV
  have hv := hV.1
  obtain ⟨Bv,hBv,hb⟩ := hV.2.1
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
  have hWtop : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hφBound)
  have hH : (H : Set (Jet 1)) = Native 1 :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 0 1
  let read0 (U : T) := weightedJet ad g Dref.val b (fun _ => 1) U 0
  let read1 (U : T) := weightedJet ad g DA.val b (fun _ => 1) U 0
  have hZero (U : T) (p : P) : read0 U p = coef U p := by
    change weightedJet ad g Dref.val b (fun _ => 1) U 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref U]
    apply PiLp.ext
    intro idx
    exact one_mul _
  have hZero' (U : T) (p : P) : read1 U p = coef U p := by
    change weightedJet ad g DA.val b (fun _ => 1) U 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g A DA U]
    apply PiLp.ext
    intro idx
    exact one_mul _
  have hzNorm (U : T) (p : P) : ‖coef U p‖ = ‖U p 0‖ :=
    original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g p (U p)
  have hφ2 : Integrable (fun p : P => φ p ^ 2) μ := by
    refine (Lp.memLp (zeroY yJ)).norm.integrable_sq.congr ?_
    filter_upwards [hAxis] with p hp
    change ‖zeroY yJ p‖ ^ 2 = (φ p)^2
    rw [hp,norm_smul,hzNorm,hj0,mul_one,Real.norm_eq_abs,sq_abs]
  have hzMeas : Measurable (read0 V) := by
    have hxM : @Measurable P Z (borel P) (borel Z) (read0 V) :=
       OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 V hv (fun _ => 1) measurable_const 0
    rw [← BorelSpace.measurable_eq (α := Z)] at hxM
    exact hxM
  have hzM : Measurable (coef V) := by
    rw [← show read0 V = coef V from funext (hZero V)]
    exact hzMeas
  have hwV : MemLp (fun p : P => φ p • coef V p) 2 μ := by
    have hφm : MemLp φ 2 μ := (memLp_two_iff_integrable_sq hφ.continuous.aestronglyMeasurable).mpr hφ2
    have ht : MemLp (coef V) ∞ μ := memLp_top_of_bound hzM.aestronglyMeasurable Bv
      (Eventually.of_forall (fun p => (hzNorm V p).le.trans (hb p)))
    exact hφm.smul ht

  have hRank (q : P) (U : Tan q [×1]→L[ℝ] Adj q) :
      ‖One q U‖^2 = ∑ i : Fin 4, ‖U ![metricFrame g q i]‖^2 := by
    have hs₁ := CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj)
      ad g q b (CFCMetricReadout.originalMetricONB g q) U
    simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs₁
    refine hs₁.trans ?_
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
    intro t
    have he₁ : (fun i : Fin 1 => metricFrame g q (t i)) =
        ![metricFrame g q ((Equiv.funUnique (Fin 1) (Fin 4)) t)] := by
      funext i
      fin_cases i
      rfl
    exact congrArg (fun v : Fin 1 → Tan q => ‖U v‖ ^ 2) he₁
  have hOne (q : P) (U W : Tan q [×1]→L[ℝ] Adj q) :
      inner ℝ (One q U) (One q W) =
        ∑ i : Fin 4, inner ℝ (U ![metricFrame g q i]) (W ![metricFrame g q i]) := by
    have h := hRank q (U+W)
    rw [map_add,norm_add_sq_real,hRank,hRank] at h
    simp only [ContinuousMultilinearMap.add_apply,norm_add_sq_real,
      Finset.sum_add_distrib,← Finset.mul_sum] at h
    linarith only [h]
  let diff (U : T) (hU : SmoothTensor ad U) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g A DA U hU 1
  have hDiff (U : T) (hU : SmoothTensor ad U) (q : P) (i : Fin 4) :
      diff U hU q ![metricFrame g q i] = d U q i := by
    refine (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA U hU 1 q)
      ![metricFrame g q i]).trans ?_
    rw [actual_scalar_first_jet_is_native_derivative E J g A DA U q]
    rfl
  have hGrad (U : T) (hU : SmoothTensor ad U) (q : P) :
      grad U q = iso (One q (diff U hU q)) := by
    exact congrArg iso (original_unweighted_native_smooth_jet_is_original_CFC_readout
      E J g A DA 0 U hU 1 q)
  have heGrad (q : P) : ‖grad V q‖ ^ 2 = energy V q := by
    rw [hGrad V hv,LinearIsometryEquiv.norm_map,hRank]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun v => ‖v‖^2) (hDiff V hv q i))
  have one_read (R : ASDAdjoint.CovariantTensor E 1) (q : P) :
      weightedJet ad g Dref.val b (fun _ => 1) R 0 q = One q (R q) := by
    apply WithLp.ofLp_injective 2
    funext t
    change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val R 0 q
      (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
      (R q (fun l => metricFrame g q (t.1 l))) t.2
    simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
  have hDG : Measurable (grad V) := by
    have hd : SmoothTensor ad (diff V hv) :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A DA V hv 1
    let Z₁ := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
    have hM₁ : @Measurable P Z₁ (borel P) (borel Z₁)
        (weightedJet ad g Dref.val b (fun _ => 1) (diff V hv) 0) :=
     OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 (diff V hv) hd (fun _ => 1) measurable_const 0
    rw [← BorelSpace.measurable_eq (α := Z₁)] at hM₁
    have he₁ : grad V = fun q => iso (weightedJet ad g Dref.val b (fun _ => 1) (diff V hv) 0 q) := by
      funext q
      rw [one_read,hGrad V hv]
    rw [he₁]
    exact iso.continuous.measurable.comp hM₁
  have hmG : MemLp (grad V) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hDG.aestronglyMeasurable).mpr
      (hV.2.2.congr (Eventually.of_forall fun q => (heGrad q).symm))
  have hmVG : MemLp (fun q => φ q • grad V q) 2 μ := hWtop.smul hmG
  let qV : Lp Z 2 μ := hwV.toLp (fun q => φ q • coef V q)
  let gV := hmVG.toLp (fun q => φ q • grad V q)
  have hzV : ∀ᵐ q ∂μ, qV q = φ q • coef V q := hwV.coeFn_toLp
  have hgV : ∀ᵐ q ∂μ, gV q = φ q • grad V q := hmVG.coeFn_toLp
  let drift := fun (i : Fin 4) (q : P) =>
    iso (scalarFirstJetProductLower r (Pi.single i 1) (coef V q))
  have hdLe (i : Fin 4) (q : P) : ‖drift i q‖ ≤ 2 * Bv := by
    have h := fourFrameBound r (Pi.single i 1) (coef V q) 1 zero_le_one (by
      intro k;by_cases hk : k = i
      · simp [hk]
      · simp [Pi.single_eq_of_ne hk])
    rw [mul_one,hzNorm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb q) (by norm_num))
  let cut (η : P → ℝ) : T := fun p => η p • V p
  have hProd (η : P → ℝ) (hη : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η) (q : P) :
      grad (cut η) q = η q • grad V q +
        ∑ i : Fin 4, mvfderiv (𝓡 4) η q (metricFrame g q i) • drift i q := by
    have h : weightedJet ad g DA.val b (fun _ => 1) (cut η) 1 q =
        η q • weightedJet ad g DA.val b (fun _ => 1) V 1 q +
        scalarFirstJetProductLower r
          (fun i => mvfderiv (𝓡 4) η q (metricFrame g q i)) (read1 V q) :=
      actual_scalar_weight_first_jet_coefficient_identity E J g A DA η hη V hv q
    rw [hZero',finiteCutDrift] at h
    unfold grad drift
    rw [h,map_add,map_smul,map_sum]
    simp only [map_smul]
  have hC0 (η : P → ℝ) (q : P) : coef (cut η) q = η q • coef V q :=
    map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b) _ _
  let I := fun (G₁ : Lp GradF 2 μ) (F : Lp Z 2 μ) (U : T) (q : P) =>
    inner ℝ (G₁ q) (φ q • grad U q) - inner ℝ (F q) (φ q • coef U q)

  have hTest (G₁ : Lp GradF 2 μ) (F : Lp Z 2 μ)
      (ht : ∀ η : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η → HasCompactSupport η →
        Integrable (I G₁ F (cut η)) μ ∧ (∫ p, I G₁ F (cut η) p ∂μ) = 0) :
      Integrable (I G₁ F V) μ ∧ (∫ p, I G₁ F V p ∂μ) = 0 ∧
        inner ℝ G₁ gV = inner ℝ F qV := by
    let f := I G₁ F V
    have ha := L2.integrable_inner (𝕜 := ℝ) G₁ gV
    have hb' := L2.integrable_inner (𝕜 := ℝ) F qV
    have he₀ : (fun p => inner ℝ (G₁ p) (gV p) - inner ℝ (F p) (qV p)) =ᵐ[μ] f := by
      filter_upwards [hgV,hzV] with p hp hq
      change inner ℝ (G₁ p) (gV p) - inner ℝ (F p) (qV p) = _
      rw [hp,hq]
    have hf : Integrable f μ := (ha.sub hb').congr he₀
    let size := fun p : P => ‖G₁ p‖ * (2 * Bv)
    have hs₂ : Integrable (fun p : P => size p ^ 2) μ := by
      simp only [size,mul_pow]
      exact (Lp.memLp G₁).norm.integrable_sq.mul_const _
    let flux := fun (q : P) (i : Fin 4) => φ q * inner ℝ (G₁ q) (drift i q)
    have hy (q : P) (i : Fin 4) : |flux q i| ≤ φ q * size q := by
      unfold flux size
      rw [abs_mul, abs_of_pos (hPos q)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hdLe i q) (norm_nonneg _))) (hPos q).le
    have hdone : (∫ q, f q ∂μ) = 0 := by
      refine physicalCutoff S hS hTan hφ f size hf hs₂ hφ2
        (fun q => mul_nonneg (norm_nonneg _) (by positivity)) hPos
        (fun _ _ => ⟨1,zero_le_one,fun q _ => (hW.1.2.1 q).2⟩) flux hy ?_
      intro η hη hcη dFlux
      have he : I G₁ F (cut η) = fun q => η q * f q + dFlux q := by
        funext q
        dsimp only [dFlux,f,I,flux]
        rw [hProd η hη q,hC0]
        simp only [real_inner_smul_right,inner_add_right,inner_sum,Finset.mul_sum]
        have ht₁ (t x : ℝ) : φ q * (t * x) = t * (φ q * x) := mul_left_comm _ _ _
        simp only [mul_add, Finset.mul_sum]
        have hs₃ :
            (∑ i : Fin 4, φ q * (mvfderiv (𝓡 4) η q (metricFrame g q i) *
              inner ℝ (G₁ q) (drift i q))) =
            (∑ i : Fin 4, mvfderiv (𝓡 4) η q (metricFrame g q i) *
              (φ q * inner ℝ (G₁ q) (drift i q))) :=
          Finset.sum_congr rfl (fun i _ => ht₁ _ _)
        rw [hs₃]
        ring
      have hηv := ht η hη hcη
      rw [he] at hηv
      exact hηv
    refine ⟨hf,hdone,?_⟩
    rw [← integral_congr_ae he₀, integral_sub ha hb'] at hdone
    rw [L2.inner_def,L2.inner_def]
    exact sub_eq_zero.mp hdone
  constructor
  · let Vφ : T := fun p => φ p • V p
    have hvφ : SmoothTensor ad Vφ := original_smooth_scalar_mul_tensor E J _ hφ 0 V hv
    have hreadV (p : P) : read0 Vφ p = φ p • coef V p := by
      rw [hZero]
      exact map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b) _ _
    have hmV : MemLp (read0 Vφ) 2 μ := (memLp_congr_ae
      (Eventually.of_forall fun p => (hreadV p).symm)).mp hwV
    obtain ⟨v₀,_,_,_,hv₀,_,_,_⟩ :=
      OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure
        S Vφ hvφ hmV
    let y : Y := ⟨v₀.val,show v₀.val ∈ (Y : Set (Jet 0)) from hY.symm ▸ v₀.property⟩
    have hy : zeroY y = qV := by
      have hyp : zeroY y = hmV.toLp (read0 Vφ) := hv₀
      rw [hyp]
      have hh : read0 Vφ =ᵐ[μ] (fun q => φ q • coef V q) := Eventually.of_forall hreadV
      exact Lp.ext (hmV.coeFn_toLp.trans (hh.trans hwV.coeFn_toLp.symm))
    obtain ⟨s,f,hf,he⟩ := finiteAxisQuotient yJ hJne y
    let z : X × ℝ := inv.symm f
    let D : Lp GradF 2 μ := Dp (lower z.1) + z.2 • Gc true
    have hD (v : H) : inner ℝ D (Dm v) = inner ℝ (zeroY f.val) (v.val.ofLp 0) := by
      have hval : zeroY f.val = zeroY (L z.1) + z.2 • zeroY (col true 1) := by
        have hh : L z.1 + col true z.2 = f.val := hInv.2.1 f
        have hmul : col true z.2 = z.2 • col true 1 := by
          rw [← map_smul,smul_eq_mul,mul_one]
        rw [hmul] at hh
        rw [← hh]
        rfl
      unfold D
      rw [hval,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left]
      exact congrArg₂ (· + ·) (hGreen z.1 v).symm
        (congrArg (z.2 * ·) (hFlux true v))
    have hcut (η : P → ℝ) (hη : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η)
        (hcη : HasCompactSupport η) :
        Integrable (I D (zeroY f.val) (cut η)) μ ∧ (∫ p, I D (zeroY f.val) (cut η) p ∂μ) = 0 := by
      let U : T := fun p => φ p • cut η p
      let Kc : Set (Completion.Ambient disk) := (Subtype.val : P → Completion.Ambient disk) '' tsupport η
      have hKamb : IsCompact Kc := (show IsCompact (tsupport η) from hcη).image continuous_subtype_val
      have hoff (p : P) (hp : p ∉ tsupport η) : U p = 0 := by
        dsimp only [U,cut]
        rw [image_eq_zero_of_notMem_tsupport hp]
        exact (smul_smul (φ p) (0 : ℝ) (V p)).trans
          ((congrArg (fun t : ℝ => t • V p) (mul_zero (φ p))).trans (zero_smul ℝ (V p)))
      have hKa (p : P) (hp : p.val ∉ Kc) : U p = 0 :=
        hoff p (fun h => hp ⟨p,h,rfl⟩)
      have hUs : SmoothTensor ad U :=
        original_smooth_scalar_mul_tensor E J _ hφ 0 (cut η)
          (original_smooth_scalar_mul_tensor E J _ hη 0 V hv)
      have hor : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 U :=
        compact_support_is_orbifold_smooth S (tsupport η) (show IsCompact (tsupport η) from hcη) U hUs hoff
      obtain ⟨c,hd⟩ :=
        OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
          S hS hAdj hTan U Kc hKamb hKa hUs hor
      let a : Core₁ := ⟨⟨c.val.val,c.val.property.1,
        fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
      have hu : a.val.val = U := hd
      have hh : jet₁ a ∈ H := by
        change jet₁ a ∈ (H : Set (Jet 1))
        rw [hH]
        exact subset_closure (mem_range_self a)
      let v : H := ⟨jet₁ a,hh⟩
      have hv0 : (fun p : P => v.val.ofLp 0 p) =ᵐ[μ] read0 a.val.val :=
        (show MemLp (read0 a.val.val) 2 μ from a.val.property.2 (0 : Fin 2)).coeFn_toLp
      have hp0 : (fun q => (φ q)⁻¹ • a.val.val q) = cut η := by
        rw [hu]; funext q; exact inv_smul_smul₀ (hNe q) _
      have he₁ : (fun q => inner ℝ (D q) (Dm v q) - inner ℝ (zeroY f.val q) (v.val.ofLp 0 q)) =ᵐ[μ]
          I D (zeroY f.val) (cut η) := by
        filter_upwards [hv0,hReads a v rfl] with q hq hq'
        have ha : Dm v q = φ q • grad (cut η) q := by
          rw [← hp0]; exact hq'.2
        have hb₀ : v.val.ofLp 0 q = φ q • coef (cut η) q := by
          change v.val.ofLp 0 q = read0 a.val.val q at hq
          rw [hq,hu,hZero]
          exact map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b) _ _
        dsimp only [I]
        rw [ha,hb₀]
      have hd₁ := L2.integrable_inner (𝕜 := ℝ) D (Dm v)
      have hd₂ := L2.integrable_inner (𝕜 := ℝ) (zeroY f.val) (v.val.ofLp 0)
      refine ⟨(hd₁.sub hd₂).congr he₁,?_⟩
      rw [← integral_congr_ae he₁,integral_sub hd₁ hd₂,← L2.inner_def,← L2.inner_def,hD,sub_self]

    have hpair : inner ℝ D gV = ‖zeroY f.val‖^2 := by
      have zeroInner (v v' : Y) : inner ℝ (zeroY v) (zeroY v') = inner ℝ v v' := by
        change _ = inner ℝ v.val v'.val
        rw [PiLp.inner_apply, Fin.sum_univ_one]
      rw [(hTest D (zeroY f.val) hcut).2.2,← hy,zeroInner,he]
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,zeroInner]
    have hDn : ‖D‖ ≤ bound * ‖zeroY f.val‖ := by
      have hz : ‖z‖ ≤ B * ‖f‖ := hB.2.2 f
      have hfn : ‖f‖ = ‖zeroY f.val‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖f.val.val‖^2 = _
        rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_one]
      rw [hfn] at hz
      calc
        ‖D‖ ≤ ‖Dp (lower z.1)‖ + ‖z.2 • Gc true‖ := norm_add_le _ _
        _ ≤ ‖Dp.comp lower‖ * ‖z‖ + ‖Gc true‖ * ‖z‖ := by
          refine add_le_add (((Dp.comp lower).le_opNorm z.1).trans
            (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg (Dp.comp lower)))) ?_
          rw [norm_smul,mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _)
        _ = (‖Dp.comp lower‖ + ‖Gc true‖) * ‖z‖ := (add_mul _ _ _).symm
        _ ≤ bound * ‖zeroY f.val‖ := by
          unfold bound
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hR := testEnergyBound (zeroY f.val) D gV bound hBound hDn hpair
    have hEnergy : ‖gV‖^2 ≤ ∫ q, energy V q ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) gV gV) hV.2.2 ?_
      filter_upwards [hgV] with q hq
      change inner ℝ (gV q) (gV q) ≤ _
      rw [real_inner_self_eq_norm_sq,hq,norm_smul,← heGrad q]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact (mul_le_mul_of_nonneg_right (hφBound q) (norm_nonneg _)).trans_eq (one_mul _)
    have hreadf : (fun q => inner ℝ (zeroY f.val q) (zeroY f.val q)) =ᵐ[μ]
        fun q : P => φ q^2 * ‖V q 0 - s • j q 0‖^2 := by
      let yj₀ : Lp Z 2 μ := zeroY yJ
      have hvf : zeroY f.val = qV - s • yj₀ := by rw [hf,← hy] <;> rfl
      let dif : T := fun q => V q - s • j q
      rw [hvf]
      filter_upwards [Lp.coeFn_sub qV (s • yj₀),Lp.coeFn_smul s yj₀,hAxis,hzV]
        with q hsub hsm hax hq
      have hcfd : (qV - s • yj₀) q = φ q • coef dif q := by
        change yj₀ q = φ q • coef j q at hax
        rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,hax,hq,smul_comm s (φ q),← smul_sub]
        have h : coef dif q = coef V q - s • coef j q := by
          dsimp only [coef,dif]
          rw [map_sub,map_smul]
        rw [h]
      rw [real_inner_self_eq_norm_sq,hcfd,norm_smul,hzNorm,mul_pow,Real.norm_eq_abs,sq_abs]
      rfl
    refine ⟨s,(L2.integrable_inner (𝕜 := ℝ) (zeroY f.val) (zeroY f.val)).congr hreadf,?_⟩
    rw [← integral_congr_ae hreadf,← L2.inner_def,real_inner_self_eq_norm_sq]
    exact hR.trans (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _))
  · intro A₀ hback a hslice
    obtain ⟨w,hw,hw0,ha⟩ := hslice
    let Q := iso.toContinuousLinearEquiv.toContinuousLinearMap
    let D : Lp GradF 2 μ := Q.compLpL 2 μ (w.1.ofLp 0)
    have hRow (U : T) (hU : SmoothTensor ad U) : I D 0 U =ᵐ[μ] row a U := by
      filter_upwards [Q.coeFn_compLpL (w.1.ofLp 0),ha,Lp.coeFn_zero Z 2 μ] with p hp hp₁ hp₀
      change inner ℝ (D p) (φ p • grad U p) - inner ℝ ((0 : Lp Z 2 μ) p) _ = _
      have hD : φ p • D p = iso (One p (a p)) := by
        rw [hp₁,map_smul]
        exact congrArg (φ p • ·) hp
      change (0 : Lp Z 2 μ) p = (0 : Z) at hp₀
      rw [hp₀,inner_zero_left,sub_zero,real_inner_smul_right,← real_inner_smul_left,
        hD,hGrad U hU,LinearIsometryEquiv.inner_map_map,hOne]
      exact Finset.sum_congr rfl (fun i _ => congrArg (inner ℝ _) (hDiff U hU p i))
    have hcut (η : P → ℝ) (hη : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η)
        (hcη : HasCompactSupport η) :
        Integrable (I D 0 (cut η)) μ ∧ (∫ p, I D 0 (cut η) p ∂μ) = 0 := by
      let W := cut η
      have hsW : SmoothTensor ad W := original_smooth_scalar_mul_tensor E J _ hη 0 V hv
      have hK : IsCompact (closure {p : P | W p 0 ≠ 0}) := by
        refine (show IsCompact (tsupport η) from hcη).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (isClosed_tsupport _))
        intro p hp
        by_contra hn
        apply hp
        change η p • V p 0 = 0
        rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
      have hweak := (OriginalClosedCoulombGraphHasItsActualPhysicalWeakTests.the_actual_closed_coulomb_graph_has_its_physical_weak_tests
        S hS hφ hW.1.2.1 A₀ β hback w hw a ha W hsW hK).2.2 hw0
      have hder (p : P) (i : Fin 4) :
          Dref.val (fun q => W q 0) p (metricFrame g p i) -
            originalAdjointCommutator (E.Fiber p) (W p 0) (β p ![metricFrame g p i]) =
            d W p i := by
        let v := metricFrame g p i
        let ξ : ASDAdjoint.Section E := fun q => W q 0
        let U := ASDAdjoint.AdjointFiber.toEnd _ (W p 0)
        let T₁ := ASDAdjoint.AdjointFiber.toEnd _ (β p (fun _ => v))
        have hd : ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ p v) -
            ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ p v) = T₁.comp U - U.comp T₁ :=
          originalNativeAdjoint_difference_on_smoothSection S β DA ξ
            (original_smooth_scalar_tensor_has_smooth_native_section E J W hsW) p v
        have hvec : (![v] : Fin 1 → Tan p) = fun _ => v := by funext n; fin_cases n; rfl
        have hc₁ : ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator (E.Fiber p)
            (W p 0) (β p ![v])) = U.comp T₁ - T₁.comp U := by
          rw [hvec]
          apply ContinuousLinearMap.ext
          intro z
          rw [original_adjoint_commutator_toEnd_apply]
          rfl
        apply Subtype.ext
        change ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ p v) -
          ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator (E.Fiber p) (W p 0)
            (β p ![v])) = ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ p v)
        rw [hc₁,sub_eq_iff_eq_add.mp hd]
        abel
      have heq : (fun p => ∑ i : Fin 4, inner ℝ (a p ![metricFrame g p i])
          (Dref.val (fun q => W q 0) p (metricFrame g p i) -
            originalAdjointCommutator (E.Fiber p) (W p 0) (β p ![metricFrame g p i]))) =
            row a W := by
        funext p
        exact Finset.sum_congr rfl (fun i _ => congrArg (inner ℝ _) (hder p i))
      have he' := (hRow W hsW).symm
      rw [← heq] at he'
      exact ⟨hweak.1.congr he',(integral_congr_ae he'.symm).trans hweak.2⟩
    have ht := hTest D 0 hcut
    exact ⟨ht.1.congr (hRow V hv),(integral_congr_ae (hRow V hv).symm).trans ht.2.1⟩


open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests.the_same_physical_inverse_controls_both_actual_decaying_slice_tests, [(``KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects.the_same_actual_low_scalar_and_its_extension_have_closed_ranges_and_the_exact_two_and_one_defects, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing.the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing, 19),
      (``KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux.the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout, 25),
      (``physicalCutoff, 19),
      (``KnotHolonomy.ProofExecution20261113.OriginalClosedCoulombGraphHasItsActualPhysicalWeakTests.the_actual_closed_coulomb_graph_has_its_physical_weak_tests, 18),
      (``originalNativeAdjoint_difference_on_smoothSection, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets, 13),
      (``compact_support_is_orbifold_smooth, 10),
      (``fourFrameBound, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value, 14),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_has_smooth_native_section, 4),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_unweighted_native_smooth_jet_is_original_CFC_readout, 10)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3142 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3142 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3142_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3142 unexpected axioms {decl} {axs}"
    logInfo m!"B3142_STD3 {decl} {axs}"

#print axioms the_same_physical_inverse_controls_both_actual_decaying_slice_tests
end KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
