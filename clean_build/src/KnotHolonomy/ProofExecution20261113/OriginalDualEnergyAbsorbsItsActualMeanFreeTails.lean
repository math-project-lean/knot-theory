import KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
import KnotHolonomy.ProofExecution20261113.OriginalReciprocalScalarEquationHasItsActualMultiplierTest
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalDelayedDualEnergyChoosesItsOwnPlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder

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

local instance (priority := high) actualAbsorptionBorelMain
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalDualEnergyAbsorbsItsActualMeanFreeTails

universe u

open private delayedScalarProfile frameDriftBound from KnotHolonomy.ProofExecution20261113.OriginalDelayedDualEnergyChoosesItsOwnPlateau

private theorem frameYoung (w d z r v : ℝ) (hw : 0 ≤ w)
    (h : -v ≤ 4 * d * w * z * r) :
    (-2) * v ≤ w * (16 * d^2 * z^2 + r^2) := by
  nlinarith only [h,mul_nonneg hw (sq_nonneg (4*d*z-r))]

private theorem onOneSlice {X : Type*} [MeasurableSpace X] (m : Measure X)
    (d C w : ℝ) (hw : 0 ≤ w) (z r f g : X → ℝ)
    (hz : Integrable z m) (hr : Integrable r m) (hg : Integrable g m)
    (ha : (integral m z) ≤ 4*C ^ 2 * (integral m r))
    (hf : ∀ x, f x = w * r x)
    (hy : ∀ x, (-2) * g x ≤ w * (16*d^2 * z x + r x)) :
    (-2) * (integral m g) ≤ (1+(8*d*C)^2) * (integral m f) := by
  have he : (integral m f) = w * (integral m r) := by
    rw [funext hf,integral_const_mul]
  have hi : Integrable (fun x => 16*d^2 * z x) m := hz.const_mul _
  have hu := integral_mono (hg.const_mul (-2)) ((hi.add hr).const_mul w) hy
  change (∫ x, (-2) * g x ∂m) ≤ (∫ x, w * (16*d^2 * z x + r x) ∂m) at hu
  rw [integral_const_mul,integral_const_mul,integral_add hi hr,integral_const_mul] at hu
  rw [he]
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16*d^2)) (le_refl (integral m r))) hw).trans
      (by apply le_of_eq; ring))

private theorem pushSlices {X I P : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSpace P] (m : Measure X) (l : Measure I) [SigmaFinite m] [SigmaFinite l]
    (μ : Measure P) (s : Set P) (c : X × I → P) (hc : Measurable c)
    (hvol : Measure.map c (m.prod l) = μ.restrict s) (b : ℝ)
    (f g : P → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hslice : ∀ᵐ t ∂l, Integrable (fun x => g (c (x,t))) m →
      (-2)*(∫ x, g (c (x,t)) ∂m) ≤ b * (∫ x, f (c (x,t)) ∂m)) :
    (-2)*(∫ p in s, g p ∂μ) ≤ b * (∫ p in s, f p ∂μ) := by
  have hm (a : P → ℝ) (ha : Integrable a μ) :
      Integrable a (Measure.map c (m.prod l)) := by
    rw [hvol]
    exact ha.integrableOn
  have Hf := hm f hf
  have Hg := hm g hg
  have hf' := (integrable_map_measure Hf.aestronglyMeasurable hc.aemeasurable).mp Hf
  have hg' := (integrable_map_measure Hg.aestronglyMeasurable hc.aemeasurable).mp Hg
  rw [← hvol,integral_map hc.aemeasurable Hg.aestronglyMeasurable,
    integral_map hc.aemeasurable Hf.aestronglyMeasurable,
    integral_prod_symm (fun x => g (c x)) hg',integral_prod_symm (fun x => f (c x)) hf',
    ← integral_const_mul (-2:ℝ), ← integral_const_mul b]
  refine integral_mono_ae (hg'.integral_prod_right.const_mul _) (hf'.integral_prod_right.const_mul _) ?_
  filter_upwards [hslice,hg'.prod_left_ae] with t ht hgt
  exact ht hgt

private theorem absorbPair {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (R : Bool → Set P) (hd : Disjoint (R false) (R true)) (ht : MeasurableSet (R true))
    (d : Bool → ℝ) (C : ℝ) (hC : 0 < C) (hδ : ∀ e, 0 < d e)
    (hgap : ∀ e, 8*d e*C < 1)
    (f g : P → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hp : ∀ p, 0 ≤ f p)
    (hbody : ∀ p, (∀ e, p ∉ R e) → g p = 0)
    (heq : (∫ p, f p ∂μ) = -(∫ p, g p ∂μ))
    (hends : ∀ e, (-2)*(∫ p in R e, g p ∂μ) ≤ (1+(8*d e*C)^2) * (∫ p in R e, f p ∂μ)) :
    (∫ p, f p ∂μ) = 0 := by
  let k := fun e => 1 + (8*d e*C)^2
  let K := max (k false) (k true)
  have hK : 0 ≤ K := le_trans (by dsimp [k]; positivity : 0 ≤ k false) (le_max_left _ _)
  have hk (e : Bool) : k e < 2 := by
    have he : 0 < 8*d e*C := mul_pos (mul_pos (by norm_num) (hδ e)) hC
    have hs := pow_lt_pow_left₀ (hgap e) he.le (show (2:ℕ) ≠ 0 by decide)
    unfold k
    rw [one_pow] at hs
    linarith only [hs]
  have hk' : K < 2 := max_lt (hk false) (hk true)
  have hpair (e : Bool) : (-2)*(∫ p in R e, g p ∂μ) ≤ K * (∫ p in R e, f p ∂μ) := by
    refine (hends e).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hp))
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _
  have he : (∫ p in R false ∪ R true, g p ∂μ) = ∫ p, g p ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p h
    exact hbody p (fun e => by cases e; exact fun h' => h (.inl h'); exact fun h' => h (.inr h'))
  have hl : (∫ p in R false ∪ R true, f p ∂μ) ≤ ∫ p, f p ∂μ :=
    setIntegral_le_integral hf (Eventually.of_forall hp)
  rw [setIntegral_union hd ht hg.integrableOn hg.integrableOn] at he
  rw [setIntegral_union hd ht hf.integrableOn hf.integrableOn] at hl
  have hb : 2*(∫ p, f p ∂μ) ≤ K*(∫ p, f p ∂μ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hK)
    rw [mul_add]
    linarith only [heq,he,hpair false,hpair true]
  apply le_antisymm _ (integral_nonneg hp)
  exact le_of_not_gt (fun h => (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hk' h))

theorem the_same_actual_dual_has_one_physical_candidate_whose_slice_bounds_kill_the_gradient :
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
  ∃ w : P → ℝ, good w ∧ (∀ p : P, 0 < w p) ∧
    (∀ p : P, time p ≤ τ → α w p = 1 ∧ «ω» w p = 0) ∧
    (∀ e, ∀ p q : P, p ∈ R e → q ∈ R e → τ < time p → time p = time q → w p = w q) ∧
  ∃ (Dp Dm : H →L[ℝ] Lp GradF 2 μ), reads Dp Dm ∧
  ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
  ∀ y : Y, y ∈ L.rangeᗮ → (∀ e, inner ℝ y (col e 1) = 0) →
  ∃ (h : H) (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P))
      (a : Bool → ℝ),
    Candidate Dp Dm y h cyl a ∧
    (Slices Dm h cyl a → (∫ p, w p * ‖Dm h p‖ ^ 2 ∂μ) = 0 ∧ Dm h = 0) := by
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
  have hτ : 4 ≤ τ := le_trans (by norm_num) h5
  let dt := fun (p : P) (i : Fin 4) =>
    mvfderiv (𝓡 4) time p (CovariantSobolev.metricFrame g p i)
  let cut := fun t : ℝ => ∫ s in (4 : ℝ)..t, Real.smoothTransition (s - 4)
  let ramp := fun (e : Bool) (p : P) =>
    @ite ℝ (p ∈ R e) (Classical.propDecidable _) (cut (time p)) 0
  let w₄ := fun p : P => ((φ p)⁻¹ * (φ p)⁻¹) *
    Real.exp (-2 * (S.delta false * ramp false p + S.delta true * ramp true p))
  obtain ⟨hw₄,⟨B,hB,hb₄⟩,_,hpos₄,hsmall₄,hbody₄,hends,_⟩ :=
    OriginalTrueEndReciprocalWeightTestsItsActualLowEquation.the_same_actual_low_equation_uses_the_true_two_end_clipped_reciprocal_weight
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφpos (p : P) : 0 < φ p := (hW.1.2.1 p).1
  have hδ (e : Bool) : 0 < S.delta e := hW.1.2.2.1 e trivial
  have hcut (t : ℝ) (h4 : 4 ≤ t) (ht : t ≤ τ) : cut t ≤ cut τ := by
    have hcont : Continuous (fun s : ℝ => Real.smoothTransition (s-4)) :=
      Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    exact intervalIntegral.integral_mono_interval le_rfl h4 ht
      (Filter.Eventually.of_forall (fun s => Real.smoothTransition.nonneg (s-4)))
      (hcont.intervalIntegrable 4 τ)
  let Eτ := fun e : Bool => Real.exp (-2 * S.delta e * cut τ)
  let threshold := min 1 (min (Eτ false) (Eτ true))
  have hThreshold : 0 < threshold := lt_min zero_lt_one (lt_min (Real.exp_pos _) (Real.exp_pos _))
  have hThreshold1 : threshold ≤ 1 := min_le_left _ _
  have hThresholde (e : Bool) : threshold ≤ Eτ e := by
    refine (min_le_right _ _).trans ?_
    cases e
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hατ (p : P) (hp : time p ≤ τ) : threshold ≤ α w₄ p := by
    rcases le_or_gt (time p) 4 with hlo|hhi
    · exact hThreshold1.trans (hsmall₄ p hlo).1.ge
    by_cases ha : ∃ e, p ∈ R e
    · obtain ⟨e,he⟩ := ha
      have heq : α w₄ p = Real.exp (-2 * S.delta e * cut (time p)) := (hends e p he).1
      rw [heq]
      exact (hThresholde e).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (hcut _ hhi.le hp) (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hδ e).le)))
    · exact hThreshold1.trans (hbody₄ p (fun e h => ha ⟨e,h⟩)).1.ge
  obtain ⟨F,J₀,k,CJ,hC,hJ,hk,hprop,hcap⟩ := delayedScalarProfile threshold hThreshold
  let a := α w₄
  let w := fun p : P => w₄ p * J₀ (a p)
  have ha (p : P) : 0 < a p := mul_pos (mul_pos (hφpos p) (hφpos p)) (hpos₄ p)
  have hQ (p : P) := hprop (a p) (ha p)
  have hapos (p : P) : 0 < w p := mul_pos (hpos₄ p) (hQ p).2.1
  have haSm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a := (hφ.mul hφ).mul hw₄.1
  have hw : good w := by
    refine ⟨hw₄.1.mul (hJ.contMDiff.comp haSm),?_⟩
    intro s C₀ U
    obtain ⟨f,hf,hfr,hfd,_⟩ := hReg.2.2.2 s
    obtain ⟨v,hv,hvr,hvd⟩ := hw₄.2 s
    refine ⟨fun z => v z * J₀ ((f z * f z) * v z),
       hv.mul (hJ.comp_contDiffOn ((hf.mul hf).mul hv)),?_,?_⟩
    · intro z
      exact congrArg₂ (fun x y : ℝ => x * J₀ ((y * y) * x)) (hvr z) (hfr z)
    · intro l z hz
      exact congrArg₂ (fun x y : ℝ => x * J₀ ((y * y) * x)) (hvd l z hz) (hfd l z hz)
  have hα : α w = F ∘ a := by
    funext p
    exact (mul_assoc _ _ _).symm.trans (hQ p).1.symm
  have hkω (p : P) : «ω» w p = k (a p) • «ω» w₄ p := by
    funext i
    let v := metricFrame g p i
    have hd : mvfderiv (𝓡 4) (F ∘ a) p v = k (a p) * mvfderiv (𝓡 4) a p v := by
      have h := (hk (a p)).hasFDerivAt
      refine (mvfderiv_comp_apply p h.differentiableAt.mdifferentiableAt
        (haSm.contMDiffAt.mdifferentiableAt (by simp)) v).trans ?_
      rw [mvfderiv_eq_fderiv,h.fderiv]
      change mvfderiv (𝓡 4) a p v * k (a p) = _
      exact mul_comm _ _
    change ((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) (α w) p v =
      k (a p) * (((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) a p v)
    rw [hα,hd,mul_left_comm]
  have hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B := by
    refine ⟨B * CJ,mul_nonneg hB hC.le,fun p => ?_⟩
    obtain ⟨_,hpos,hkn,hkJ,hJC⟩ := hQ p
    constructor
    · change ‖w₄ p * J₀ (a p)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (J₀ _),abs_of_pos hpos]
      exact mul_le_mul (hb₄ p).1 hJC hpos.le hB
    · rw [hkω,norm_smul,mul_comm,Real.norm_eq_abs (k _),abs_of_nonneg hkn]
      exact mul_le_mul (hb₄ p).2 (hkJ.trans hJC) hkn hB
  have hflat (p : P) (hp : threshold ≤ a p) : α w p = 1 ∧ «ω» w p = 0 := by
    obtain ⟨he,hz⟩ := hcap (a p) hp
    rw [hα,Function.comp_apply,hkω,hz,zero_smul]
    exact ⟨he,rfl⟩
  have hsmall := fun p ht => hflat p (hατ p ht)
  have hbody := fun p hp => hflat p (hThreshold1.trans (hbody₄ p hp).1.ge)
  have hend (e : Bool) (p : P) (hp : p ∈ R e) (_ : τ < time p) (i : Fin 4) :
      |«ω» w p i| ≤ 2 * S.delta e * w p := by
    obtain ⟨hdt,hd⟩ := (hends e p hp).2.2 i
    have h0 : |«ω» w₄ p i| ≤ 2 * S.delta e * w₄ p := by
      have heq : «ω» w₄ p i = -2 * S.delta e * w₄ p * Real.smoothTransition (time p - 4) * dt p i := hd
      rw [heq]
      exact frameDriftBound _ _ _ _ (hδ e) (hpos₄ p) hdt
    obtain ⟨_,_,hkn,hkJ,_⟩ := hQ p
    rw [hkω, Pi.smul_apply, smul_eq_mul,abs_mul,abs_of_nonneg hkn]
    refine (mul_le_mul_of_nonneg_left h0 hkn).trans ?_
    rw [mul_comm (k _),mul_assoc (2 * S.delta e)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkJ (hpos₄ p).le)
      (mul_nonneg (by norm_num) (hδ e).le)
  let wTime := fun (e : Bool) (t : ℝ) =>
    Real.exp (2 * S.delta e * (5 - cut 5)) * J₀ (Real.exp (-2 * S.delta e * cut t))
  have hwr (e : Bool) (p : P) (hp : p ∈ R e) (hl : τ < time p) :
      w p = wTime e (time p) := by
    exact congrArg₂ (· * ·) ((hends e p hp).2.1 (h5.trans hl.le))
      (congrArg J₀ (hends e p hp).1)
  have hrad (e : Bool) (p q : P) (hp : p ∈ R e) (hq : q ∈ R e) (hl : τ < time p)
      (he : time p = time q) : w p = w q := by
    rw [hwr e p hp hl,hwr e q hq (he ▸ hl),he]
  refine ⟨w,hw,hapos,hsmall,hrad,?_⟩
  obtain ⟨lower,Dp,Dm,_,hd,hr,hg,ht⟩ :=
    OriginalReciprocalScalarEquationHasItsActualMultiplierTest.the_same_conjugate_green_gradients_test_the_actual_full_axis_reciprocal_multiplier
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  refine ⟨Dp,Dm,hr,?_⟩
  intro col hcol y hy horth
  obtain ⟨u,cyl,v,hzero,hu,hweak,hc,hTime,hVol,_,hbefore,hrest,hbound,hmean,hfi,hgi,heq⟩ :=
    OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift.the_same_centered_energy_works_past_any_later_true_plateau
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom
      τ hτ w hw hb hapos hsmall hbody hend col hcol L hL lower Dp Dm hd hr hg
      (fun h hh => ht h hh w hw hb) y hy horth
  refine ⟨u,cyl,v,⟨hzero,hu,hweak,hc,hTime,hVol,hmean⟩,?_⟩
  intro hsl
  obtain ⟨U,readTime,_,hU,hdis,hopen,_,_,_,_,_,_,_,_,_,hbox,Kb,hKb,hband⟩ :=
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
  let mulOp := fun (p : P) (z : Z) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (scalarFirstJetProductLower ASDDomains.coefficientDimension («ω» w p) z)
  let f := fun p : P => w p * ‖Dm u p‖ ^ 2
  let dr := fun p : P => inner ℝ (mulOp p (center u v p)) (Dm u p)
  have hp (p : P) : 0 ≤ f p := mul_nonneg (hapos p).le (sq_nonneg _)
  have hbody0 (p : P) (hh : ∀ e, p ∉ R e) : dr p = 0 := by
    have hz : mulOp p (center u v p) = 0 := hrest p hh _
    change inner ℝ (mulOp p (center u v p)) (Dm u p) = 0
    rw [hz,inner_zero_left]
  have hE : (∫ p, f p ∂μ) = 0 := by
    refine absorbPair μ R hdis (hopen true).measurableSet S.delta C hC0 hδ hgap f dr hfi hgi hp hbody0 heq ?_
    intro e
    letI : IsFiniteMeasure (baseVol e) := hfinite e
    let c : Cyl e → P := fun z => (cyl e z).val
    have hcont : Continuous c := continuous_subtype_val.comp (cyl e).continuous
    refine pushSlices (baseVol e) timeVol μ (R e) c hcont.measurable (hVol e)
      (1 + (8*S.delta e*C)^2) f dr hfi hgi ?_
    filter_upwards [hsl e] with t ht'
    intro hdi
    rcases le_or_gt t.val τ with hsmallt|hl
    · have hz (x : Base e) : dr (c (x,t)) = 0 := by
        let p := c (x,t)
        have hb' : time p ≤ τ := (hTime e (x,t)).le.trans hsmallt
        have hzz : mulOp p (center u v p) = 0 := hbefore p hb' _
        change inner ℝ (mulOp p (center u v p)) (Dm u p) = 0
        rw [hzz,inner_zero_left]
      rw [funext hz,integral_zero,mul_zero]
      exact mul_nonneg (by positivity) (integral_nonneg (fun x => hp _))
    obtain ⟨hz,hr',ha'⟩ := ht' hl
    have hcst (x : Base e) : w (c (x,t)) = wTime e t.val :=
      (hwr e _ (cyl e (x,t)).property (hl.trans_eq (hTime e (x,t)).symm)).trans
        (congrArg (wTime e) (hTime e (x,t)))
    have hwpos : 0 ≤ wTime e t.val := by
      have heQ := (hprop (Real.exp (-2 * S.delta e * cut t.val)) (Real.exp_pos _)).2.1
      exact mul_nonneg (Real.exp_pos _).le heQ.le
    refine onOneSlice (baseVol e) (S.delta e) C (wTime e t.val) hwpos
      (fun x => ‖center u v (c (x,t))‖^2) (fun x => ‖Dm u (c (x,t))‖^2)
      (fun x => f (c (x,t))) (fun x => dr (c (x,t))) hz hr' hdi ha'
      (fun x => congrArg (· * ‖Dm u (c (x,t))‖^2) (hcst x)) ?_
    intro x
    rw [← hcst x]
    let p := c (x,t)
    refine frameYoung (w p) (S.delta e) ‖center u v p‖ ‖Dm u p‖ (dr p) (hapos p).le ?_
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm (mulOp p (center u v p)) (Dm u p)).trans
      (mul_le_mul_of_nonneg_right (hbound e p (cyl e (x,t)).property (center u v p)) (norm_nonneg _)))
  refine ⟨hE,?_⟩
  have hz : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hp hfi).mp hE
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [hz] with p he
  change w p * ‖Dm u p‖^2 = 0 at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hapos p).ne'))

end KnotHolonomy.ProofExecution20261113.OriginalDualEnergyAbsorbsItsActualMeanFreeTails
