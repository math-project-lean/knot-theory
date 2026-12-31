import KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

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

local instance (priority := high) actualDelayedWeightBorelFirst
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedDualEnergyChoosesItsOwnPlateau

universe u

private theorem frameDriftBound (d w t x : ℝ) (hd : 0 < d) (hw : 0 < w) (hx : |x| ≤ 1) :
    |(-2) * d * w * Real.smoothTransition t * x| ≤ 2 * d * w := by
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos hd,abs_of_pos hw,abs_of_nonneg (Real.smoothTransition.nonneg t)]
  have hb : 0 ≤ 2 * d * w := by positivity
  exact (mul_le_of_le_one_right
      (mul_nonneg hb (Real.smoothTransition.nonneg t)) hx).trans
    (mul_le_of_le_one_right hb (Real.smoothTransition.le_one t))

private theorem delayedScalarProfile (L : ℝ) (hL : 0 < L) :
    ∃ (F J g : ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ ∞ J ∧
      (∀ z, HasDerivAt F (g z) z) ∧
      (∀ z, 0 < z → F z = z * J z ∧ 0 < J z ∧ 0 ≤ g z ∧ g z ≤ J z ∧ J z ≤ b) ∧
      ∀ z, L ≤ z → F z = 1 ∧ g z = 0 := by
  let q := fun s : ℝ => 1 - Real.smoothTransition (2 * s / L - 1)
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const L).sub contDiff_const))
  have hqn (s) : 0 ≤ q s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hq1 (s) : q s ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hqm : Antitone q := by
    intro x y hxy
    exact sub_le_sub le_rfl (Real.smoothTransition.monotone (sub_le_sub
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 2)) hL.le) le_rfl))
  have hqlo (s) (hs : s ≤ L/2) : q s = 1 := by
    have h : 2 * s / L ≤ 1 := (div_le_iff₀ hL).2 (by linarith only [hs])
    exact (congrArg (fun z : ℝ => 1 - z) (Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr h))).trans (sub_zero _)
  have hqhi (s) (hs : L ≤ s) : q s = 0 := by
    have h : (2:ℝ) ≤ 2 * s / L := (le_div_iff₀ hL).2 (by linarith only [hs])
    exact (congrArg (fun z : ℝ => 1 - z) (Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 * s / L - 1 by linarith only [h]))).trans (sub_self _)
  let A := fun z : ℝ => ∫ s in (0 : ℝ)..z, q s
  have hApos (z) (hz : 0 < z) : 0 < A z := by
    apply intervalIntegral.integral_pos hz hq.continuous.continuousOn (fun s _ => hqn s)
    exact ⟨0,⟨le_rfl,hz.le⟩,by rw [hqlo 0 (by positivity)]; norm_num⟩
  let c := A L
  have hc : 0 < c := hApos _ hL
  let F := fun z => A z / c
  let g := fun z => q z / c
  have hder (z) : HasDerivAt F (g z) z :=
    (intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable 0 z)
      (hq.continuous.stronglyMeasurableAtFilter volume (𝓝 z)) hq.continuous.continuousAt).div_const c
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun z => (hder z).differentiableAt,?_⟩
    rw [show deriv F = g from funext (fun z => (hder z).deriv)]
    exact hq.div_const c
  let J := fun z : ℝ => if z = 0 then 1/c else F z / z
  have hJ : ContDiff ℝ ∞ J := by
    refine contDiff_iff_contDiffAt.mpr ?_
    intro x
    by_cases hx : x = 0
    · subst x
      refine (show ContDiffAt ℝ ∞ (fun _ : ℝ => 1/c) 0 from contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < L/2 by positivity)] with z hz
      have he : EqOn q (fun _ => (1:ℝ)) (uIcc 0 z) :=
        fun s hs => hqlo s (le_trans hs.2 (sup_le (by positivity) hz.le))
      have hae : A z = z := by
        change (∫ s in (0 : ℝ)..z, q s) = z
        rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,
          smul_eq_mul,sub_zero,mul_one]
      dsimp only [J,F]
      rw [hae]
      split_ifs with hez
      · rfl
      field_simp
    · have h0 : ContDiffAt ℝ ∞ (fun z => F z / z) x :=
        hF.contDiffAt.div contDiffAt_id hx
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hx] with z hz
      exact if_neg hz
  refine ⟨F,J,g,1/c,by positivity,hJ,hder,?_,?_⟩
  · intro z hz
    have hlo : z * q z ≤ A z := by
      have h := intervalIntegral.integral_mono_on hz.le
        (intervalIntegrable_const (μ := volume) (c := q z)) (hq.continuous.intervalIntegrable 0 z)
        (fun s hs => hqm hs.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    have hhi : A z ≤ z := by
      have h := intervalIntegral.integral_mono_on hz.le (hq.continuous.intervalIntegrable 0 z)
        (intervalIntegrable_const (μ := volume) (c := (1:ℝ))) (fun s _ => hq1 s)
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero,mul_one] at h
    rw [show J z = F z / z from if_neg hz.ne']
    have hp : 0 < F z := div_pos (hApos _ hz) hc
    refine ⟨(mul_div_cancel₀ _ hz.ne').symm,div_pos hp hz,
      div_nonneg (hqn z) hc.le,(le_div_iff₀ hz).2 ?_,(div_le_iff₀ hz).2 ?_⟩
    · change q z / c * z ≤ A z / c
      rw [div_mul_eq_mul_div,mul_comm (q z)]
      exact div_le_div_of_nonneg_right hlo hc.le
    · rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hhi hc.le
  · intro z hz
    have he : EqOn q (fun _ => (0:ℝ)) (uIcc L z) := by
      rw [uIcc_of_le hz]; exact fun s hs => hqhi s hs.1
    have h : A L + (∫ s in L..z, q s) = A z :=
      intervalIntegral.integral_add_adjacent_intervals
        (hq.continuous.intervalIntegrable 0 L) (hq.continuous.intervalIntegrable L z)
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero] at h
    change A z / c = 1 ∧ q z / c = 0
    rw [← h,hqhi _ hz,zero_div]
    exact ⟨div_self hc.ne',rfl⟩

theorem the_same_actual_cartan_energy_accepts_any_later_plateau :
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
  ∀ τ : ℝ, 4 ≤ τ →
  ∃ w : P → ℝ, good w ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B) ∧
    (∀ p : P, 0 < w p) ∧
    (∀ p : P, time p ≤ τ → α w p = 1 ∧ «ω» w p = 0) ∧
    (∀ p : P, (∀ e, p ∉ R e) → α w p = 1 ∧ «ω» w p = 0) ∧
    (∀ e, ∀ p ∈ R e, τ < time p → ∀ i, |«ω» w p i| ≤ 2 * S.delta e * w p) ∧
  let Tmul := fun (p : P) (v : Z) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (scalarFirstJetProductLower ASDDomains.coefficientDimension («ω» w p) v);
  let axis : Bool → P → Z := fun (e : Bool) (p : P) => (φ p * χ e p) • coef j p;
  let center := fun (h : H) (a : Bool → ℝ) (p : P) =>
    (show Z from h.val.ofLp 0 p) - (a false / (baseVol false).real Set.univ) • axis false p -
      (a true / (baseVol true).real Set.univ) • axis true p;
  let projection := fun (v : P → Z) (p : P) =>
    inner ℝ ((φ p)⁻¹ • v p) (coef j p);
  ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
  ∀ (lower : X →L[ℝ] H) (Dp Dm : H →L[ℝ] Lp GradF 2 μ),
    DenseRange lower → reads Dp Dm →
    (∀ (x : X) (h : H), inner ℝ (zeroY (L x)) (h.val.ofLp 0) = inner ℝ (Dp (lower x)) (Dm h)) →
    (∀ (h : H), (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) →
      ∀ z : H,
        Integrable (fun p => w p * inner ℝ (Dm z p) (Dm h p)) μ ∧
        Integrable (fun p => inner ℝ (Tmul p (z.val.ofLp 0 p)) (Dm h p)) μ ∧
        (∫ p, inner ℝ (w p • Dm z p + Tmul p (z.val.ofLp 0 p)) (Dm h p) ∂μ) = 0) →
  ∀ y : Y, y ∈ L.rangeᗮ → (∀ e, inner ℝ y (col e 1) = 0) →
  ∃ (h : H) (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P))
      (a : Bool → ℝ),
    zeroY y = h.val.ofLp 0 ∧ reads Dp Dm ∧
    (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) ∧
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), time (cyl e p).val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    (∀ p : P, 0 < w p) ∧
    (∀ (p : P), time p ≤ τ → ∀ v : Z, Tmul p v = 0) ∧
    (∀ (p : P), (∀ e, p ∉ R e) → ∀ v : Z, Tmul p v = 0) ∧
    (∀ e, ∀ p ∈ R e, ∀ v : Z, ‖Tmul p v‖ ≤ 4 * S.delta e * w p * ‖v‖) ∧
    (∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => projection (h.val.ofLp 0) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (h.val.ofLp 0) (cyl e (x,t)).val ∂baseVol e) = a e ∧
      Integrable (fun x : Base e => projection (center h a) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (center h a) (cyl e (x,t)).val ∂baseVol e) = 0) ∧
    Integrable (fun p => w p * ‖Dm h p‖ ^ 2) μ ∧
    Integrable (fun p => inner ℝ (Tmul p (center h a p)) (Dm h p)) μ ∧
    (∫ p, w p * ‖Dm h p‖ ^ 2 ∂μ) =
      -(∫ p, inner ℝ (Tmul p (center h a p)) (Dm h p) ∂μ) := by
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
  intro M H Core₁ jet₁ GradF grad reads good α «ω» time L hL τ hτ
  letI : BorelSpace P := ⟨rfl⟩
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
  obtain ⟨F,J₀,k,C,hC,hJ,hk,hprop,hcap⟩ := delayedScalarProfile threshold hThreshold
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
    refine ⟨B * C,mul_nonneg hB hC.le,fun p => ?_⟩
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
  refine ⟨w,hw,hb,hapos,hsmall,hbody,hend,?_⟩
  intro Tmul axis center projection col hcol lower Dp Dm hd hr hg ht y hy horth
  exact OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift.the_same_centered_energy_works_past_any_later_true_plateau
    S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom
    τ hτ w hw hb hapos hsmall hbody hend col hcol L hL lower Dp Dm hd hr hg ht y hy horth

end KnotHolonomy.ProofExecution20261113.OriginalDelayedDualEnergyChoosesItsOwnPlateau
