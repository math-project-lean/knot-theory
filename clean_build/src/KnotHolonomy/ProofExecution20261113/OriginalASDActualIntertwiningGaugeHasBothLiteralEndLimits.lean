import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDOutgoingNativeScalarGraphHasItsActualGap
import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit

noncomputable section
open Set hiding matrix
open Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.FullContracts20261013.CovariantSobolev (chartVector)
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
universe u v

private def exactType : Prop :=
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  ∀ (hGeom : S.GeometryConditions),
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let m := S.order;
  let first : Fin (m+1) := ⟨1, by
    have hm : 4 ≤ S.order := hGeom.order_admissible
    omega⟩;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref;
  let PHigh := fun (x : WW 1 m) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight x xv;
  let PLow := fun (x : S.Configuration) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x xv;
  let Gauge := S.Gauge;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let RW := ASDWeightedGauge.WeakJets E m;
  let NativeEndOneJet := CovariantSobolev.Tensor (n := 4) (V := V) 1;
  let zeta := ASDWeightedGauge.gaugeTensor E;
  let abc := ASDWeightedGauge.endCoefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let AdV := ASDAdjoint.Fiber E;
  let frameD := CovariantWeakSobolev.chartDomain (n := 4) F (V := V);
  let frameA := CovariantWeakSobolev.chartDomain (n := 4) ad (V := AdV);
  let go := fun (u : Gauge) (a : P) (l : Fin ASDWeightedGauge.endCoefficientDimension) =>
    CovariantWeakSobolev.tensorCoefficient F abc (zeta (gm u)) a Fin.elim0 l;
  let WJet := fun (u : Gauge) (T : RW) =>
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T;
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Cbase := ASDGeometry.endKnot (K := K) true;
    let Out := KnotHolonomy.Family.KnotComplement.Complement Cbase;
    let Cvol := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure Cbase (ν : ℝ);
    let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
    let CScalarL2 := Lp Color 2 Cvol;
    let EndH := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H Cbase (ν : ℝ);
    let Aout := S.boundary true;
    let EndT := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      Cbase hν z₀ Aout.val Aout.property.1 Aout.property.2;
    EndT.adjoint = EndT →
    ∀ (Vspec : Type v) [NormedAddCommGroup Vspec] [InnerProductSpace ℂ Vspec] [CompleteSpace Vspec]
      (ι : CScalarL2 →ₗᵢ[ℝ] EndH) (split : Vspec ≃ₗᵢ[ℝ] WithLp 2 (CScalarL2 × CScalarL2)),
      (∀ f : CScalarL2, (fun q : Out => ι f q) =ᵐ[Cvol]
        fun q => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.zeroFormInclusion (f q)) →
      (∀ f : Vspec, split ((Complex.I : ℂ) • f) =
        WithLp.toLp 2 (-(split f).snd, (split f).fst)) →
    let sqGraph := fun (x y : CScalarL2) =>
      ∃ z : EndH, (ι x,z) ∈ EndT.graph ∧ (z,ι y) ∈ EndT.graph;
    ∀ (TB : Vspec →ₗ.[ℂ] Vspec) (eb : HilbertBasis ℕ ℂ Vspec)
      (freq : ℕ → ℝ) (γ : ℝ),
      0 < γ → (∀ j, γ ≤ freq j) →
      (∀ x y : Vspec, (x,y) ∈ TB.graph ↔
        sqGraph (split x).fst (split y).fst ∧ sqGraph (split x).snd (split y).snd) →
      (∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 m))
    (hX : (X : Set (ASDDomains.JetSpace μ 1 m)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 m),
    let enc (x : X) : WW 1 m := ⟨x.val,by
      rw [← hX]
      exact x.property⟩;
    ∀ q₀ : P, ∃ (read : X → Tensor 1) (C : ℝ),
      0 < C ∧
      (∀ x, PHigh (enc x) (read x)) ∧
      (∀ x a (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad ASDDomains.coefficientBasis
          (read x) a j l) (frameA a)) ∧
      (∀ (x : X) (q : P) (v : Tan q) (w : E.Fiber q),
        ‖ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w‖ ≤
          C * S.weight q * ‖x‖ * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
      ∀ (a0 : X) (aRef : Tensor 1),
        CovariantSobolev.SmoothTensor ad aRef → PHigh (enc a0) aRef →
        ∀ (readChart : X → Tensor 1) (incl : X → S.Configuration),
          (∀ x, PHigh (enc x) (readChart x)) →
          (∀ x, PLow (incl x) (aRef + readChart x)) →
          (∀ x, ∀ᵐ q ∂μ, read x q = readChart x q) ∧
          ∀ (x y : X) (u : Gauge), inter u (incl x) (incl y) →
            ∃ (T : RW) (dt : NativeEndOneJet),
              WJet u T ∧
              (∀ᵐ q ∂μ, dt q = T first q) ∧
              (∀ a l, ContDiffOn ℝ 1 (go u a l) (frameD a)) ∧
              (∀ (a : P) (z : Model 4), z ∈ frameD a →
                ∀ (i : Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension),
                  fderiv ℝ (go u a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
                    CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val abc
                      (zeta (gm u)) dt a i Fin.elim0 l z) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
                  (gm u).map q
                    (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w) -
                  ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) ((gm u).map q w)) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
                  C * S.weight q * (2 * ‖a0‖ + ‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
              let R := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) false);
              ∃ (limR : R → SU2Model ≃ₗᵢ[ℂ] SU2Model)
                (lim : Bool → UnitS3 → SU2Model ≃ₗᵢ[ℂ] SU2Model),
                (∀ v : SU2Model, Continuous (fun y : R => limR y v)) ∧
                (∀ y : R, lim false y.val = limR y) ∧
                (∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
                  (hoff : ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk)),
                  let q := ASDGeometry.endPoint G false z hoff;
                  ∀ w : E.Fiber q,
                    ‖ASDReference.endCoefficient E false q ((gm u).map q w) -
                        limR (ASDGeometry.endBoundaryPoint G false z hoff)
                          (ASDReference.endCoefficient E false q w)‖ ≤
                      (C / S.delta false) * (2 * ‖a0‖ + ‖x‖ + ‖y‖) *
                        Real.exp (-S.delta false * z.2.val) *
                        ‖ASDReference.endCoefficient E false q w‖) ∧
                (∀ y : UnitS3,
                  lim true y = LinearIsometryEquiv.refl ℂ SU2Model ∨
                    ∀ v : SU2Model, lim true y v = -v) ∧
                ∀ (e : Bool) (y : UnitS3) (ts : ℕ → Completion.PositiveTime)
                  (hs : ∀ n, ASDGeometry.openEndMap (d := disk) e (y,ts n) ∉
                    Set.range (Completion.surfaceMap disk)),
                  (∀ n, 1 < (ts n).val) → Tendsto (fun n => (ts n).val) atTop atTop →
                  let pt := fun n => ASDGeometry.endPoint G e (y,ts n) (hs n);
                  ∀ (v : SU2Model) (w : ∀ n, E.Fiber (pt n)),
                    (∀ n, ASDReference.endCoefficient E e (pt n) (w n) = v) →
                    Tendsto (fun n => ASDReference.endCoefficient E e (pt n)
                      ((gm u).map (pt n) (w n))) atTop (𝓝 (lim e y v))

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDWeightedGauge
open scoped MeasureTheory

open private actual_end_point_off_surface_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

private abbrev Boundary (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

private abbrev TailTime := ↥(Ioi (1 : ℝ))

private theorem literal_tail_parameter {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (y : Boundary K e) (t : TailTime) :
    ASDGeometry.openEndMap (d := disk) e (y.val, ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩) ∉
      range (Completion.surfaceMap disk) :=
  (actual_end_point_off_surface_iff G e
    (y.val, ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩)).mpr y.property

private def tailPoint {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (y : Boundary K e) (t : TailTime) :
    ASDGeometry.Complement G :=
  ASDGeometry.endPoint G e (y.val, ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩)
    (literal_tail_parameter G e y t)

private def extendBoundaryLimit {K : Representative} (e : Bool)
    (u : Boundary K e → SU2Model ≃ₗᵢ[ℂ] SU2Model) (y : UnitS3) :
    SU2Model ≃ₗᵢ[ℂ] SU2Model := by
  classical
  exact if h : y ∈ (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) e))
    then u ⟨y,h⟩ else LinearIsometryEquiv.refl ℂ SU2Model

private theorem extendBoundaryLimit_coe {K : Representative} (e : Bool)
    (u : Boundary K e → SU2Model ≃ₗᵢ[ℂ] SU2Model) (y : Boundary K e) :
    extendBoundaryLimit e u y.val = u y := by
  unfold extendBoundaryLimit
  rw [dite_eq_left y.property]

private theorem incoming_moving_convergence
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E)
    (limR : Boundary K false → SU2Model ≃ₗᵢ[ℂ] SU2Model) {δ c : ℝ} (hδ : 0 < δ)
    (hTail : ∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
        (hoff : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G false z hoff
        ∀ w : E.Fiber q,
          ‖ASDReference.endCoefficient E false q (U.map q w) -
              limR (ASDGeometry.endBoundaryPoint G false z hoff)
                (ASDReference.endCoefficient E false q w)‖ ≤
            c * Real.exp (-δ * z.2.val) * ‖ASDReference.endCoefficient E false q w‖)
    (y : UnitS3) (ts : ℕ → Completion.PositiveTime)
    (hs : ∀ n, ASDGeometry.openEndMap (d := disk) false (y,ts n) ∉ range (Completion.surfaceMap disk))
    (ht : ∀ n, 1 < (ts n).val) (htop : Tendsto (fun n => (ts n).val) atTop atTop) :
    let q := fun n => ASDGeometry.endPoint G false (y,ts n) (hs n)
    ∀ (v : SU2Model) (w : ∀ n, E.Fiber (q n)),
      (∀ n, ASDReference.endCoefficient E false (q n) (w n) = v) →
      Tendsto (fun n => ASDReference.endCoefficient E false (q n) (U.map (q n) (w n)))
        atTop (𝓝 (extendBoundaryLimit false limR y v)) := by
  classical
  intro q v w hw
  let yr := ASDGeometry.endBoundaryPoint G false (y,ts 0) (hs 0)
  have hy : (yr : UnitS3) = y := rfl
  have hlim : extendBoundaryLimit false limR y = limR yr :=
    hy ▸ extendBoundaryLimit_coe false limR yr
  have hEq (n : ℕ) : ASDGeometry.endBoundaryPoint G false (y,ts n) (hs n) = yr :=
    Subtype.ext rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  rw [hlim]
  have hE : Tendsto (fun n => Real.exp (-δ * (ts n).val)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (htop.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  have hB : Tendsto (fun n => c * Real.exp (-δ * (ts n).val) * ‖v‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hE.const_mul c).mul_const ‖v‖
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hB
  apply Eventually.of_forall
  intro n
  have h := hTail (y,ts n) (ht n) (hs n) (w n)
  rw [hEq n, hw n] at h
  exact (dist_eq_norm _ _).trans_le h

private theorem scalar_tail_vanishes_from_fixed_patch
    {F : Type*} [NormedAddCommGroup F] (b : ℝ → F) (E : ℝ → ℝ)
    (hE : Integrable E volume) (hnn : ∀ t, 0 ≤ E t)
    (hPatch : ∀ ε : ℝ, 0 < ε → ∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧
      ∀ t : ℝ, 2 ≤ t → ε ≤ ‖b t‖ → ∀ s ∈ Ioo t (t+τ), c ≤ E s) :
    Tendsto b atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨τ,c,hτ,hc,hP⟩ := hPatch ε hε
  have hTail : Tendsto (fun t : ℝ => ∫ s in Ioi t, E s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hct : 0 < τ * c := mul_pos hτ hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hTail.eventually (Iio_mem_nhds hct))
  refine ⟨max 2 N,fun t ht => ?_⟩
  rw [dist_zero_right]
  by_contra! hbad
  have hA : Ioo t (t+τ) ⊆ Ioi t := fun s hs => hs.1
  have hLow : τ * c ≤ ∫ s in Ioo t (t+τ), E s := by
    have hi (s : ℝ) (hs : s ∈ Ioo t (t+τ)) : c ≤ E s :=
      hP t ((le_max_left _ _).trans ht) hbad s hs
    have hconst : IntegrableOn (fun _ : ℝ => c) (Ioo t (t+τ)) volume :=
      integrableOn_const (measure_Ioo_lt_top).ne
    have hM := setIntegral_mono_on hconst hE.integrableOn measurableSet_Ioo hi
    have hval : ∫ _s in Ioo t (t+τ), c = τ * c := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [add_sub_cancel_left, ENNReal.toReal_ofReal hτ.le]
      rfl
    exact hval ▸ hM
  have hUp : (∫ s in Ioo t (t+τ), E s) ≤ ∫ s in Ioi t, E s :=
    setIntegral_mono_set hE.integrableOn (Eventually.of_forall hnn) hA.eventuallyLE
  exact not_lt_of_ge (hLow.trans hUp) (hN t ((le_max_right _ _).trans ht))

open private positive_time_lift positive_time_lift_value positive_time_lift_has_mfderiv
  open_subtype_mfderiv_invertible actual_gauge_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
open private original_fiber_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private identityEnd op op_identity OriginalSU2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private scalarPart scalarPart_continuous su_coordinates su_squares tangentPart tangentPart_fixed from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsActualSmallAdjointLogarithm

private abbrev Color := SU2HilbertTrace.HilbertSU2
private abbrev EndOp := SU2Model →L[ℂ] SU2Model

private def colorProjection : EndModel →L[ℝ] Color :=
  AdjointModelIdentification.modelIdentification.val.toContinuousLinearMap.comp tangentPart

private theorem framed_coordinates (A : EndModel) (hA : OriginalSU2 A) :
    A = scalarPart A • identityEnd +
      (AdjointModelIdentification.modelIdentification.val.symm (colorProjection A)).val ∧
    scalarPart A ^ 2 + ‖colorProjection A‖ ^ 2 = 1 := by
  have hv : AdjointModelIdentification.modelIdentification.val.symm (colorProjection A) =
      tangentPart A := AdjointModelIdentification.modelIdentification.val.symm_apply_apply _
  have hn : ‖colorProjection A‖ = ‖tangentPart A‖ :=
    AdjointModelIdentification.modelIdentification.val.norm_map _
  constructor
  · rw [hv]
    exact su_coordinates A hA
  · rw [hn]
    exact su_squares A hA

private def outer_parameter {K : Representative} (y : Boundary K true) (t : ℝ) :
    UnitS3 × Completion.PositiveTime := (y.val, positive_time_lift t)

private theorem outer_parameter_off
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (y : Boundary K true) (t : ℝ) :
    ASDGeometry.openEndMap (d := disk) true (outer_parameter y t) ∉
      range (Completion.surfaceMap disk) :=
  (actual_end_point_off_surface_iff G true (outer_parameter y t)).mpr y.property

private def outer_point
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (y : Boundary K true) (t : ℝ) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G true (outer_parameter y t) (outer_parameter_off G y t)

private theorem outer_point_tail {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (y : Boundary K true) (t : TailTime) :
    outer_point G y t.val = tailPoint G true y t := by
  have ht : (positive_time_lift t.val).val = t.val :=
    positive_time_lift_value (zero_lt_one.trans t.property)
  apply Subtype.ext
  exact congrArg (ASDGeometry.openEndMap (d := disk) true)
    (Prod.ext rfl (Subtype.ext ht))

private def outer_trivialization
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  exact E.outer.pullback (FramedLine.complementInclusion G)

private theorem outer_trivialization_atlas
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    MemTrivializationAtlas (outer_trivialization E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  exact ⟨⟨E.outer, inferInstance, rfl⟩⟩

private theorem outer_trivialization_complex_linear
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) : (outer_trivialization E).IsLinear ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  change (E.outer.pullback (FramedLine.complementInclusion G)).IsLinear ℂ
  infer_instance

private theorem outer_trivialization_base
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (y : Boundary K true) (r : ℝ) :
    outer_point G y r ∈ (outer_trivialization E).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p := outer_parameter y r
  let e := (p.1, Completion.positiveTimeToEndTime p.2)
  exact E.outer_end ⟨e,rfl⟩

private theorem outer_frame_isometry
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (y : Boundary K true) (r : ℝ) :
    ∃ L : E.Fiber (outer_point G y r) ≃ₗᵢ[ℂ] SU2Model,
      ∀ w, L w = ASDReference.endCoefficient E true (outer_point G y r) w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  let e := outer_trivialization E
  letI : e.IsLinear ℂ := outer_trivialization_complex_linear E
  let q := outer_point G y r
  let p := outer_parameter y r
  let pe := (p.1, Completion.positiveTimeToEndTime p.2)
  let hq : q ∈ e.baseSet := outer_trivialization_base E y r
  let A := e.continuousLinearEquivAt ℂ q hq
  have hNorm (w : SU2Model) : ‖A.symm w‖ = ‖w‖ := by
    have hIn := congrArg (RCLike.re (K := ℂ)) (E.outer_unitary pe w w)
    have hv : A.symm w = E.outer.symmL ℂ q.val w := by
      rw [show A.symm w = e.symmL ℂ q w from
        congrFun (e.symm_continuousLinearEquivAt_eq hq) w]
      have hA : q.val ∈ E.outer.baseSet := hq
      rw [e.symmL_apply (R := ℂ) hq, E.outer.symmL_apply (R := ℂ) hA]
      apply A.injective
      change (e ⟨q,e.symm q w⟩).2 = (e ⟨q,E.outer.symm q.val w⟩).2
      rw [e.apply_mk_symm hq]
      change w = (E.outer ⟨q.val,E.outer.symm q.val w⟩).2
      rw [E.outer.apply_mk_symm hA]
    rw [hv]
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at hIn
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hIn.le
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hIn.ge
  let B : SU2Model ≃ₗᵢ[ℂ] E.Fiber q := ⟨A.symm.toLinearEquiv,hNorm⟩
  refine ⟨B.symm, ?_⟩
  intro w
  change A w = (e (⟨q,w⟩ : OriginalTotal E)).2
  calc
    A w = e.continuousLinearMapAt ℂ q w :=
      congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq e hq) w
    _ = _ := e.continuousLinearMapAt_apply_of_mem ℂ hq w

private def outer_framed_operator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (A : E.Fiber q →L[ℂ] E.Fiber q) : SU2Model →L[ℂ] SU2Model := by
  let e := outer_trivialization E
  letI : e.IsLinear ℂ := outer_trivialization_complex_linear E
  exact (e.continuousLinearMapAt ℂ q).comp (A.comp (e.symmL ℂ q))

private theorem outer_framed_operator_apply
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (hq : q ∈ (outer_trivialization E).baseSet)
    (A : E.Fiber q →L[ℂ] E.Fiber q) (w : SU2Model) :
    outer_framed_operator E q A w =
      ASDReference.endCoefficient E true q (A ((outer_trivialization E).symm q w)) := by
  let e := outer_trivialization E
  letI : e.IsLinear ℂ := outer_trivialization_complex_linear E
  change e.continuousLinearMapAt ℂ q (A (e.symmL ℂ q w)) = (e ⟨q,A (e.symm q w)⟩).2
  rw [e.symmL_apply (R := ℂ) hq, e.continuousLinearMapAt_apply_of_mem ℂ hq]

private theorem outer_framed_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E)
    (y : Boundary K true) (r : ℝ) :
    let q := outer_point G y r
    let A : EndModel := outer_framed_operator E q (U.map q).toContinuousLinearMap
    OriginalSU2 A ∧
      ∀ w : E.Fiber q, op A (ASDReference.endCoefficient E true q w) =
        ASDReference.endCoefficient E true q (U.map q w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q A
  obtain ⟨L,hL⟩ := outer_frame_isometry E y r
  let e := outer_trivialization E
  have hq : q ∈ e.baseSet := outer_trivialization_base E y r
  have hBack (w : SU2Model) : e.symm q w = L.symm w := by
    apply L.injective
    rw [L.apply_symm_apply,hL]
    change (e ⟨q,e.symm q w⟩).2 = w
    rw [e.apply_mk_symm hq]
  have hAct (v : SU2Model) : op A v = L (U.map q (L.symm v)) := by
    change outer_framed_operator E q (U.map q).toContinuousLinearMap v = _
    rw [outer_framed_operator_apply E q hq, hL, ← hBack]
    rfl
  have hS := actual_su_in_unitary_frame L (E.bundle.determinant q.val)
    (E.bundle.determinant_nonzero q.val) (fun x => U.map q x)
    (U.hermitian q) (U.determinant q)
  refine ⟨?_,?_⟩
  · constructor
    · intro w w'
      rw [hAct w,hAct w']
      exact hS.1 w w'
    · intro w w'
      rw [hAct w,hAct w']
      exact hS.2 w w'
  · intro w
    rw [← hL w, hAct, L.symm_apply_apply, hL]

private def outerGauge {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E) (p : Boundary K true × ℝ) : EndModel :=
  outer_framed_operator E (outer_point G p.1 p.2) (U.map (outer_point G p.1 p.2)).toContinuousLinearMap

private abbrev CModel := ModelWithCorners.prod (𝓡 3) 𝓘(ℝ,ℝ)

private theorem open_subtype_mfderiv_isInvertible
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (U : TopologicalSpace.Opens M) (q : U) :
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) q).IsInvertible := by
  classical
  let lift (x : M) : U := if hx : x ∈ U then ⟨x,hx⟩ else q
  have he : (Subtype.val : U → M) ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with x hx
    change (lift x).val = x
    rw [show lift x = ⟨x,hx⟩ from dite_eq_left hx]
  have hq : lift q.val = q := dite_eq_left q.property
  have hl : ContMDiffAt (𝓡 n) (𝓡 n) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq he)
  have hvl : ContMDiff (𝓡 n) (𝓡 n) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  let A := mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) q
  let B : TangentSpace (𝓡 n) q.val →L[ℝ] TangentSpace (𝓡 n) q :=
    mfderiv (𝓡 n) (𝓡 n) lift q.val
  have hve : lift ∘ (Subtype.val : U → M) = id := by
    funext x
    change lift x.val = x
    exact dite_eq_left x.property
  have hAB := mfderiv_comp q.val
    ((hvl (lift q.val)).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
  have hBA := mfderiv_comp q (hl.mdifferentiableAt (by simp)) ((hvl q).mdifferentiableAt (by simp))
  rw [hve,mfderiv_id] at hBA
  rw [he.mfderiv_eq,mfderiv_id,hq] at hAB
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B
    (fun v => (DFunLike.congr_fun hBA v).symm)
    (fun v => (DFunLike.congr_fun hAB v).symm),rfl⟩

private def outerParam {K : Representative} (p : Boundary K true × ℝ) :
    UnitS3 × Completion.PositiveTime := outer_parameter p.1 p.2

private def outerPoint {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (p : Boundary K true × ℝ) : ASDGeometry.Complement G := outer_point G p.1 p.2

private theorem outer_param_smooth {K : Representative} (p : Boundary K true × ℝ) (hp : 0 < p.2) :
    ContMDiffAt CModel Completion.ambientEndModel ∞ outerParam p := by
  have hh : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ positive_time_lift p.2 :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen _ _).mp
      (contMDiffAt_id.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hp] with t ht using positive_time_lift_value ht))
  exact ((contMDiff_subtype_val
    (I := 𝓡 3) (U := KnotHolonomy.Family.KnotComplement.complementOpen
      (ASDGeometry.endKnot (K := K) true)) (n := ∞)) p.1).prodMap hh

private theorem outer_point_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (p : Boundary K true × ℝ) (hp : 0 < p.2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt CModel (𝓡 4) ∞ (outerPoint G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (ContMDiffAt.subtypeVal_comp_iff G.complementOpen _ _).mp
    ((G.outerOpenEnd_immersion.contMDiff (outerParam p)).comp p (outer_param_smooth p hp))

private theorem outer_param_velocity {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (p : Boundary K true × ℝ) (hp : 0 < p.2)
    (v : TangentSpace CModel p) :
    let z := outerParam p
    let ho := outer_parameter_off G p.1 p.2
    let v₀ := mfderiv CModel Completion.ambientEndModel outerParam p v
    ASDGeometry.endSpatialVector G true z ho v₀ = v.1 ∧ v₀.2 = v.2 := by
  intro z ho v₀
  let inc := (Subtype.val : Boundary K true → UnitS3)
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) inc p.1 :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) true))
      (n := ∞) p.1).mdifferentiableAt (by simp)
  have hpos := positive_time_lift_has_mfderiv hp
  have hf := (hi.hasMFDerivAt.prodMap hpos).mfderiv
  rw [hpos.mfderiv] at hf
  have hD : v₀ = (mfderiv (𝓡 3) (𝓡 3) inc p.1 v.1, v.2) :=
    DFunLike.congr_fun hf v
  constructor
  · change (mfderiv (𝓡 3) (𝓡 3) inc p.1).inverse v₀.1 = v.1
    rw [hD]
    have hIso := open_subtype_mfderiv_isInvertible (n := 3)
      (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) true)) p.1
    exact hIso.inverse_apply_eq.mpr rfl
  · rw [hD]

private theorem outer_point_velocity {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (p : Boundary K true × ℝ) (hp : 0 < p.2)
    (v : TangentSpace CModel p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv CModel (𝓡 4) (outerPoint G) p v =
      ASDGeometry.endVector G true (outerParam p) (outer_parameter_off G p.1 p.2)
        (mfderiv CModel Completion.ambientEndModel outerParam p v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := outerPoint G p
  let g := ASDGeometry.openEndMap (d := disk) true
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  have hQ := (outer_point_smooth G p hp).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) inc q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) q).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt Completion.ambientEndModel (𝓡 4) g (outerParam p) :=
    (G.outerOpenEnd_immersion.contMDiff (outerParam p)).mdifferentiableAt (by simp)
  have hP := (outer_param_smooth p hp).mdifferentiableAt (by simp)
  have hinc := mfderiv_comp p hi hQ
  have hout := mfderiv_comp p hg hP
  change mfderiv CModel (𝓡 4) (g ∘ outerParam) p = _ at hinc
  have hD := DFunLike.congr_fun (hinc.symm.trans hout) v
  let L := mfderiv (𝓡 4) (𝓡 4) inc q
  change mfderiv CModel (𝓡 4) (outerPoint G) p v = L.inverse _
  exact ((open_subtype_mfderiv_invertible G.complementOpen q).inverse_apply_eq.mpr hD.symm).symm

private theorem outer_point_velocity_metric {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (p : Boundary K true × ℝ) (hp : 1 < p.2) (v : TangentSpace CModel p) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := outerPoint G p
    let w := mfderiv CModel (𝓡 4) (outerPoint G) p v
    S.metricData.metric.tensor q w w =
      v.2 * v.2 + patchedConeInner (ASDGeometry.endKnot (K := K) true) (ν : ℝ) p.1 v.1 v.1 := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q w
  let z := outerParam p
  let ho := outer_parameter_off G p.1 p.2
  let v₀ := mfderiv CModel Completion.ambientEndModel outerParam p v
  have hZt : 1 < z.2.val := by
    change 1 < (positive_time_lift p.2).val
    rwa [positive_time_lift_value (zero_lt_one.trans hp)]
  have hv := outer_point_velocity G p (zero_lt_one.trans hp) v
  have ⟨hSp,hTi⟩ := outer_param_velocity G p (zero_lt_one.trans hp) v
  have hMetric := hGeom.metric.2.2 true z hZt ho v₀ v₀
  change S.metricData.metric.tensor q w w = _
  rw [show w = ASDGeometry.endVector G true z ho v₀ from hv]
  refine hMetric.trans ?_
  change v₀.2 * v₀.2 + patchedConeInner (ASDGeometry.endKnot (K := K) true) (ν : ℝ)
    p.1 (ASDGeometry.endSpatialVector G true z ho v₀) (ASDGeometry.endSpatialVector G true z ho v₀) = _
  rw [hTi,hSp]

private def endBoundaryOperator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (p : Boundary K true × ℝ) (v : TangentSpace CModel p) : EndOp :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((S.boundary true).val p.1 v.1)

private def frameSectionValue
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (s : ASDConfiguration.Section E)
    (p : Boundary K true × ℝ) : SU2Model :=
  ASDReference.endCoefficient E true (outerPoint G p) (s (outerPoint G p))

private theorem smooth_section_frame_reference
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : ASDConfiguration.Section S.bundle) (hs : ASDConfiguration.SmoothSection S.bundle s)
    (p : Boundary K true × ℝ) (hp : 1 < p.2) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := outerPoint G p
    let f := frameSectionValue E s
    ContMDiffAt CModel 𝓘(ℝ,SU2Model) ∞ f p ∧
      ∀ v : TangentSpace CModel p,
        ASDReference.endCoefficient E true q (S.reference.val.val s q
          (mfderiv CModel (𝓡 4) (outerPoint G) p v)) =
        mvfderiv CModel f p v + endBoundaryOperator S p v (f p) := by
  classical
  intro G E
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := original_fiber_smooth E
  let e := outer_trivialization E
  letI : MemTrivializationAtlas e := outer_trivialization_atlas E
  intro q f
  let z := outerParam p
  let h := outer_parameter_off G p.1 p.2
  let g := ASDGeometry.openEndMap (d := disk) true
  let lift (z' : UnitS3 × Completion.PositiveTime) : P :=
    if hz' : g z' ∉ range (Completion.surfaceMap disk) then ASDGeometry.endPoint G true z' hz' else q
  have hq : lift z = q := dite_eq_left h
  have hg : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ g := G.outerOpenEnd_immersion.contMDiff
  have hOff : ∀ᶠ z' in 𝓝 z, g z' ∉ range (Completion.surfaceMap disk) :=
    ((hg z).continuousAt) (G.complementOpen.isOpen.mem_nhds h)
  have hLift : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ lift z := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen _ _).mp
    apply (hg z).congr_of_eventuallyEq
    filter_upwards [hOff] with z' hz'
    change (lift z').val = g z'
    rw [show lift z' = ASDGeometry.endPoint G true z' hz' from dite_eq_left hz']
    rfl
  let read (x : P) := (e (⟨x,s x⟩ : OriginalTotal E)).2
  have hMem : (⟨q,s q⟩ : OriginalTotal E) ∈ e.source :=
    e.mem_source.mpr (outer_trivialization_base E p.1 p.2)
  have hread : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ read q :=
    ((e.contMDiffAt_iff (IM := 𝓡 4) (n := ∞)
      (f := fun x : P => (⟨x,s x⟩ : OriginalTotal E)) (x₀ := q) hMem).mp (hs q)).2
  let phi := ASDReference.endSection E true s
  have hPhi : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞ phi z := by
    apply (hread.comp_of_eq hLift hq).congr_of_eventuallyEq
    filter_upwards [hOff] with z' hz'
    change ASDReference.endSection E true s z' = read (lift z')
    rw [ASDReference.endSection,dite_eq_left hz',
      show lift z' = ASDGeometry.endPoint G true z' hz' from dite_eq_left hz']
    rfl
  have heq : phi ∘ outerParam = f := by
    funext t
    change ASDReference.endSection E true s (outerParam t) =
      ASDReference.endCoefficient E true (outerPoint G t) (s (outerPoint G t))
    have ho : ASDGeometry.openEndMap (d := disk) true (outerParam t) ∉
        range (Completion.surfaceMap disk) := outer_parameter_off G t.1 t.2
    rw [ASDReference.endSection,dite_eq_left ho]
    rfl
  have hPar := outer_param_smooth p (zero_lt_one.trans hp)
  have hSm := hPhi.comp p hPar
  rw [heq] at hSm
  refine ⟨hSm,?_⟩
  intro v
  let v₀ := mfderiv CModel Completion.ambientEndModel outerParam p v
  have hv := outer_point_velocity G p (zero_lt_one.trans hp) v
  have ⟨hSp,_hTi⟩ := outer_param_velocity G p (zero_lt_one.trans hp) v
  have hT : 1 < z.2.val := by
    change 1 < (positive_time_lift p.2).val
    rwa [positive_time_lift_value (zero_lt_one.trans hp)]
  have hRef := hGeom.ends true s hs z hT h v₀
  have hDer := mvfderiv_comp_apply p (hPhi.mdifferentiableAt (by simp))
    (hPar.mdifferentiableAt (by simp)) v
  rw [heq] at hDer
  have hB : ASDGeometry.endBoundaryPoint G true z h = p.1 := Subtype.ext rfl
  have hVal : phi z = f p := congrFun heq p
  rw [hv, hDer]
  rw [hSp, hB] at hRef
  have hOp : WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      (S.boundary true).val p.1 v.1 i j * phi z j) =
      endBoundaryOperator S p v (f p) := by
    rw [hVal]
    rfl
  rw [hOp] at hRef
  exact hRef

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_local_smooth_section_has_global_germ)

private theorem outer_framed_operator_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (p : Boundary K true × ℝ)
    (A : E.Fiber (outerPoint G p) →L[ℂ] E.Fiber (outerPoint G p))
    (w : E.Fiber (outerPoint G p)) :
    outer_framed_operator E (outerPoint G p) A
      (ASDReference.endCoefficient E true (outerPoint G p) w) =
      ASDReference.endCoefficient E true (outerPoint G p) (A w) := by
  let q := outerPoint G p
  let e := outer_trivialization E
  have hq : q ∈ e.baseSet := outer_trivialization_base E p.1 p.2
  rw [outer_framed_operator_apply E q hq]
  change ASDReference.endCoefficient E true q (A (e.symm q (e ⟨q,w⟩).2)) = _
  rw [e.symm_apply_apply_mk hq]

private theorem native_frame_column_covariant_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (p : Boundary K true × ℝ) (hp : 1 < p.2) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let q := outerPoint G p
    ∀ (a : P) (ha : q ∈ (trivializationAt F V a).baseSet)
      (i : Fin endCoefficientDimension) (w : SU2Model),
      let b := CovariantWeakSobolev.frameSection F endCoefficientBasis a i
      let A (t : Boundary K true × ℝ) := outer_framed_operator E (outerPoint G t)
        (ASDAdjoint.FrobeniusEnd.toEnd _ (b (outerPoint G t)))
      let c := fun t => A t w
      ContMDiffAt CModel 𝓘(ℝ,SU2Model) ∞ c p ∧
      ∀ v : TangentSpace CModel p,
        outer_framed_operator E q
          (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q
            (mfderiv CModel (𝓡 4) (outerPoint G) p v))) w =
        mvfderiv CModel c p v + endBoundaryOperator S p v (c p) -
          A p (endBoundaryOperator S p v w) := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := original_fiber_smooth E
  intro P F V q a ha i w b A c
  let e := outer_trivialization E
  letI : MemTrivializationAtlas e := outer_trivialization_atlas E
  let tb := trivializationAt F V a
  let s : ASDConfiguration.Section E := fun x => e.symm x w
  have hq : q ∈ e.baseSet := outer_trivialization_base E p.1 p.2
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (⟨x,s x⟩ : OriginalTotal E)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff).mpr
    apply contMDiffOn_const.congr
    intro x hx
    change (e ⟨x,e.symm x w⟩).2 = w
    rw [e.apply_mk_symm hx]
  have hb := EndTensorChartWeakGreen.frameSection_contMDiffOn E H a endCoefficientBasis i
  obtain ⟨sg,hsg,hg⟩ := original_local_smooth_section_has_global_germ
    («F» := SU2Model) (V := E.Fiber) e.baseSet e.open_baseSet q hq s hs
  obtain ⟨bg,hbg,hB⟩ := original_local_smooth_section_has_global_germ
    («F» := F) (V := V) tb.baseSet tb.open_baseSet q ha b hb
  let aG : ASDConfiguration.Section E :=
    fun x => ASDAdjoint.FrobeniusEnd.toEnd _ (bg x) (sg x)
  have haG : ASDConfiguration.SmoothSection E aG :=
    (H.inclusion_smooth.comp hbg).clm_bundle_apply hsg
  let Q := outerPoint G
  have hQ := (outer_point_smooth G p (zero_lt_one.trans hp)).continuousAt
  have hc : c =ᶠ[𝓝 p] frameSectionValue E aG := by
    filter_upwards [hQ.eventually hg,hQ.eventually hB] with t ht ht'
    change A t w = ASDReference.endCoefficient E true (Q t)
      (ASDAdjoint.FrobeniusEnd.toEnd _ (bg (Q t)) (sg (Q t)))
    rw [ht, ht']
    exact outer_framed_operator_apply E (Q t) (outer_trivialization_base E t.1 t.2) _ w
  have hConst : frameSectionValue E sg =ᶠ[𝓝 p] fun _ => w := by
    filter_upwards [hQ.eventually hg] with t ht
    change ASDReference.endCoefficient E true (Q t) (sg (Q t)) = w
    rw [ht]
    change (e ⟨Q t,e.symm (Q t) w⟩).2 = w
    have he : Q t ∈ e.baseSet := outer_trivialization_base E t.1 t.2
    exact congrArg Prod.snd (e.apply_mk_symm he w)
  obtain ⟨hAG,hReference⟩ := smooth_section_frame_reference S hGeom aG haG p hp
  obtain ⟨_hSG,hReferenceS⟩ := smooth_section_frame_reference S hGeom sg hsg p hp
  refine ⟨hAG.congr_of_eventuallyEq hc,?_⟩
  intro v
  let vN := mfderiv CModel (𝓡 4) Q p v
  let Bv := endBoundaryOperator S p v
  have hDconst : mvfderiv CModel (frameSectionValue E sg) p = 0 := by
    unfold mvfderiv
    rw [hConst.mfderiv_eq,mfderiv_const]
    exact ContinuousLinearMap.comp_zero _
  have hReferenceS' : ASDReference.endCoefficient E true q (S.reference.val.val sg q vN) = Bv w := by
    have h := hReferenceS v
    change ASDReference.endCoefficient E true q (S.reference.val.val sg q vN) =
      mvfderiv CModel (frameSectionValue E sg) p v + Bv (frameSectionValue E sg p) at h
    rwa [hDconst,zero_apply,zero_add,hConst.self_of_nhds] at h
  have hCov := S.nativeEnd.property.2 bg sg hbg hsg q vN
  change ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val bg q vN) (sg q) =
    S.reference.val.val aG q vN -
      ASDAdjoint.FrobeniusEnd.toEnd _ (bg q) (S.reference.val.val sg q vN) at hCov
  have hBAe : ∀ᶠ x : P in 𝓝 q, b x = bg x := by
    filter_upwards [hB] with x hx using hx.symm
  have hD := (S.nativeEnd.val.isCovariantDerivativeOn (s := univ)).congr_of_eventuallyEq
    (((hb q ha).contMDiffAt (tb.open_baseSet.mem_nhds ha)).mdifferentiableAt (by simp))
    ((hbg q).mdifferentiableAt (by simp)) univ_mem hBAe
  rw [← hD, hg.self_of_nhds, hB.self_of_nhds] at hCov
  obtain ⟨L,hL⟩ := outer_frame_isometry E p.1 p.2
  have hL' (x : E.Fiber q) : L x = ASDReference.endCoefficient E true q x := hL x
  have hSub (x y : E.Fiber q) :
      ASDReference.endCoefficient E true q (x-y) =
        ASDReference.endCoefficient E true q x - ASDReference.endCoefficient E true q y := by
    rw [← hL', map_sub, hL', hL']
  have hCovRead := congrArg (ASDReference.endCoefficient E true q) hCov
  rw [hSub] at hCovRead
  have hProj := outer_framed_operator_apply E q hq
    (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q vN)) w
  change _ = ASDReference.endCoefficient E true q
    (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q vN) (s q)) at hProj
  rw [← hProj, ← outer_framed_operator_coefficient E p,
    hReferenceS'] at hCovRead
  have hφ := hReference v
  change ASDReference.endCoefficient E true q (S.reference.val.val aG q vN) =
    mvfderiv CModel (frameSectionValue E aG) p v + Bv (frameSectionValue E aG p) at hφ
  have hDc : mvfderiv CModel c p = mvfderiv CModel (frameSectionValue E aG) p := by
    unfold mvfderiv
    rw [hc.mfderiv_eq]
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [hφ, ← hDc, ← hc.self_of_nhds] at hCovRead
  exact hCovRead

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric

private theorem same_native_first_chart_expansion
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E u) dt a i β l z) →
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        let e := extChartAt (𝓡 4) q
        let ξ := e q
        let v' := mvfderiv (𝓡 4) e q v
        let X (j : Fin endCoefficientDimension) (p : P) : V p :=
          CovariantWeakSobolev.frameSection F b q j p
        dt q (fun _ => v) =
          ∑ j : Fin endCoefficientDimension,
            (f q j ξ • S.nativeEnd.val (X j) q v + fderiv ℝ (f q j) ξ v' • X j q) := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β u dt f hPartial q v
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt F V q
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let ξ := e q
  have hqs : q ∈ e.source := mem_extChartAt_source q
  have hqt : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V q
  have hx : ξ ∈ O q := ⟨e.map_source hqs, by
    change e.symm ξ ∈ t.baseSet; rw [e.left_inv hqs]; exact hqt⟩
  let v' := mvfderiv (𝓡 4) e q v
  let Φ (j : Fin endCoefficientDimension) := f q j ξ
  let Φ' (j : Fin endCoefficientDimension) := fderiv ℝ (f q j) ξ v'
  let X (j : Fin endCoefficientDimension) (p : P) : V p := CovariantWeakSobolev.frameSection F b q j p
  let D (j : Fin endCoefficientDimension) := S.nativeEnd.val (X j) q
  let L := t.continuousLinearEquivAt ℝ q hqt
  let repr := b.repr
  have hFrame (j : Fin endCoefficientDimension) : L (X j q) = b j := by
    change (t ⟨q,t.symm q (b j)⟩).2 = b j
    rw [t.apply_mk_symm hqt]
  let W := FiberBundle.extend (Model 4) v
  let a (i : Fin 4) := B.toBasis.repr v' i
  let Y (i : Fin 4) := nativeChartCoordinateField (𝓡 4) q (B i) q
  have hW : W q = v := FiberBundle.extend_apply_self _ _
  have hξinv : (extChartAt (𝓡 4) q).symm ξ = q := extChartAt_to_inv q
  have hV : ∑ i : Fin 4, a i • Y i = v := by
    have h := (KnotHolonomy.ProofExecution20261113.FirstCovariantTensor.nativeFrame_eventually_reconstruct q W).self_of_nhds
    have hCV : chartVector q W ξ = v' := by
      dsimp only [chartVector]
      rw [hξinv, hW]
      rfl
    have ha (i : Fin 4) : (chartVector q W ξ) i = a i := by
      rw [hCV]
      rfl
    change W q = ∑ i : Fin 4, (chartVector q W ξ) i • Y i at h
    rw [hW] at h
    simp only [ha] at h
    exact h.symm
  have hDt (i : Fin 4) (l : Fin endCoefficientDimension) :
      repr (L (dt q (fun _ => Y i))) l =
        fderiv ℝ (f q l) ξ (B i) +
          ∑ j : Fin endCoefficientDimension, repr (L (D j (Y i))) l * Φ j := by
    have h := hPartial q ξ hx i l
    have hY' : chartFrame q ξ i = Y i := by
      have hh := nativeChartCoordinateField_inverseChart (𝓡 4) q (B i) hx.1
      change nativeChartCoordinateField (𝓡 4) q (B i) ((extChartAt (𝓡 4) q).symm ξ) =
        chartFrame q ξ i at hh
      rw [hξinv] at hh
      exact hh.symm
    have hY : (fun k : Fin 1 => chartFrame q ξ (Fin.cases i β k)) = fun _ => Y i := by
      funext k
      rw [Subsingleton.elim k 0]
      exact hY'
    simp only [CovariantWeakSobolev.weakPartialCoefficient, Finset.univ_eq_empty (α := Fin 0),
      Finset.sum_empty, add_zero, CovariantWeakSobolev.tensorCoefficient,
      CovariantWeakSobolev.connectionCoefficient, hY, hY'] at h
    let a0 (p : P) : ℝ := b.repr (t ⟨p,dt p (fun _ => Y i)⟩).2 l
    let conn (j : Fin endCoefficientDimension) (p : P) : ℝ :=
      b.repr (t ⟨p,S.nativeEnd.val (X j) p (Y i)⟩).2 l
    change fderiv ℝ (f q l) ξ (B i) =
      a0 ((extChartAt (𝓡 4) q).symm ξ) - ∑ j : Fin endCoefficientDimension,
        conn j ((extChartAt (𝓡 4) q).symm ξ) * f q j ξ at h
    rw [hξinv] at h
    change a0 q = fderiv ℝ (f q l) ξ (B i) +
      ∑ j : Fin endCoefficientDimension, conn j q * f q j ξ
    exact eq_add_of_sub_eq h.symm
  have hVec : dt q (fun _ => v) =
      ∑ j : Fin endCoefficientDimension, (Φ j • D j v + Φ' j • X j q) := by
    let dtL : Model 4 →L[ℝ] V q :=
      continuousMultilinearCurryFin1 ℝ (Model 4) (V q) (show Model 4 [×1]→L[ℝ] V q from dt q)
    apply L.injective
    apply b.repr.injective
    ext l
    have hld (j : Fin endCoefficientDimension) :
        repr (L (D j v)) l = ∑ i : Fin 4, a i * repr (L (D j (Y i))) l := by
      conv_lhs => rw [← hV]
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    have hlt : repr (L (dt q (fun _ => v))) l =
        ∑ i : Fin 4, a i * repr (L (dt q (fun _ => Y i))) l := by
      change repr (L (dtL v)) l = ∑ i : Fin 4, a i * repr (L (dtL (Y i))) l
      conv_lhs => rw [← hV]
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    have hlin : ∑ i : Fin 4, a i * fderiv ℝ (f q l) ξ (B i) = Φ' l := by
      calc
        _ = fderiv ℝ (f q l) ξ (∑ i : Fin 4, a i • B i) := by simp [map_sum,map_smul]
        _ = _ := by
          have hsum : (∑ i : Fin 4, a i • B i) = v' := B.toBasis.sum_repr v'
          rw [hsum]
    simp only [map_sum,map_add,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
      Finsupp.add_apply,smul_eq_mul,hFrame,Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change repr (L (dt q (fun _ => v))) l =
      (∑ j : Fin endCoefficientDimension, Φ j * repr (L (D j v)) l) + Φ' l
    rw [hlt]
    simp_rw [hDt,mul_add,Finset.mul_sum]
    rw [Finset.sum_add_distrib,hlin,Finset.sum_comm]
    simp_rw [hld,Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact hVec

private theorem mvfderiv_congr_germ {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : M → F} {p : M}
    (h : f =ᶠ[𝓝 p] g) : mvfderiv I f p = mvfderiv I g p := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem mvfderiv_finite_sum {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : M}
    {ι : Type*} (s : Finset ι) (f : ι → M → F)
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ,F) (f i) p) (v : TangentSpace I p) :
    mvfderiv I (fun q => ∑ i ∈ s, f i q) p v = ∑ i ∈ s, mvfderiv I (f i) p v := by
  classical
  have hd (s' : Finset ι) : MDifferentiableAt I 𝓘(ℝ,F) (fun q => ∑ i ∈ s', f i q) p := by
    induction s' using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using mdifferentiableAt_const (c := (0 : F))
    | insert i s' hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,mvfderiv_const,zero_apply]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, mvfderiv_fun_add (hf i) (hd s), add_apply,ih]

private def framedEvaluation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G) (w : SU2Model) :
    EndFiber E q →ₗ[ℝ] SU2Model := by
  let e := outer_trivialization E
  letI : e.IsLinear ℂ := outer_trivialization_complex_linear E
  exact ((e.continuousLinearMapAt ℂ q).comp
    ((ContinuousLinearMap.apply ℂ (E.Fiber q) (e.symmL ℂ q w)).comp
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toContinuousLinearMap)).toLinearMap.restrictScalars ℝ

private theorem outer_gauge_column_c1_and_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (U : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E U) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E U) dt a i β l z) →
      ∀ (p : Boundary K true × ℝ), 1 < p.2 → ∀ w : SU2Model,
        let q := outerPoint G p
        let C := fun s => op (outerGauge E U s) w
        ContMDiffAt CModel 𝓘(ℝ,SU2Model) 1 C p ∧
        ∀ v : TangentSpace CModel p,
          let vN := mfderiv CModel (𝓡 4) (outerPoint G) p v
          let Bv := endBoundaryOperator S p v
          framedEvaluation E q w (dt q (fun _ => vN)) =
            mvfderiv CModel C p v + Bv (C p) - op (outerGauge E U p) (Bv w) := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β U dt f hCont hPartial p hp w q C
  let Q := outerPoint G
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt F V q
  let ξ := e q
  have hqs : q ∈ e.source := mem_extChartAt_source q
  have hqt : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V q
  have hx : ξ ∈ O q := ⟨e.map_source hqs, by
    change e.symm ξ ∈ t.baseSet; rw [e.left_inv hqs]; exact hqt⟩
  have hQ := outer_point_smooth G p (zero_lt_one.trans hp)
  have hChart : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e q :=
    contMDiffAt_extChartAt' (mem_chart_source (Model 4) q)
  let Φ (j : Fin endCoefficientDimension) (s : Boundary K true × ℝ) := f q j (e (Q s))
  have hNative (j : Fin endCoefficientDimension) : ContDiffAt ℝ 1 (f q j) ξ :=
    (hCont q j ξ hx).contDiffAt ((EndTensorChartWeakGreen.chartDomain_isOpen E H q).mem_nhds hx)
  have hPhi (j : Fin endCoefficientDimension) : ContMDiffAt CModel 𝓘(ℝ,ℝ) 1 (Φ j) p :=
    (hNative j).contMDiffAt.comp p ((hChart.comp p hQ).of_le (by simp))
  let X (j : Fin endCoefficientDimension) (x : P) : V x :=
    CovariantWeakSobolev.frameSection F b q j x
  let Ψ (j : Fin endCoefficientDimension) (w' : SU2Model) (s : Boundary K true × ℝ) :=
    framedEvaluation E (Q s) w' (X j (Q s))
  have hPsi (j : Fin endCoefficientDimension) (w' : SU2Model) :
      ContMDiffAt CModel 𝓘(ℝ,SU2Model) ∞ (Ψ j w') p :=
    (native_frame_column_covariant_value S hGeom p hp q hqt j w').1
  let B (w' : SU2Model) (s : Boundary K true × ℝ) :=
    ∑ j : Fin endCoefficientDimension, Φ j s • Ψ j w' s
  have hAllGerm (w' : SU2Model) : (fun s => op (outerGauge E U s) w') =ᶠ[𝓝 p] B w' := by
    have hOpen : IsOpen (e.source ∩ t.baseSet) := (isOpen_extChartAt_source q).inter t.open_baseSet
    filter_upwards [hQ.continuousAt (hOpen.mem_nhds ⟨hqs,hqt⟩)] with s hs
    let z := Q s
    let A : V z := (U.map z).toContinuousLinearMap
    let L := t.continuousLinearEquivAt ℝ z hs.2
    have hPinv : (extChartAt (𝓡 4) q).symm (e (Q s)) = z := e.left_inv hs.1
    have hGauge (p' : P) (vs : Fin 0 → TangentSpace (𝓡 4) p') :
        gaugeTensor E U p' vs = (show V p' from (U.map p').toContinuousLinearMap) := rfl
    have hPhiRepr (j : Fin endCoefficientDimension) : Φ j s = b.repr (L A) j := by
      change CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E U) q β j (e (Q s)) = _
      simp only [CovariantWeakSobolev.tensorCoefficient, hGauge]
      let value (x : P) : ℝ := b.repr (t ⟨x, (U.map x).toContinuousLinearMap⟩).2 j
      change value ((extChartAt (𝓡 4) q).symm (e (Q s))) = value z
      exact congrArg value hPinv
    have hX (j : Fin endCoefficientDimension) : X j z = L.symm (b j) := by
      apply L.injective
      rw [L.apply_symm_apply]
      change (t ⟨z,t.symm z (b j)⟩).2 = b j
      rw [t.apply_mk_symm hs.2]
    have hA : A = ∑ j : Fin endCoefficientDimension, Φ j s • X j z := by
      apply L.injective
      rw [map_sum]
      simp only [map_smul,hX,L.apply_symm_apply,hPhiRepr]
      exact (b.sum_repr _).symm
    let J := framedEvaluation E z w'
    change J A = ∑ j : Fin endCoefficientDimension, Φ j s • J (X j z)
    calc
      _ = J (∑ j : Fin endCoefficientDimension, Φ j s • X j z) := congrArg J hA
      _ = _ := by simp only [map_sum,map_smul]
  have hc : ContMDiffAt CModel 𝓘(ℝ,SU2Model) 1 (B w) p :=
    ContMDiffAt.sum fun j _ => (hPhi j).smul ((hPsi j w).of_le (by simp))
  refine ⟨hc.congr_of_eventuallyEq (hAllGerm w),?_⟩
  intro v vN Bv
  let v' := mvfderiv (𝓡 4) e q vN
  let Φ' (j : Fin endCoefficientDimension) := fderiv ℝ (f q j) ξ v'
  let D (j : Fin endCoefficientDimension) := S.nativeEnd.val (X j) q vN
  have hPhid (j : Fin endCoefficientDimension) : mvfderiv CModel (Φ j) p v = Φ' j := by
    have hh := mvfderiv_comp_apply p ((hNative j).differentiableAt (by simp)).mdifferentiableAt
      ((hChart.comp p hQ).mdifferentiableAt (by simp)) v
    rw [mvfderiv_eq_fderiv] at hh
    change mvfderiv CModel (Φ j) p v =
      fderiv ℝ (f q j) ξ (mvfderiv CModel (e ∘ Q) p v) at hh
    have hV : mvfderiv CModel (e ∘ Q) p v = v' :=
      mvfderiv_comp_apply p (hChart.mdifferentiableAt (by simp))
        (hQ.mdifferentiableAt (by simp)) v
    rwa [hV] at hh
  have hBder : mvfderiv CModel (B w) p v =
      ∑ j : Fin endCoefficientDimension,
        (Φ j p • mvfderiv CModel (Ψ j w) p v + Φ' j • Ψ j w p) := by
    let Pj (j : Fin endCoefficientDimension) (s : Boundary K true × ℝ) := Φ j s • Ψ j w s
    change mvfderiv CModel (fun s => ∑ j : Fin endCoefficientDimension, Pj j s) p v = _
    rw [mvfderiv_finite_sum Finset.univ Pj
      (fun j => ((hPhi j).smul ((hPsi j w).of_le (by simp))).mdifferentiableAt (by simp)) v]
    apply Finset.sum_congr rfl
    intro j _
    change mvfderiv CModel (fun s => Φ j s • Ψ j w s) p v = _
    rw [mvfderiv_fun_smul ((hPhi j).mdifferentiableAt (by simp))
      ((hPsi j w).mdifferentiableAt (by simp))]
    rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,hPhid]
  have ht : dt q (fun _ => vN) =
      ∑ j : Fin endCoefficientDimension, (Φ j p • D j + Φ' j • X j q) :=
    same_native_first_chart_expansion S U dt hPartial q vN
  have hEach (j : Fin endCoefficientDimension) :
      framedEvaluation E q w (Φ j p • D j + Φ' j • X j q) =
        (Φ j p • mvfderiv CModel (Ψ j w) p v + Φ' j • Ψ j w p) +
          Bv (Φ j p • Ψ j w p) - Φ j p • Ψ j (Bv w) p := by
    have hCB := (native_frame_column_covariant_value S hGeom p hp q hqt j w).2 v
    change framedEvaluation E q w (D j) =
      mvfderiv CModel (Ψ j w) p v + Bv (Ψ j w p) - Ψ j (Bv w) p at hCB
    rw [(framedEvaluation E q w).map_add,(framedEvaluation E q w).map_smul,
      (framedEvaluation E q w).map_smul,hCB]
    change Φ j p • (_ + _ - _) + Φ' j • Ψ j w p = _
    rw [show Bv (Φ j p • Ψ j w p) = Φ j p • Bv (Ψ j w p) from
      (Bv.restrictScalars ℝ).map_smul (Φ j p) (Ψ j w p)]
    simp only [smul_sub,smul_add]
    abel
  rw [ht, map_sum]
  simp_rw [hEach]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hBder]
  change _ + (∑ j, (Bv.restrictScalars ℝ) (Φ j p • Ψ j w p)) - B (Bv w) p = _
  rw [← map_sum]
  change mvfderiv CModel (B w) p v + Bv (B w p) - B (Bv w) p = _
  rw [← (hAllGerm w).self_of_nhds, ← (hAllGerm (Bv w)).self_of_nhds,
    ← mvfderiv_congr_germ (hAllGerm w)]

open private fromColumn rebuild_operator from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private matrix matrix_injective op_ofOp ofOp matrix_smul matrix_identity from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private def actualOperatorColor : EndOp →L[ℝ] Color :=
  colorProjection.comp ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ)

private theorem actualOperatorColor_apply (T : EndModel) :
    actualOperatorColor (op T) = colorProjection T := rfl

private theorem outer_gauge_c1_and_nativeDerivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (U : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E U) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E U) dt a i β l z) →
      ∀ (p : Boundary K true × ℝ), 1 < p.2 →
        let q := outerPoint G p
        let A := outerGauge E U
        ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 A p ∧
        ∀ v : TangentSpace CModel p,
          let vN := mfderiv CModel (𝓡 4) (outerPoint G) p v
          let Bv := endBoundaryOperator S p v
          outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN))) =
            op (mvfderiv CModel A p v) + Bv.comp (op (A p)) - (op (A p)).comp Bv := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β U dt f hc hd p hp q A
  let c (w : SU2Model) (x : Boundary K true × ℝ) := op (A x) w
  have hh := outer_gauge_column_c1_and_derivative S hGeom U dt hc hd p hp
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hsum : ContMDiffAt CModel 𝓘(ℝ,EndOp) 1
      (fun x => ∑ i : Fin 2, fromColumn i (c (e i) x)) p :=
    ContMDiffAt.sum fun i _ =>
      ((fromColumn i).restrictScalars ℝ).contDiff.comp_contMDiffAt (hh (e i)).1
  have hOp : ContMDiffAt CModel 𝓘(ℝ,EndOp) 1 (fun x => op (A x)) p :=
    hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => (rebuild_operator (op (A x))).symm)
  let Iso := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model
  have hA : ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 A p := by
    have hh := (Iso.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contMDiffAt hOp
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun x => (Iso.symm_apply_apply (A x)).symm)
  refine ⟨hA,?_⟩
  intro v vN Bv
  apply ContinuousLinearMap.ext
  intro w
  let J : EndModel →L[ℝ] SU2Model := ((ContinuousLinearMap.apply ℂ SU2Model w).comp
    Iso.toContinuousLinearMap).restrictScalars ℝ
  have hJ := clm_mvfderiv_comp CModel J (hA.mdifferentiableAt (by simp))
  have hCol : mvfderiv CModel (c w) p v = op (mvfderiv CModel A p v) w :=
    DFunLike.congr_fun hJ v
  have h := (hh w).2 v
  change _ = mvfderiv CModel (c w) p v + Bv (c w p) - op (A p) (Bv w) at h
  rw [hCol] at h
  exact h

open private operatorMatrix operatorMatrix_comp matrix_entry matrix_add matrix_sub matrix_real_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open KnotHolonomy.Analysis.SU2AngularConnection (su2 Matrix2)
open scoped Matrix

private theorem actual_matrix_of_operator (A : Matrix2) :
    operatorMatrix (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) = A := by
  apply Matrix.ext
  intro i j
  let X := ofOp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A)
  have h := matrix_entry X i j
  rw [show matrix X = operatorMatrix (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) from
      congrArg operatorMatrix (op_ofOp _),op_ofOp] at h
  rw [h]
  change (A *ᵥ (EuclideanSpace.basisFun (Fin 2) ℂ j).ofLp) i = A i j
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single_one,Matrix.col_apply]

private theorem actual_color_matrix (η : Color) :
    matrix (AdjointModelIdentification.modelIdentification.val.symm η).val =
      SU2HilbertTrace.toMatrix η := by
  let M := AdjointModelIdentification.modelIdentification.val
  have he := AdjointModelIdentification.modelIdentification_full_value (M.symm η)
  rw [M.apply_symm_apply] at he
  apply Matrix.ext
  intro i j
  rw [matrix_entry]
  exact congrArg (fun T : Matrix2 => T i j) he.symm

private theorem color_preserves_original_commutator
    (A : EndModel) (hA : OriginalSU2 A) (B : su2) :
    actualOperatorColor
        ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (B : Matrix2)).comp (op A) -
          (op A).comp (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (B : Matrix2))) =
      SU2HilbertTrace.adjoint B (colorProjection A) := by
  let M := AdjointModelIdentification.modelIdentification.val
  let C := colorProjection A
  let L := M.symm (SU2HilbertTrace.adjoint B C)
  let f := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (B : Matrix2)
  have hMatrix : matrix A = scalarPart A • (1 : Matrix2) + SU2HilbertTrace.toMatrix C := by
    have h := congrArg matrix (framed_coordinates A hA).1
    rwa [matrix_add,matrix_real_smul,matrix_identity,actual_color_matrix] at h
  have hBracket : ofOp (f.comp (op A) - (op A).comp f) = L.val := by
    apply matrix_injective
    have hSub : ofOp (f.comp (op A) - (op A).comp f) =
        ofOp (f.comp (op A)) - ofOp ((op A).comp f) := map_sub _ _ _
    rw [hSub,matrix_sub]
    have h1 : matrix (ofOp (f.comp (op A))) = (B : Matrix2) * matrix A := by
      simp only [matrix,op_ofOp,operatorMatrix_comp,f,actual_matrix_of_operator]
    have h2 : matrix (ofOp ((op A).comp f)) = matrix A * (B : Matrix2) := by
      simp only [matrix,op_ofOp,operatorMatrix_comp,f,actual_matrix_of_operator]
    rw [h1,h2]
    change (B : Matrix2) * matrix A - matrix A * (B : Matrix2) =
      matrix (M.symm (SU2HilbertTrace.adjoint B C)).val
    rw [actual_color_matrix,SU2HilbertTrace.toMatrix_adjoint,hMatrix]
    rw [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul]
    abel
  change M (tangentPart (ofOp (f.comp (op A) - (op A).comp f))) =
    SU2HilbertTrace.adjoint B C
  rw [hBracket,tangentPart_fixed]
  exact M.apply_symm_apply _

private def outgoingColor {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E) (p : Boundary K true × ℝ) : Color :=
  colorProjection (outerGauge E U p)

private theorem outgoing_color_c1_and_boundary_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let B := S.boundary true
    let DB := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
    ∀ (U : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 1),
      (∀ (p : Boundary K true × ℝ), 1 < p.2 →
        let q := outerPoint G p
        let A := outerGauge E U
        ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 A p ∧
        ∀ v : TangentSpace CModel p,
          let vN := mfderiv CModel (𝓡 4) (outerPoint G) p v
          let Bv := endBoundaryOperator S p v
          outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN))) =
            op (mvfderiv CModel A p v) + Bv.comp (op (A p)) - (op (A p)).comp Bv) →
      ∀ t : ℝ, 1 < t →
        let η := fun x : Boundary K true => outgoingColor E U (x,t)
        ContMDiff (𝓡 3) 𝓘(ℝ,Color) 1 η ∧
        ∀ (y : Boundary K true) (v : TangentSpace (𝓡 3) y),
          let p : Boundary K true × ℝ := (y,t)
          let q := outerPoint G p
          let vN := mfderiv CModel (𝓡 4) (outerPoint G) p (v,0)
          DB η y v = actualOperatorColor
            (outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN)))) := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P B DB U dt h t ht η
  let A := outerGauge E U
  let embed (y : Boundary K true) : Boundary K true × ℝ := (y,t)
  have hEmbed : ContMDiff (𝓡 3) CModel 1 embed := contMDiff_id.prodMk contMDiff_const
  have hAE : ContMDiff (𝓡 3) 𝓘(ℝ,EndModel) 1 (A ∘ embed) := by
    intro y
    exact ((h (embed y) ht).1).comp y (hEmbed y)
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ,Color) 1 η :=
    colorProjection.contDiff.comp_contMDiff hAE
  refine ⟨hη,?_⟩
  intro y v p q vN
  let b := tangentFormToSU2 (𝓡 3) B.val B.property.1 y v
  let T := outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN)))
  have hA := (h p ht).1
  have hCov : T = op (mvfderiv CModel A p (v,0)) +
      (endBoundaryOperator S p (v,0)).comp (op (A p)) -
      (op (A p)).comp (endBoundaryOperator S p (v,0)) := (h p ht).2 (v,0)
  have hPsi : OriginalSU2 (A p) := (outer_framed_value E U y t).1
  have hEmb := (hasMFDerivAt_id (I := 𝓡 3) y).prodMk
    (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) (x := y) t)
  have hChain := mvfderiv_comp_apply y (hA.mdifferentiableAt (by simp)) hEmb.mdifferentiableAt v
  rw [hEmb.mfderiv] at hChain
  have hProj := clm_mvfderiv_comp (𝓡 3) colorProjection ((hAE y).mdifferentiableAt (by simp))
  have hDiff : mvfderiv (𝓡 3) η y v = colorProjection (mvfderiv CModel A p (v,0)) := by
    exact (DFunLike.congr_fun hProj v).trans (congrArg colorProjection hChain)
  change DB η y v = actualOperatorColor T
  rw [hilbertNativeAdjointConnection_apply,hDiff,hCov,add_sub_assoc,map_add,actualOperatorColor_apply]
  have hBracket := color_preserves_original_commutator (A p) hPsi b
  exact congrArg (fun X : Color => colorProjection (mvfderiv CModel A p (v,0)) + X) hBracket.symm

open private norm_oneForm_eval actual_adjoint_operator_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit

private theorem actual_high_reads_dominate_exact_product_in_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hEnd : S.EndWeightConditions (fun e => e = false)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    let g := S.metricData.metric
    let μ := S.measure
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let Tensor := ASDAdjoint.CovariantTensor E
    let m := S.order
    let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 m
    let PH := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight
    ∀ (f₀ f₁ f₂ : WW) (a₀ a₁ a₂ : Tensor 1), PH f₀ a₀ → PH f₁ a₁ → PH f₂ a₂ →
      ∀ (U : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 1),
        (∀ q : P, ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
            U.map q (ASDAdjoint.AdjointFiber.toEnd _ ((a₀+a₁) q (fun _ => v)) w) -
            ASDAdjoint.AdjointFiber.toEnd _ ((a₀+a₂) q (fun _ => v)) (U.map q w)) →
        ∃ W : P → ℝ, MemLp W 2 μ ∧ (∀ q, 0 ≤ W q) ∧
          ∀ q : P, ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
            ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
              W q * Real.sqrt (g.tensor q v v) * ‖w‖ := by
  classical
  intro G P E J H g μ Aref Dref
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Tensor m WW PH f₀ f₁ f₂ a₀ a₁ a₂ hf₀ hf₁ hf₂ U dt hProd
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let R (q : P) := originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
  let N (a : Tensor 1) (q : P) := ‖R q (a q)‖
  have hN (f : WW) (a : Tensor 1) (hf : PH f a) : MemLp (N a) 2 μ := by
    let z := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 m f
    have hval (q : P) : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a q =
        R q (a q) := by
      apply PiLp.ext
      intro j
      simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
    have hMeas : AEStronglyMeasurable (fun q => S.weight q • z q) μ :=
      hEnd.1.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)
    have hLp : MemLp (fun q => S.weight q • z q) 2 μ := by
      apply (Lp.memLp z).mono hMeas
      exact Eventually.of_forall fun q => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hEnd.1.2.1 q).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hEnd.1.2.1 q).2
    have he : (fun q => S.weight q • z q) =ᵐ[μ] fun q => R q (a q) := by
      filter_upwards [hf] with q hq
      exact hq.symm.trans (hval q)
    exact (hLp.ae_eq he).norm
  let L : ASDAdjoint.AdjointModel →L[ℝ] EndOp := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  have hLn : 0 ≤ ‖L‖ := norm_nonneg L
  let k := 4 * ‖L‖
  have hk : 0 ≤ k := mul_nonneg (by norm_num) hLn
  let W (q : P) := k * (2 * N a₀ q + N a₁ q + N a₂ q)
  have hW : MemLp W 2 μ := by
    exact (((hN f₀ a₀ hf₀).const_smul (2 : ℝ)).add
      (hN f₁ a₁ hf₁)).add (hN f₂ a₂ hf₂) |>.const_smul k
  have hBound (a : Tensor 1) (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
      ‖ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) w‖ ≤
        k * N a q * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    have h₁ := actual_adjoint_operator_bound E J q (a q (fun _ => v)) w
    have h₂ := norm_oneForm_eval g b q (a q) v
    refine h₁.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ hLn) (norm_nonneg _)).trans_eq ?_)
    dsimp only [k,N,R,L]
    ring
  have hAdd (a c : Tensor 1) (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
      ‖ASDAdjoint.AdjointFiber.toEnd _ ((a+c) q (fun _ => v)) w‖ ≤
        k * (N a q + N c q) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    apply (hBound (a+c) q v w).trans
    have hsum : N (a+c) q ≤ N a q + N c q := by
      change ‖R q (a q + c q)‖ ≤ _
      rw [map_add]
      exact norm_add_le _ _
    gcongr
  refine ⟨W,hW,fun q => by dsimp only [W,N]; positivity,?_⟩
  intro q v w
  rw [hProd]
  refine (norm_sub_le _ _).trans ?_
  rw [actual_gauge_norm E U]
  calc
    _ ≤ k * (N a₀ q + N a₁ q) * Real.sqrt (g.tensor q v v) * ‖w‖ +
        k * (N a₀ q + N a₂ q) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
      apply add_le_add (hAdd a₀ a₁ q v w)
      simpa only [actual_gauge_norm E U] using hAdd a₀ a₂ q v (U.map q w)
    _ = _ := by dsimp only [W]; ring

private theorem outer_framed_operator_le
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (p : Boundary K true × ℝ)
    (A : E.Fiber (outerPoint G p) →L[ℂ] E.Fiber (outerPoint G p)) (c : ℝ)
    (hc : 0 ≤ c) (hA : ∀ w, ‖A w‖ ≤ c * ‖w‖) :
    ‖outer_framed_operator E (outerPoint G p) A‖ ≤ c := by
  let q := outerPoint G p
  let e := outer_trivialization E
  obtain ⟨L,hL⟩ := outer_frame_isometry E p.1 p.2
  have hq : q ∈ e.baseSet := outer_trivialization_base E p.1 p.2
  have hBack (w : SU2Model) : e.symm q w = L.symm w := by
    apply L.injective
    rw [L.apply_symm_apply]
    have hL' := hL (e.symm q w)
    change L (e.symm q w) = (e ⟨q,e.symm q w⟩).2 at hL'
    exact hL'.trans (congrArg Prod.snd (e.apply_mk_symm hq w))
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  rw [outer_framed_operator_apply E q hq, hBack]
  have he : L (A (L.symm w)) = ASDReference.endCoefficient E true q (A (L.symm w)) :=
    hL (A (L.symm w))
  rw [← he,L.norm_map]
  simpa only [L.symm.norm_map] using hA (L.symm w)

private abbrev timeVol : Measure TailTime := (volume : Measure ℝ).comap Subtype.val

private def outgoingRhs {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (U : ContinuousGauge S.bundle) (t : ℝ) :
    FixedCone.NativeField (ASDGeometry.endKnot (K := K) true) :=
  fun y => (0, -(hilbertNativeAdjointConnection (𝓡 3) (S.boundary true).val
    (S.boundary true).property.1 (fun x => outgoingColor S.bundle U (x,t)) y))

private theorem spatial_frame_derivative_continuous
    {K : Representative} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Boundary K true × ℝ → F)
    (hf : ∀ p : Boundary K true × ℝ, 1 < p.2 → ContMDiffAt CModel 𝓘(ℝ,F) 1 f p)
    (Y : ∀ y : Boundary K true, TangentSpace (𝓡 3) y)
    (hY : Continuous (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) (Boundary K true)))) :
    ContinuousOn (fun p : Boundary K true × ℝ => mvfderiv CModel f p (Y p.1,0))
      (Prod.snd ⁻¹' Ioi (1 : ℝ)) := by
  let M := Boundary K true
  let Ω : Set (M × ℝ) := Prod.snd ⁻¹' Ioi (1 : ℝ)
  have hΩ : IsOpen Ω := isOpen_Ioi.preimage continuous_snd
  have hF : ContMDiffOn CModel 𝓘(ℝ,F) 1 f Ω :=
    fun p hp => (hf p hp).contMDiffWithinAt
  let zeroT (t : ℝ) : TangentBundle 𝓘(ℝ,ℝ) ℝ := ⟨t,0⟩
  have hzs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞ zeroT :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,ℝ))
  have hz : Continuous zeroT := hzs.continuous
  let L (p : M × ℝ) : TangentBundle CModel (M × ℝ) := ⟨p,(Y p.1,0)⟩
  have hL : Continuous L := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) (M := M) (M' := ℝ) (n := ∞)).continuous.comp
      ((hY.comp continuous_fst).prodMk (hz.comp continuous_snd))
  let tF := tangentMapWithin CModel 𝓘(ℝ,F) f Ω
  have hT := hF.continuousOn_tangentMapWithin (by simp) hΩ.uniqueMDiffOn
  have hₒ : Continuous (fun v : TangentBundle 𝓘(ℝ,F) F => v.2) :=
    (contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ,F)) (n := ∞)).continuous
  have h := hₒ.comp_continuousOn (hT.comp hL.continuousOn (fun p hp => hp))
  apply h.congr
  intro p hp
  have he := mfderivWithin_eq_mfderiv (hΩ.uniqueMDiffWithinAt hp)
    ((hf p hp).mdifferentiableAt (by simp))
  change mvfderiv CModel f p (Y p.1,0) =
    (mfderivWithin CModel 𝓘(ℝ,F) f Ω p) (Y p.1,0)
  rw [he]
  rfl

open scoped Matrix Matrix.Norms.Elementwise in
private theorem outgoing_rhs_coefficients_continuous
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ)) (z₀ : Circle)
    (U : ContinuousGauge S.bundle)
    (hA : ∀ p : Boundary K true × ℝ, 1 < p.2 →
      ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 (outerGauge S.bundle U) p) :
    Continuous (fun z : Boundary K true × TailTime =>
      FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) true) (ν : ℝ) z₀
        (outgoingRhs S U z.2.val) z.1) := by
  let C := ASDGeometry.endKnot (K := K) true
  let M := Boundary K true
  let Ω : Set (M × ℝ) := Prod.snd ⁻¹' Ioi (1 : ℝ)
  let B := S.boundary true
  let η := outgoingColor S.bundle U
  have hη (p : M × ℝ) (hp : 1 < p.2) : ContMDiffAt CModel 𝓘(ℝ,Color) 1 η p :=
    colorProjection.contDiff.comp_contMDiffAt (hA p hp)
  have hηC : ContinuousOn η Ω := fun p hp => (hη p hp).continuousAt.continuousWithinAt
  let emb (z : M × TailTime) : M × ℝ := (z.1,z.2.val)
  have hemb : Continuous emb := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : MapsTo emb univ Ω := fun z _ => z.2.property
  have hEach (i : Fin 3) :
      Continuous (fun z : M × TailTime => (outgoingRhs S U z.2.val z.1).2
        (patchedConeFrame C (ν : ℝ) z₀ z.1 i)) := by
    let Y (y : M) := patchedConeFrame C (ν : ℝ) z₀ y i
    have hY : Continuous (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) M)) :=
      (patchedConeFrame_contMDiff C hν.ne' z₀ i).continuous
    have hd₀ := spatial_frame_derivative_continuous η hη Y hY
    have hd : Continuous (fun z : M × TailTime =>
        mvfderiv CModel η (emb z) (Y z.1,0)) :=
      continuousOn_univ.mp (hd₀.comp hemb.continuousOn hm)
    let b (y : M) := tangentFormToSU2 (𝓡 3) B.val B.property.1 y (Y y)
    let matOp (a : Matrix2) : EndOp := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
    have hMat : Continuous matOp :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    let Bout := fun y : M => matOp (B.val y (Y y))
    have hB : Continuous Bout := hMat.comp (B.property.2.continuous.comp hY)
    let A := outerGauge S.bundle U
    have hA₀ : ContinuousOn A Ω := fun p hp => (hA p hp).continuousAt.continuousWithinAt
    have hAc : Continuous (A ∘ emb) :=
      continuousOn_univ.mp (hA₀.comp hemb.continuousOn hm)
    have hOpA : Continuous (fun z : M × TailTime => op (A (emb z))) :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).continuous.comp hAc
    have hOpB : Continuous (fun z : M × TailTime => Bout z.1) := hB.comp continuous_fst
    let Cmt (z : M × TailTime) := actualOperatorColor
      ((Bout z.1).comp (op (A (emb z))) - (op (A (emb z))).comp (Bout z.1))
    have hAdj : Continuous Cmt :=
      actualOperatorColor.continuous.comp ((hOpB.clm_comp hOpA).sub (hOpA.clm_comp hOpB))
    apply (hd.add hAdj).neg.congr
    intro z
    symm
    change -((hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 (fun x => η (x,z.2.val)))
      z.1 (Y z.1)) = _
    rw [hilbertNativeAdjointConnection_apply]
    have hc := congrArg (fun A : TangentSpace (𝓡 3) z.1 →L[ℝ] Color => A (Y z.1))
      (mvfderiv_comp z.1 ((hη (emb z) z.2.property).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
    have he : mvfderiv (𝓡 3) (fun x => η (x,z.2.val)) z.1 (Y z.1) =
        mvfderiv CModel η (emb z) (Y z.1,0) := by
      simpa only [id_eq,mfderiv_prod_left,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply,Function.comp_def] using! hc
    have hCart : OriginalSU2 (A (emb z)) := (outer_framed_value S.bundle U z.1 z.2.val).1
    have ho : Cmt z = SU2HilbertTrace.adjoint (b z.1) (η (emb z)) :=
      color_preserves_original_commutator (A (emb z)) hCart (b z.1)
    rw [he]
    change -(_ + SU2HilbertTrace.adjoint (b z.1) (η (emb z))) = -(_ + Cmt z)
    rw [ho]
  unfold FixedCone.fieldCoordinates FixedCone.fiberCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Color)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact hEach 0
  · exact hEach 1
  · exact hEach 2

private theorem original_rhs_energy_from_actual_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (z₀ : Circle)
    (U : ContinuousGauge S.bundle) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    let C := ASDGeometry.endKnot (K := K) true
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let μc := patchedConeMeasure C (ν : ℝ)
    let Q := fun z : Boundary K true × TailTime => tailPoint G true z.1 z.2
    ∀ (R : Set P), Measurable Q → Measure.map Q (μc.prod timeVol) = μ.restrict R →
    ∀ (W : P → ℝ), MemLp W 2 μ → (∀ q, 0 ≤ W q) →
    ∀ (dt : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 1),
      (∀ p : Boundary K true × ℝ, 1 < p.2 →
        ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 (outerGauge E U) p) →
      (∀ (t : ℝ) (ht : 1 < t) (y : Boundary K true) (v : TangentSpace (𝓡 3) y),
        let p : Boundary K true × ℝ := (y,t)
        let q := outerPoint G p
        let vN := mfderiv CModel (𝓡 4) (outerPoint G) p (v,0)
        (outgoingRhs S U t y).2 v = -actualOperatorColor
          (outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN))))) →
      (∀ (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
          W q * Real.sqrt (S.metricData.metric.tensor q v v) * ‖w‖) →
      MemLp (fun z : Boundary K true × TailTime =>
        FixedCone.fieldCoordinates C (ν : ℝ) z₀ (outgoingRhs S U z.2.val) z.1) 2 (μc.prod timeVol) := by
  classical
  intro G E H C P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ μc Q R hQ hMap W hW hNon dt hA hDB hDt
  let F := fun z : Boundary K true × TailTime =>
    FixedCone.fieldCoordinates C (ν : ℝ) z₀ (outgoingRhs S U z.2.val) z.1
  have hF : Continuous F := outgoing_rhs_coefficients_continuous S hν z₀ U hA
  have hWp : MemLp (W ∘ Q) 2 (μc.prod timeVol) :=
    (hMap.symm ▸ hW.restrict R).comp_of_map hQ.aemeasurable
  let Bnd := ‖actualOperatorColor‖
  have hBnd : 0 ≤ Bnd := norm_nonneg actualOperatorColor
  have hW2 : MemLp (fun z => 3 * Bnd * W (Q z)) 2 (μc.prod timeVol) :=
    hWp.const_smul (3 * Bnd)
  apply hW2.mono' hF.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    let y := z.1
    let s := z.2
    let p : Boundary K true × ℝ := (y,s.val)
    let q := outerPoint G p
    have hq : q = Q z := outer_point_tail G y s
    let b := Bnd * W q
    have hb : 0 ≤ b := mul_nonneg hBnd (hNon q)
    have hi (i : Fin 3) : ‖(outgoingRhs S U s.val y).2 (patchedConeFrame C (ν : ℝ) z₀ y i)‖ ≤ b := by
      let v := patchedConeFrame C (ν : ℝ) z₀ y i
      let vN := mfderiv CModel (𝓡 4) (outerPoint G) p (v,0)
      let A := ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN))
      have hMetric : S.metricData.metric.tensor q vN vN = 1 := by
        have h := outer_point_velocity_metric S hGeom p s.property (v,0)
        change S.metricData.metric.tensor q vN vN =
          0 * 0 + patchedConeInner C (ν : ℝ) y v v at h
        rw [show patchedConeInner C (ν : ℝ) y v v = 1 by
          simpa only [v, ite_true] using patchedConeFrame_inner C hν.ne' z₀ y i i] at h
        simpa only [zero_mul,zero_add] using h
      have hA' : ‖outer_framed_operator E q A‖ ≤ W q := by
        apply outer_framed_operator_le E p A (W q) (hNon q)
        intro w
        have h := hDt q vN w
        rwa [hMetric,Real.sqrt_one,mul_one] at h
      have hx := hDB s.val s.property y v
      rw [hx,norm_neg]
      exact (actualOperatorColor.le_opNorm _).trans (mul_le_mul_of_nonneg_left hA' hBnd)
    have hNorm : ‖F z‖ ^ 2 =
        ∑ i : Fin 3, ‖(outgoingRhs S U s.val y).2 (patchedConeFrame C (ν : ℝ) z₀ y i)‖ ^ 2 := by
      change ‖FixedCone.fiberCoordinates C (ν : ℝ) z₀ y (outgoingRhs S U s.val y)‖ ^ 2 = _
      rw [FixedCone.fiberCoordinates_norm_sq C hν.ne']
      simp only [FixedCone.extendedInner,FixedCone.coloredCometric_frame C hν.ne',
        inner_zero_left,zero_add,real_inner_self_eq_norm_sq,outgoingRhs]
    have hsq : ‖F z‖ ^ 2 ≤ (3 * b) ^ 2 := by
      rw [hNorm]
      calc
        _ ≤ ∑ _i : Fin 3, b ^ 2 := Finset.sum_le_sum
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
        _ = 3 * b ^ 2 := by norm_num [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        _ ≤ _ := by nlinarith [sq_nonneg b]
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hb)).mp hsq
    calc
      _ ≤ 3 * b := hh
      _ = (3 * Bnd) * W (Q z) := by dsimp only [b]; rw [hq]; ring

private def tailEnergy {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    (μ : Measure M) (η : M × ℝ → F) (t : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun r => ∫ y, ‖η (y,r)‖ ^ 2 ∂μ) t

private theorem integrate_actual_slice_gap
    {M F Form : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [NormedAddCommGroup F] [NormedAddCommGroup Form]
    (μ : Measure M) [IsFiniteMeasure μ] (η : M × ℝ → F) (rhs : M × TailTime → Form)
    (hη : Continuous (fun z : M × TailTime => η (z.1,z.2.val))) (hRhs : Continuous rhs)
    (hLp : MemLp rhs 2 (μ.prod timeVol)) {γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ t : TailTime, MemLp (fun y => rhs (y,t)) 2 μ →
      γ ^ 2 * (∫ y, ‖η (y,t.val)‖ ^ 2 ∂μ) ≤ ∫ y, ‖rhs (y,t)‖ ^ 2 ∂μ) :
    Integrable (tailEnergy μ η) volume := by
  let τ := timeVol
  let E (t : ℝ) := ∫ y, ‖η (y,t)‖ ^ 2 ∂μ
  let F (z : M × TailTime) := ‖rhs z‖ ^ 2
  have hF : Integrable F (μ.prod τ) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hS : ∀ᵐ t ∂τ, MemLp (fun y => rhs (y,t)) 2 μ := by
    filter_upwards [hF.prod_left_ae] with t ht
    apply (memLp_two_iff_integrable_sq_norm
      (hRhs.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mpr
    exact ht
  have hInt : Integrable (fun t : TailTime => (∫ y, F (y,t) ∂μ) / γ ^ 2) τ :=
    hF.integral_prod_right.div_const _
  have hMeas : StronglyMeasurable (fun t : TailTime => E t.val) := by
    have h : StronglyMeasurable (fun z : M × TailTime => ‖η (z.1,z.2.val)‖ ^ 2) :=
      (hη.norm.pow 2).stronglyMeasurable
    exact h.integral_prod_left'
  have hE : Integrable (fun t : TailTime => E t.val) τ := by
    apply hInt.mono' hMeas.aestronglyMeasurable
    filter_upwards [hS] with t ht
    have hnon : 0 ≤ E t.val := integral_nonneg fun y => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    apply (le_div_iff₀ (pow_pos hγ 2)).mpr
    simpa only [mul_comm,E,F] using hGap t ht
  change Integrable ((Ioi (1 : ℝ)).indicator E) volume
  rw [integrable_indicator_iff measurableSet_Ioi]
  change Integrable E ((volume : Measure ℝ).restrict (Ioi (1 : ℝ)))
  rw [← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff]
  exact hE

private theorem patched_cone_zero_pair (K : Representative) (ν : ℝ)
    (q : KnotHolonomy.Family.KnotComplement.Complement K) :
    patchedConeInner K ν q 0 0 = 0 := by
  simpa only [zero_smul,zero_mul] using
    patchedConeInner_smul_left K ν (0 : ℝ) q 0 0

open scoped Matrix Matrix.Norms.Elementwise in
private theorem spatial_time_bounds_for_same_color
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (U : ContinuousGauge S.bundle) {M : ℝ} (hM : 0 ≤ M) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ (dt : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 1),
      (∀ p : Boundary K true × ℝ, 1 < p.2 →
        let q := outerPoint G p
        let A := outerGauge E U
        ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 A p ∧
        ∀ v : TangentSpace CModel p,
          let vN := mfderiv CModel (𝓡 4) (outerPoint G) p v
          let Bv := endBoundaryOperator S p v
          outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN))) =
            op (mvfderiv CModel A p v) + Bv.comp (op (A p)) - (op (A p)).comp Bv) →
      (∀ (p : Boundary K true × ℝ), 1 < p.2 → let q := outerPoint G p
        ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
          M * Real.sqrt (S.metricData.metric.tensor q v v) * ‖w‖) →
      ∃ b : TangentBundle (𝓡 3) (Boundary K true) → ℝ, Continuous b ∧
        ∀ p : Boundary K true × ℝ, 1 < p.2 →
          (∀ v : TangentSpace (𝓡 3) p.1,
            ‖mvfderiv CModel (outgoingColor E U) p (v,0)‖ ≤ b ⟨p.1,v⟩) ∧
          ‖mvfderiv CModel (outgoingColor E U) p (0,1)‖ ≤ ‖actualOperatorColor‖ * M := by
  classical
  intro G E H P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro dt hA hDt
  let C := ASDGeometry.endKnot (K := K) true
  let B := S.boundary true
  let j (a : Matrix2) : EndOp := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
  have hj : Continuous j :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  let b (z : TangentBundle (𝓡 3) (Boundary K true)) : ℝ :=
    ‖actualOperatorColor‖ * (M * Real.sqrt (patchedConeInner C (ν : ℝ) z.proj z.2 z.2) +
      2 * ‖j (B.val z.proj z.2)‖)
  have hb : Continuous b :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_sqrt.comp (patchedConeInner_quadratic_contMDiff C (ν : ℝ)).continuous)).add
        (continuous_const.mul (hj.comp B.property.2.continuous).norm))
  refine ⟨b,hb,?_⟩
  intro p hp
  let q := outerPoint G p
  let A := outerGauge E U
  have hU : ‖op (A p)‖ ≤ 1 := by
    apply outer_framed_operator_le E p _ 1 zero_le_one
    intro w
    change ‖U.map q w‖ ≤ 1 * ‖w‖
    rw [actual_gauge_norm E U,one_mul]
  have hGen (v : TangentSpace CModel p) :
      ‖mvfderiv CModel (outgoingColor E U) p v‖ ≤
        ‖actualOperatorColor‖ *
          (M * Real.sqrt (v.2*v.2 + patchedConeInner C (ν : ℝ) p.1 v.1 v.1) +
            2 * ‖endBoundaryOperator S p v‖) := by
    let vN := mfderiv CModel (𝓡 4) (outerPoint G) p v
    let Bv := endBoundaryOperator S p v
    let T := outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN)))
    let dA := op (mvfderiv CModel A p v)
    have ht : T = dA + Bv.comp (op (A p)) - (op (A p)).comp Bv := (hA p hp).2 v
    have hd : dA = T - Bv.comp (op (A p)) + (op (A p)).comp Bv := by
      rw [ht]
      abel
    have hTp : ‖T‖ ≤ M * Real.sqrt (v.2*v.2 + patchedConeInner C (ν : ℝ) p.1 v.1 v.1) := by
      have hQ := outer_point_velocity_metric S hGeom p hp v
      have hh : ‖T‖ ≤ M * Real.sqrt (S.metricData.metric.tensor q vN vN) :=
        outer_framed_operator_le E p _ _ (mul_nonneg hM (Real.sqrt_nonneg _)) (hDt p hp vN)
      exact hh.trans_eq (congrArg (fun x => M * Real.sqrt x) hQ)
    have hBc : ‖Bv.comp (op (A p))‖ ≤ ‖Bv‖ :=
      (Bv.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
    have hAc : ‖(op (A p)).comp Bv‖ ≤ ‖Bv‖ :=
      ((op (A p)).opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
    have hProj := clm_mvfderiv_comp CModel colorProjection (((hA p hp).1).mdifferentiableAt (by simp))
    have hProj' : mvfderiv CModel (outgoingColor E U) p v = actualOperatorColor dA :=
      DFunLike.congr_fun hProj v
    rw [hProj']
    refine (actualOperatorColor.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [hd]
    calc
      _ ≤ ‖T - Bv.comp (op (A p))‖ + ‖(op (A p)).comp Bv‖ := norm_add_le _ _
      _ ≤ ‖T‖ + ‖Bv.comp (op (A p))‖ + ‖(op (A p)).comp Bv‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by
        have h := add_le_add (add_le_add hTp hBc) hAc
        dsimp only [Bv] at h
        linarith
  constructor
  · intro v
    have h := hGen (v,0)
    simpa only [b,endBoundaryOperator,j,B,zero_mul,zero_add] using h
  · have h := hGen (0,1)
    have hBv : endBoundaryOperator S p (0,1) = 0 := by
      change j (B.val p.1 0) = 0
      rw [show B.val p.1 0 = 0 from map_zero (B.val p.1)]
      exact map_zero (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    simpa only [hBv,norm_zero,mul_zero,one_mul,patched_cone_zero_pair C (ν : ℝ),
      add_zero,Real.sqrt_one,mul_one] using h

private theorem patch_spatial_chart_lipschitz
    {K : Representative} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : Boundary K true × ℝ → F)
    (hη : ∀ p : Boundary K true × ℝ, 1 < p.2 → ContMDiffAt CModel 𝓘(ℝ,F) 1 η p)
    (b : TangentBundle (𝓡 3) (Boundary K true) → ℝ) (hb : Continuous b)
    (hder : ∀ p : Boundary K true × ℝ, 1 < p.2 →
      ∀ v : TangentSpace (𝓡 3) p.1, ‖mvfderiv CModel η p (v,0)‖ ≤ b ⟨p.1,v⟩)
    (y : Boundary K true) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      let e := extChartAt (𝓡 3) y
      ∀ (s : ℝ), 1 < s → ∀ z ∈ e.source, dist (e z) (e y) ≤ r →
        ‖η (z,s) - η (y,s)‖ ≤ M * dist (e z) (e y) := by
  classical
  let C := Boundary K true
  let e := extChartAt (𝓡 3) y
  let ξ := e y
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hy : y ∈ e.source := mem_extChartAt_source y
  have hx : ξ ∈ e.target := e.map_source hy
  have hopen : IsOpen e.target := isOpen_extChartAt_target y
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen ξ hx
  let D := Metric.closedBall ξ (r/2)
  have hD : D ⊆ e.target := (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hCompact : IsCompact D := isCompact_closedBall _ _
  let Vfield (i : Fin 3) (z : C) := nativeChartCoordinateField (𝓡 3) y (B i) z
  let Kf (i : Fin 3) (x : Model 3) :=
    b (⟨e.symm x,Vfield i (e.symm x)⟩ : TangentBundle (𝓡 3) C)
  have hKc (i : Fin 3) : ContinuousOn (Kf i) D := by
    intro x hxD
    have htx := hD hxD
    have hf := nativeChartCoordinateField_contMDiffAt (𝓡 3) y (B i) (e.map_target htx)
    have hg := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (x := y) (n := 1) x htx).contMDiffAt
      (hopen.mem_nhds htx)
    exact ((hb.continuousAt.comp (hf.comp x hg).continuousAt)).continuousWithinAt
  have hex (i : Fin 3) : ∃ L : ℝ, ∀ x ∈ D, Kf i x ≤ L := by
    obtain ⟨L,hL⟩ := (hCompact.image_of_continuousOn (hKc i)).bddAbove
    exact ⟨L,fun x hxD => hL ⟨x,hxD,rfl⟩⟩
  choose L hL using hex
  let W := ∑ i : Fin 3, max 0 (L i)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  obtain ⟨m,hm,hNorm⟩ := B.exists_opNorm_le (F := F)
  let Mx := m * W
  have hMx : 0 ≤ Mx := mul_nonneg hm.le hW
  let ηs (t : ℝ) (x : Model 3) := η (e.symm x,t)
  have hDiff (t : ℝ) (ht : 1 < t) (x : Model 3) (hxD : x ∈ D) :
      DifferentiableAt ℝ (ηs t) x ∧ ‖fderiv ℝ (ηs t) x‖ ≤ Mx := by
    have htx := hD hxD
    let p : C × ℝ := (e.symm x,t)
    have he := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (x := y) (n := 1) x htx).contMDiffAt
      (hopen.mem_nhds htx)
    have htconst : ContMDiffAt 𝓘(ℝ,Model 3) 𝓘(ℝ,ℝ) 1 (fun _ : Model 3 => t) x := contMDiffAt_const
    have hc : ContMDiffAt 𝓘(ℝ,Model 3) CModel 1 (fun z => (e.symm z,t)) x := he.prodMk htconst
    have hf : ContMDiffAt 𝓘(ℝ,Model 3) 𝓘(ℝ,F) 1 (ηs t) x :=
      (hη p ht).comp x hc
    refine ⟨hf.contDiffAt.differentiableAt (by simp),hNorm hW (fun i => ?_)⟩
    have hE := (he.mdifferentiableAt (by simp)).hasMFDerivAt
    have hC := hE.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ,Model 3)) (I' := 𝓘(ℝ,ℝ)) (x := x) t)
    have h := mvfderiv_comp_apply x ((hη p ht).mdifferentiableAt (by simp)) hC.mdifferentiableAt (B i)
    rw [mvfderiv_eq_fderiv,hC.mfderiv] at h
    have heval := nativeChartCoordinateField_inverseChart (𝓡 3) y (B i) htx
    change fderiv ℝ (ηs t) x (B i) =
      mvfderiv CModel η p ((mfderiv 𝓘(ℝ,Model 3) (𝓡 3) e.symm x) (B i),0) at h
    change Vfield i (e.symm x) = (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) e.symm x) (B i) at heval
    rw [← heval] at h
    rw [h]
    exact (hder p ht _).trans ((hL i x hxD).trans
      ((le_max_right 0 _).trans (Finset.single_le_sum
        (f := fun i => max 0 (L i)) (fun j _ => le_max_left _ _) (Finset.mem_univ i))))
  refine ⟨r/2,Mx,half_pos hr,hMx,?_⟩
  intro e₀ s hs z hz hdist
  have hzD : e z ∈ D := Metric.mem_closedBall.mpr hdist
  have hxD : ξ ∈ D := Metric.mem_closedBall_self (by positivity)
  have hCv : Convex ℝ D := convex_closedBall ξ (r/2)
  have hS : ‖ηs s (e z) - ηs s ξ‖ ≤ Mx * ‖e z - ξ‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := ηs s) (s := D)
      (fun x hx => (hDiff s hs x hx).1) (fun x hx => (hDiff s hs x hx).2) hCv hxD hzD
  have hez : e.symm (e z) = z := e.left_inv hz
  have hey : e.symm ξ = y := e.left_inv hy
  dsimp only [ηs] at hS
  rw [hez,hey] at hS
  change ‖η (z,s) - η (y,s)‖ ≤ Mx * dist (e z) ξ
  rwa [dist_eq_norm]

private theorem patch_time_ray_lipschitz
    {K : Representative} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : Boundary K true × ℝ → F)
    (hη : ∀ p : Boundary K true × ℝ, 1 < p.2 → ContMDiffAt CModel 𝓘(ℝ,F) 1 η p)
    (M : ℝ)
    (hder : ∀ p : Boundary K true × ℝ, 1 < p.2 →
        ‖mvfderiv CModel η p (0,1)‖ ≤ M)
    (y : Boundary K true) (t s : ℝ) (ht : 1 < t) (hs : 1 < s) :
    ‖η (y,s) - η (y,t)‖ ≤ M * ‖s-t‖ := by
  have hTime (s : ℝ) (hs : 1 < s) :
      DifferentiableAt ℝ (fun t => η (y,t)) s ∧ ‖deriv (fun t => η (y,t)) s‖ ≤ M := by
    let f (t : ℝ) : Boundary K true × ℝ := (y,t)
    have hC : HasMFDerivAt 𝓘(ℝ,ℝ) CModel f s
        ((0 : ℝ →L[ℝ] Model 3).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 3) (x := s) y).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ,ℝ)) s)
    have hh := (hη (y,s) hs).mdifferentiableAt (by simp)
    have hd := (hh.comp s hC.mdifferentiableAt).differentiableAt
    have h := mvfderiv_comp_apply s hh hC.mdifferentiableAt (1 : ℝ)
    rw [mvfderiv_eq_fderiv,hC.mfderiv] at h
    change deriv (fun t => η (y,t)) s = mvfderiv CModel η (y,s) (0,1) at h
    exact ⟨hd,by rw [h]; exact hder (y,s) hs⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hTime x hx).1) (fun x hx => (hTime x hx).2)
    (convex_Ioi (1 : ℝ)) ht hs

private theorem mul_le_quarter_of_radius {M d ε : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hr : d ≤ ε / (4 * (M+1))) : M*d ≤ ε/4 := by
  have hpos : 0 < 4 * (M+1) := by positivity
  have hm := (le_div_iff₀ hpos).mp hr
  nlinarith only [hm,hd]

private theorem combined_spatial_time_patch
    {X E F : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [NormedAddCommGroup F]
    (e : X → E) (U : Set X) (hU : IsOpen U) (he : ContinuousOn e U)
    (η : X × ℝ → F) (y : X) (hy : y ∈ U) {r L M ε : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 < ε)
    (hSpace : ∀ (s : ℝ), 1 < s → ∀ z ∈ U, dist (e z) (e y) ≤ r →
      ‖η (z,s) - η (y,s)‖ ≤ L * dist (e z) (e y))
    (hTime : ∀ t s : ℝ, 1 < t → 1 < s → ‖η (y,s) - η (y,t)‖ ≤ M * ‖s-t‖) :
    ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∃ τ > 0, ∀ t : ℝ, 2 ≤ t → ∀ s ∈ Ioo t (t+τ), ∀ z ∈ V,
        ‖η (z,s) - η (y,t)‖ < ε := by
  let ρ : ℝ := min r (ε/(4*(L+1)))
  let τ : ℝ := ε/(4*(M+1))
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hρ : 0 < ρ := lt_min hr (div_pos hε (mul_pos h4 (add_pos_of_nonneg_of_pos hL zero_lt_one)))
  have hτ : 0 < τ := div_pos hε (mul_pos h4 (add_pos_of_nonneg_of_pos hM zero_lt_one))
  let V : Set X := U ∩ e ⁻¹' Metric.ball (e y) ρ
  have hV : IsOpen V := he.isOpen_inter_preimage hU Metric.isOpen_ball
  have hyV : y ∈ V := ⟨hy, Metric.mem_ball_self hρ⟩
  refine ⟨V,hV,hyV,τ,hτ,?_⟩
  intro t ht s hs z hz
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht
  have hs1 : 1 < s := ht1.trans hs.1
  obtain ⟨hzU,hzball⟩ := hz
  have hdist : dist (e z) (e y) ≤ ρ := (Metric.mem_ball.mp hzball).le
  have hSp : ‖η (z,s) - η (y,s)‖ ≤ L * dist (e z) (e y) :=
    hSpace s hs1 z hzU (hdist.trans (min_le_left _ _))
  have hSp' : L * dist (e z) (e y) ≤ ε / 4 :=
    mul_le_quarter_of_radius hL dist_nonneg (hdist.trans (min_le_right _ _))
  have hst : ‖s-t‖ ≤ τ := by
    rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs.1)]
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hs.2.le)
  have hTime' : M * ‖s-t‖ ≤ ε / 4 := mul_le_quarter_of_radius hM (norm_nonneg _) hst
  calc
    _ ≤ ‖η (z,s) - η (y,s)‖ + ‖η (y,s) - η (y,t)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (η (z,s)) (η (y,s)) (η (y,t))
    _ ≤ ε/4 + ε/4 := add_le_add (hSp.trans hSp') ((hTime t s ht1 hs1).trans hTime')
    _ < ε := by linarith only [hε]

private theorem cone_tail_uniform_patch
    {K : Representative} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : Boundary K true × ℝ → F)
    (hη : ∀ p : Boundary K true × ℝ, 1 < p.2 → ContMDiffAt CModel 𝓘(ℝ,F) 1 η p)
    (b : TangentBundle (𝓡 3) (Boundary K true) → ℝ) (hb : Continuous b)
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ p : Boundary K true × ℝ, 1 < p.2 →
      (∀ v : TangentSpace (𝓡 3) p.1, ‖mvfderiv CModel η p (v,0)‖ ≤ b ⟨p.1,v⟩) ∧
        ‖mvfderiv CModel η p (0,1)‖ ≤ M)
    (y : Boundary K true) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set (Boundary K true), IsOpen V ∧ y ∈ V ∧
      ∃ τ > 0, ∀ t : ℝ, 2 ≤ t → ∀ s ∈ Ioo t (t+τ), ∀ z ∈ V,
        ‖η (z,s) - η (y,t)‖ < ε := by
  obtain ⟨r,L,hr,hL,hSpace⟩ :=
    patch_spatial_chart_lipschitz η hη b hb (fun p hp => (hder p hp).1) y
  let e := extChartAt (𝓡 3) y
  have hU : IsOpen e.source := isOpen_extChartAt_source y
  have he : ContinuousOn (e : Boundary K true → Model 3) e.source :=
    continuousOn_extChartAt (I := 𝓡 3) y
  have hy : y ∈ e.source := mem_extChartAt_source y
  have hTime : ∀ t s : ℝ, 1 < t → 1 < s → ‖η (y,s) - η (y,t)‖ ≤ M * ‖s-t‖ :=
    patch_time_ray_lipschitz η hη M (fun p hp => (hder p hp).2) y
  exact combined_spatial_time_patch (e : Boundary K true → Model 3) e.source hU he η y hy
    hr hL hM hε hSpace hTime

private theorem same_color_vanishes_on_each_ray
    {K : Representative} {ν : ℝ} (hν : 0 < ν)
    (η : Boundary K true × ℝ → Color)
    (hInt : Integrable (tailEnergy (patchedConeMeasure (ASDGeometry.endKnot (K := K) true) ν) η) volume)
    (hLp : ∀ t : ℝ, 1 < t → MemLp (fun y => η (y,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) true) ν))
    (hPatch : ∀ (y : Boundary K true) (ε : ℝ), 0 < ε →
      ∃ V : Set (Boundary K true), IsOpen V ∧ y ∈ V ∧
        ∃ τ > 0, ∀ t : ℝ, 2 ≤ t → ∀ s ∈ Ioo t (t+τ), ∀ z ∈ V,
          ‖η (z,s) - η (y,t)‖ < ε) :
    ∀ y : Boundary K true, Tendsto (fun t => η (y,t)) atTop (𝓝 0) := by
  intro y
  let C := ASDGeometry.endKnot (K := K) true
  let μ := patchedConeMeasure C ν
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite C hν
  letI : μ.IsOpenPosMeasure := FixedCone.patchedConeMeasure_fullSupport C hν.ne'
  let E := tailEnergy μ η
  apply scalar_tail_vanishes_from_fixed_patch _ E hInt
  · intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [show E t = ∫ z, ‖η (z,t)‖ ^ 2 ∂μ from indicator_of_mem ht _]
      exact integral_nonneg (fun _ => sq_nonneg _)
    · rw [show E t = 0 from indicator_of_notMem ht _]
  · intro ε hε
    obtain ⟨V,hV,hy,τ,hτ,hOsc⟩ := hPatch y (ε/2) (half_pos hε)
    have hMass : 0 < μ.real V :=
      ENNReal.toReal_pos (hV.measure_pos μ ⟨y,hy⟩).ne' (measure_ne_top _ _)
    let c := μ.real V * (ε/2)^2
    refine ⟨τ,c,hτ,mul_pos hMass (pow_pos (half_pos hε) 2),?_⟩
    intro t ht hBad s hs
    have hs1 : 1 < s := (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ht).trans hs.1
    have hAc : ∀ z ∈ V, (ε/2)^2 ≤ ‖η (z,s)‖ ^ 2 := by
      intro z hz
      have h := hOsc t ht s hs z hz
      have hTri : ‖η (y,t)‖ ≤ ‖η (y,t) - η (z,s)‖ + ‖η (z,s)‖ := norm_le_norm_sub_add _ _
      rw [norm_sub_rev] at hTri
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hN := hLp s hs1
    have hI := (memLp_two_iff_integrable_sq_norm hN.aestronglyMeasurable).mp hN
    have hLow : c ≤ ∫ z in V, ‖η (z,s)‖ ^ 2 ∂μ := by
      have hConst : IntegrableOn (fun _ : Boundary K true => (ε/2)^2) V μ :=
        integrableOn_const (measure_ne_top _ _)
      have hm := setIntegral_mono_on hConst hI.integrableOn hV.measurableSet hAc
      rw [integral_const, Measure.real, Measure.restrict_apply_univ] at hm
      exact hm
    have hUpper : (∫ z in V, ‖η (z,s)‖ ^ 2 ∂μ) ≤ ∫ z, ‖η (z,s)‖ ^ 2 ∂μ :=
      setIntegral_le_integral hI (Eventually.of_forall fun _ => sq_nonneg _)
    rw [show E s = ∫ z, ‖η (z,s)‖ ^ 2 ∂μ from indicator_of_mem hs1 _]
    exact hLow.trans hUpper

private theorem continuous_unit_sphere_scalar_tail
    {F : Type*} [NormedAddCommGroup F]
    (a : ℝ → ℝ) (b : ℝ → F) (ha : ContinuousOn a (Ioi 1))
    (hsq : ∀ t, 1 < t → a t ^ 2 + ‖b t‖ ^ 2 = 1)
    (hb : Tendsto b atTop (𝓝 0)) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Tendsto a atTop (𝓝 c) := by
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h0 : Tendsto (fun t : ℝ => ‖b t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hb.norm.pow 2
  have hsub : Tendsto (fun t : ℝ => 1 - ‖b t‖ ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using h1.sub h0
  have hc : Tendsto (fun t => Real.sqrt (1 - ‖b t‖ ^ 2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hsub
  have he : (fun t => Real.sqrt (1 - ‖b t‖ ^ 2)) =ᶠ[atTop] fun t => |a t| := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hs : 1 - ‖b t‖ ^ 2 = a t ^ 2 := by linarith [hsq t ht]
    rw [hs,Real.sqrt_sq_eq_abs]
  have hn : Tendsto (fun t => |a t|) atTop (𝓝 1) := hc.congr' he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  let n := max 2 N
  have hnprop : 1 < n := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  have hnon (t : ℝ) (ht : n ≤ t) : a t ≠ 0 := by
    have h := hN t ((le_max_right _ _).trans ht)
    change 1/2 < |a t| at h
    intro h0
    rw [h0,abs_zero] at h
    norm_num at h
  by_cases hsign : 0 < a n
  · refine ⟨1,Or.inl rfl, hn.congr' ?_⟩
    filter_upwards [eventually_ge_atTop n] with t ht
    have hPos : 0 ≤ a t := by
      by_contra! hneg
      obtain ⟨s,hs,h0⟩ := intermediate_value_Icc' ht
        (ha.mono (fun z hz => hnprop.trans_le hz.1)) ⟨hneg.le,hsign.le⟩
      exact hnon s hs.1 h0
    exact abs_of_nonneg hPos
  · refine ⟨-1,Or.inr rfl, hn.neg.congr' ?_⟩
    filter_upwards [eventually_ge_atTop n] with t ht
    have hNeg : a t ≤ 0 := by
      by_contra! hpos
      obtain ⟨s,hs,h0⟩ := intermediate_value_Icc ht
        (ha.mono (fun z hz => hnprop.trans_le hz.1)) ⟨le_of_not_gt hsign,hpos.le⟩
      exact hnon s hs.1 h0
    rw [abs_of_nonpos hNeg,neg_neg]


private theorem outgoing_central_action_limits
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E)
    (hc : ∀ p : Boundary K true × ℝ, 1 < p.2 →
      ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 (outerGauge E U) p)
    (hcolor : ∀ y : Boundary K true,
      Tendsto (fun t => outgoingColor E U (y,t)) atTop (𝓝 0)) :
    ∃ L : Boundary K true → SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ y, L y = LinearIsometryEquiv.refl ℂ SU2Model ∨ ∀ w, L y w = -w) ∧
      ∀ y w, Tendsto (fun t => op (outerGauge E U (y,t)) w) atTop (𝓝 (L y w)) := by
  classical
  have hEach (y : Boundary K true) : ∃ L : SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (L = LinearIsometryEquiv.refl ℂ SU2Model ∨ ∀ w, L w = -w) ∧
      ∀ w, Tendsto (fun t => op (outerGauge E U (y,t)) w) atTop (𝓝 (L w)) := by
    let A := fun t : ℝ => outerGauge E U (y,t)
    let a := scalarPart ∘ A
    let b := fun t : ℝ => outgoingColor E U (y,t)
    have hA (t : ℝ) : OriginalSU2 (A t) := (outer_framed_value E U y t).1
    have hCont : ContinuousOn A (Ioi 1) := by
      intro t ht
      exact (((hc (y,t) ht).continuousAt).comp'
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have ha : ContinuousOn a (Ioi 1) := scalarPart_continuous.comp_continuousOn hCont
    obtain ⟨c,hc',hlim⟩ := continuous_unit_sphere_scalar_tail a b ha
      (fun t _ => (framed_coordinates (A t) (hA t)).2) (hcolor y)
    let M := AdjointModelIdentification.modelIdentification.val
    have hPart : Tendsto (fun t => (M.symm (b t)).val : ℝ → EndModel) atTop (𝓝 0) := by
      let L : Color →L[ℝ] EndModel := (ASDAdjoint.adjointSubmodule SU2Model).subtypeL.comp
        M.symm.toContinuousLinearEquiv.toContinuousLinearMap
      change Tendsto (fun t => L (b t)) atTop (𝓝 0)
      simpa only [Function.comp_def,b,map_zero] using L.continuous.continuousAt.tendsto.comp (hcolor y)
    have hAlim : Tendsto A atTop (𝓝 (c • identityEnd)) := by
      have hIdentity : Tendsto (fun _ : ℝ => identityEnd) atTop (𝓝 identityEnd) :=
        tendsto_const_nhds
      have hAdd : Tendsto (fun t => a t • identityEnd + (M.symm (b t)).val) atTop
          (𝓝 (c • identityEnd + (0 : EndModel))) := (hlim.smul hIdentity).add hPart
      have h' : Tendsto (fun t => a t • identityEnd + (M.symm (b t)).val) atTop
          (𝓝 (c • identityEnd)) := by simpa only [add_zero] using hAdd
      exact h'.congr (fun t => (framed_coordinates (A t) (hA t)).1.symm)
    have hAct (w : SU2Model) : Tendsto (fun t => op (A t) w) atTop (𝓝 (c • w)) := by
      let j : EndModel →L[ℝ] SU2Model := ((ContinuousLinearMap.apply ℂ SU2Model w).comp
        (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap).restrictScalars ℝ
      have h := j.continuous.continuousAt.tendsto.comp hAlim
      change Tendsto (fun t => j (A t)) atTop (𝓝 (c • w))
      have hj : j identityEnd = w := by
        change op identityEnd w = w
        simp only [op_identity,ContinuousLinearMap.id_apply]
      simpa only [Function.comp_def,map_smul,hj] using h
    rcases hc' with rfl | rfl
    · refine ⟨LinearIsometryEquiv.refl ℂ SU2Model,Or.inl rfl,?_⟩
      intro w
      change Tendsto (fun t => op (A t) w) atTop (𝓝 w)
      simpa only [one_smul] using hAct w
    · refine ⟨LinearIsometryEquiv.neg ℂ,Or.inr (fun _ => rfl),?_⟩
      intro w
      change Tendsto (fun t => op (A t) w) atTop (𝓝 (-w))
      simpa only [neg_smul,one_smul] using hAct w
  choose L hSign hL using hEach
  exact ⟨L,hSign,hL⟩

private theorem outgoing_moving_convergence
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (U : ContinuousGauge E)
    (limC : Boundary K true → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hLim : ∀ y w, Tendsto (fun t => op (outerGauge E U (y,t)) w) atTop (𝓝 (limC y w)))
    (y : UnitS3) (ts : ℕ → Completion.PositiveTime)
    (hs : ∀ n, ASDGeometry.openEndMap (d := disk) true (y,ts n) ∉ range (Completion.surfaceMap disk))
    (ht : ∀ n, 1 < (ts n).val) (htop : Tendsto (fun n => (ts n).val) atTop atTop) :
    let q := fun n => ASDGeometry.endPoint G true (y,ts n) (hs n)
    ∀ (v : SU2Model) (w : ∀ n, E.Fiber (q n)),
      (∀ n, ASDReference.endCoefficient E true (q n) (w n) = v) →
      Tendsto (fun n => ASDReference.endCoefficient E true (q n) (U.map (q n) (w n)))
        atTop (𝓝 (extendBoundaryLimit true limC y v)) := by
  intro q v w hw
  let yc := ASDGeometry.endBoundaryPoint G true (y,ts 0) (hs 0)
  have hy : (yc : UnitS3) = y := rfl
  have hlim : extendBoundaryLimit true limC y = limC yc := hy ▸ extendBoundaryLimit_coe true limC yc
  rw [hlim]
  apply ((hLim yc v).comp htop).congr
  intro n
  have he : outer_point G yc (ts n).val = q n := by
    apply Subtype.ext
    apply congrArg (ASDGeometry.openEndMap (d := disk) true)
    exact Prod.ext rfl (Subtype.ext (positive_time_lift_value (zero_lt_one.trans (ht n))))
  have hVal := (outer_framed_value E U yc (ts n).val).2
  change ∀ w' : E.Fiber (outer_point G yc (ts n).val),
    outer_framed_operator E (outer_point G yc (ts n).val)
      (U.map (outer_point G yc (ts n).val)).toContinuousLinearMap
      (ASDReference.endCoefficient E true (outer_point G yc (ts n).val) w') =
      ASDReference.endCoefficient E true (outer_point G yc (ts n).val)
        (U.map (outer_point G yc (ts n).val) w') at hVal
  have hp : op (outerGauge E U (yc,(ts n).val)) =
      outer_framed_operator E (q n) (U.map (q n)).toContinuousLinearMap := by
    let fn (p : ASDGeometry.Complement G) := outer_framed_operator E p (U.map p).toContinuousLinearMap
    exact congrArg fn he
  rw [he] at hVal
  specialize hVal (w n)
  rw [hw n] at hVal
  exact (congrArg (fun A : EndOp => A v) hp).trans hVal

private theorem outer_weight_is_exactly_one
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hEnd : S.EndWeightConditions (fun e => e = false))
    (p : Boundary K true × ℝ) (hp : 1 < p.2) :
    S.weight (outerPoint S.completion p) = 1 := by
  have ht : 1 < (outerParam p).2.val := by
    change 1 < (positive_time_lift p.2).val
    rwa [positive_time_lift_value (zero_lt_one.trans hp)]
  have h := hEnd.1.2.2.2 true (outerParam p) ht (outer_parameter_off S.completion p.1 p.2)
  split at h
  · rename_i hf
    exact (Bool.noConfusion hf)
  · exact h

theorem the_same_original_intertwining_gauge_has_both_literal_end_limits : exactType.{u,v} := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan TanMap EndMap hGeom hTan hEndMeas hEnd m first Tensor WW PHigh PLow Gauge gm inter
    RW NativeEndOneJet zeta abc ad AdV frameD frameA go WJet hν z₀ Cbase Out Cvol ColorL CScalarL2
    EndH Aout EndT hSelf Vspec _ _ _ iota split hIota hRot sqGraph TB eb freq γ hγ hFreq hSplit hEigen
    region readTime hOpen hRegion hTime X hX enc q₀
  obtain ⟨cyl,hCyl,hCylTime,hCylMeasure,_iso,_forward,_backward,_read⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors.actual_end_scalar_color_space_transports_isometrically_with_exact_values S hGeom
      region readTime hOpen hRegion hTime
  let Q (z : Out × TailTime) := tailPoint G true z.1 z.2
  have hQEq (z : Out × TailTime) : (cyl true z).val = Q z := Subtype.ext (hCyl true z)
  have hQMeas : Measurable Q := by
    rw [← funext hQEq]
    exact (continuous_subtype_val.comp (cyl true).continuous).measurable
  have hQMap : Measure.map Q (Cvol.prod timeVol) = μ.restrict (region true) := by
    rw [← funext hQEq]
    exact hCylMeasure true
  obtain ⟨_hGraph,hSliceGap⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDOutgoingNativeScalarGraphHasItsActualGap.the_actual_outgoing_native_scalar_graph_has_its_original_gap S hν z₀ hSelf
      Vspec iota split hIota hRot TB eb freq γ hγ hFreq hSplit hEigen
  obtain ⟨read,C,hC,hRead,hReadChart,hReadBound,hNext⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit.the_same_original_intertwining_gauge_has_its_weighted_first_derivative_and_incoming_limit
      S hGeom hTan hEndMeas hEnd X hX q₀
  refine ⟨read,C,hC,hRead,hReadChart,hReadBound,?_⟩
  intro a0 aRef haRef hRef readChart incl hChart hIncl
  obtain ⟨hReadAE, hGauge⟩ := hNext a0 aRef haRef hRef readChart incl hChart hIncl
  refine ⟨hReadAE,?_⟩
  intro x y u hu
  obtain ⟨T,dt,hWJet,hDTae,hC1,hPartial,hPoint,hDTBound,limR,hRcont,hRtail⟩ := hGauge x y u hu
  refine ⟨T,dt,hWJet,hDTae,hC1,hPartial,hPoint,hDTBound,?_⟩
  let U := gm u
  let A := outerGauge E U
  let η := outgoingColor E U
  have hAC := outer_gauge_c1_and_nativeDerivative S hGeom U dt hC1 hPartial
  have hA (p : Out × ℝ) (hp : 1 < p.2) : ContMDiffAt CModel 𝓘(ℝ,EndModel) 1 A p :=
    (hAC p hp).1
  have hη (p : Out × ℝ) (hp : 1 < p.2) : ContMDiffAt CModel 𝓘(ℝ,Color) 1 η p :=
    colorProjection.contDiff.comp_contMDiffAt (hA p hp)
  have hηC : Continuous (fun z : Out × TailTime => η (z.1,z.2.val)) := by
    let emb (z : Out × TailTime) : Out × ℝ := (z.1,z.2.val)
    have hemb : Continuous emb := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hOn : ContinuousOn η (Prod.snd ⁻¹' Ioi (1 : ℝ)) :=
      fun p hp => (hη p hp).continuousAt.continuousWithinAt
    exact continuousOn_univ.mp (hOn.comp hemb.continuousOn (fun z _ => z.2.property))
  have hSlice := outgoing_color_c1_and_boundary_derivative S U dt hAC
  have hDB (t : ℝ) (ht : 1 < t) (y : Out) (v₀ : TangentSpace (𝓡 3) y) :
      let p : Out × ℝ := (y,t)
      let q := outerPoint G p
      let vN := mfderiv CModel (𝓡 4) (outerPoint G) p (v₀,0)
      (outgoingRhs S U t y).2 v₀ = -actualOperatorColor
        (outer_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vN)))) := by
    have he := (hSlice t ht).2 y v₀
    exact congrArg Neg.neg he
  obtain ⟨W,hW,hWpos,hWBound⟩ :=
    actual_high_reads_dominate_exact_product_in_L2 S hEnd
      (enc a0) (enc x) (enc y) aRef (read x) (read y) hRef (hRead x) (hRead y) U dt hPoint
  have hRhsLp := original_rhs_energy_from_actual_product S hGeom hν z₀ U
    (region true) hQMeas hQMap W hW hWpos dt hA hDB hWBound
  have hRhsCont := outgoing_rhs_coefficients_continuous S hν z₀ U hA
  have hColorBound (t : ℝ) (p : Out) : ‖η (p,t)‖ ≤ 1 := by
    have h := (framed_coordinates (A (p,t)) (outer_framed_value E U p t).1).2
    have hb := norm_nonneg (η (p,t))
    change scalarPart (A (p,t)) ^ 2 + ‖η (p,t)‖ ^ 2 = 1 at h
    nlinarith [sq_nonneg (scalarPart (A (p,t)))]
  have hGapp (t : ℝ) (ht : 1 < t) :=
    hSliceGap (fun p : Out => η (p,t)) (hSlice t ht).1 ⟨1,hColorBound t⟩
  letI : IsFiniteMeasure Cvol := patchedConeMeasure_isFinite Cbase hν
  have hE := integrate_actual_slice_gap Cvol η
    (fun z : Out × TailTime => FixedCone.fieldCoordinates Cbase (ν : ℝ) z₀ (outgoingRhs S U z.2.val) z.1)
    hηC hRhsCont hRhsLp hγ (fun t ht => ((hGapp t.val t.property).choose_spec ht).2)
  let M := C * (2 * ‖a0‖ + ‖x‖ + ‖y‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMbound (p : Out × ℝ) (hp : 1 < p.2)
      (v₀ : TangentSpace (𝓡 4) (outerPoint G p)) (w : E.Fiber (outerPoint G p)) :
      ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt (outerPoint G p) (fun _ => v₀)) w‖ ≤
        M * Real.sqrt (g.tensor (outerPoint G p) v₀ v₀) * ‖w‖ := by
    have h := hDTBound (outerPoint G p) v₀ w
    rw [outer_weight_is_exactly_one S hEnd p hp,mul_one] at h
    exact h
  obtain ⟨b,hb,hDer⟩ := spatial_time_bounds_for_same_color S hGeom U hM dt hAC hMbound
  have hZero := same_color_vanishes_on_each_ray hν η hE
    (fun t ht => (hGapp t ht).choose)
    (cone_tail_uniform_patch η hη b hb (mul_nonneg (norm_nonneg actualOperatorColor) hM) hDer)
  obtain ⟨limC,hCsign,hCconverge⟩ := outgoing_central_action_limits E U hA hZero
  let R := Boundary K false
  let lim (e : Bool) (p : UnitS3) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
    if e then extendBoundaryLimit true limC p else extendBoundaryLimit false limR p
  refine ⟨limR,lim,hRcont,?_ ,hRtail,?_ ,?_⟩
  · intro p
    exact extendBoundaryLimit_coe false limR p
  · intro p
    change extendBoundaryLimit true limC p = LinearIsometryEquiv.refl ℂ SU2Model ∨
      ∀ w : SU2Model, extendBoundaryLimit true limC p w = -w
    unfold extendBoundaryLimit
    split
    · exact hCsign _
    · exact Or.inl rfl
  · intro e p ts hs ht htop
    cases e
    · exact incoming_moving_convergence E U limR (hEnd.1.2.2.1 false rfl) hRtail p ts hs ht htop
    · exact outgoing_moving_convergence E U limC hCconverge p ts hs ht htop

end KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
