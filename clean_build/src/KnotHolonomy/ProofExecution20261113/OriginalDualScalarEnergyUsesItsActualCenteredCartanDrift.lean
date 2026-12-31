import KnotHolonomy.ProofExecution20261113.OriginalCartanDriftCancelsOnBothActualEnds
import KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalLowScalarDualHasItsActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore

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

local instance (priority := high) actualCenteredDriftBorelEN
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift

universe u

private theorem fourFrameBound (r : ℕ) (a : Fin 4 → ℝ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) (B : ℝ)
    (hb : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    ‖originalScalarGradientCoefficientIsometry r (scalarFirstJetProductLower r a v)‖ ≤
      (2 * B) * ‖v‖ := by
  let I := Fin 1 → Fin 4
  let J := Fin 0 → Fin 4
  have hv : ∑ j : Fin r, ‖v (Fin.elim0,j)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun i : J => ∑ j : Fin r, ‖v (i,j)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ (Fin.elim0 : J))
  have hr (i : I) :
      ∑ j : Fin r, ‖scalarFirstJetProductLower r a v (i,j)‖ ^ 2 ≤ B^2 * ‖v‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg B))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    change ‖a (i 0) * v (Fin.elim0,j)‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (abs_nonneg _) hb).mpr (ha _)) (sq_nonneg _)
  rw [LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum (fun i _ => hr i)) ?_
  change (∑ _ : I, B ^ 2 * ‖v‖ ^ 2) ≤ _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card I = 4 from by simp [I,Fintype.card_fun]]
  push_cast
  exact le_of_eq (by ring)

private theorem frameDriftBound (d w t x : ℝ) (hd : 0 < d) (hw : 0 < w) (hx : |x| ≤ 1) :
    |(-2) * d * w * Real.smoothTransition t * x| ≤ 2 * d * w := by
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos hd,abs_of_pos hw,abs_of_nonneg (Real.smoothTransition.nonneg t)]
  have hb : 0 ≤ 2 * d * w := by positivity
  exact (mul_le_of_le_one_right
      (mul_nonneg hb (Real.smoothTransition.nonneg t)) hx).trans
    (mul_le_of_le_one_right hb (Real.smoothTransition.le_one t))

private theorem centeredIntegral {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (a : ℝ) (f : E → ℝ) (hf : Integrable f ν) (ha : (∫ x, f x ∂ν) = a) :
    Integrable (fun x => f x - a / ν.real Set.univ) ν ∧
    (∫ x, f x - a / ν.real Set.univ ∂ν) = 0 := by
  refine ⟨hf.sub (integrable_const _), ?_⟩
  by_cases hz : ν.real Set.univ = 0
  · have h0 : ν = 0 := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top ν Set.univ)).mp hz)
    rw [h0]
    simp
  rw [integral_sub hf (integrable_const _), integral_const, ha, smul_eq_mul,
    mul_div_cancel₀ _ hz,sub_self]

theorem the_same_centered_energy_works_past_any_later_true_plateau :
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
  ∀ τ : ℝ, 4 ≤ τ →
  ∀ w : P → ℝ, good w →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B) →
    (∀ p : P, 0 < w p) →
    (∀ p : P, time p ≤ τ → α w p = 1 ∧ «ω» w p = 0) →
    (∀ p : P, (∀ e, p ∉ R e) → α w p = 1 ∧ «ω» w p = 0) →
    (∀ e, ∀ p ∈ R e, τ < time p → ∀ i, |«ω» w p i| ≤ 2 * S.delta e * w p) →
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
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →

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
  intro M H Core₁ jet₁ GradF grad reads good α «ω» time τ hτ w hw hb hpos hsmall hbody hend
  intro Tmul axis center projection col hcol L hL lower Dp Dm hd hReads hGreen hTest y hy horth
  letI : BorelSpace P := ⟨rfl⟩
  have ha : ∀ e, ∀ p ∈ R e, height p.val ∈ Set.Icc (2:ℝ) 3 → α w p = 1 :=
    fun e p _ hp => (hsmall p (hp.2.trans ((by norm_num : (3:ℝ) ≤ 4).trans hτ))).1
  obtain ⟨u,hu,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalLowScalarDualHasItsActualFirstJet.the_same_actual_low_scalar_dual_is_the_zero_slot_of_its_first_jet
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL y hy
  obtain ⟨Gc,hgc,hs,hg⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux.the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom Dp Dm hReads col hcol
  have hweak (v : H) : inner ℝ (Dp v) (Dm u) = 0 := by
    have hc : IsClosed {z : H | inner ℝ (Dp z) (Dm u) = 0} :=
      isClosed_eq (Dp.continuous.inner continuous_const) continuous_const
    refine closure_minimal ?_ hc (hd v)
    rintro z ⟨x,rfl⟩
    change inner ℝ (Dp (lower x)) (Dm u) = 0
    rw [← hGreen,← hu]
    have he : inner ℝ (L x) y = 0 := hy (L x) ⟨x,rfl⟩
    change inner ℝ (L x).val y.val = 0 at he
    rw [PiLp.inner_apply,Fin.sum_univ_one] at he
    exact he
  have hcancel (e : Bool) : inner ℝ (Gc e) (Dm u) = 0 := by
    rw [hg,← hu]
    have he : inner ℝ (col e 1) y = 0 := (real_inner_comm _ _).trans (horth e)
    change inner ℝ (col e 1).val y.val = 0 at he
    rw [PiLp.inner_apply,Fin.sum_univ_one] at he
    exact he
  have hcancelDrift : ∀ e : Bool,
      Integrable (fun p => inner ℝ (Tmul p (axis e p)) (Dm u p)) μ ∧
      (∫ p, inner ℝ (Tmul p (axis e p)) (Dm u p) ∂μ) = 0 :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanDriftCancelsOnBothActualEnds.the_same_actual_cartan_axis_cancels_both_multiplier_drifts
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom Dp Dm hReads Gc hgc hs u hweak hcancel w hw hb ha
  obtain ⟨hunit,_,profile,columns⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  obtain ⟨cyl,hc,hTime,hVol,hraw⟩ := columns L col hL hcol
  obtain ⟨a,_,hconst⟩ := hraw y hy
  obtain ⟨U,readTime,_,hU,hdis,_,_,_,_,_,_,_,_,_,_,hbox,Kb,hKb,hband⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  have hfinite (e : Bool) : IsFiniteMeasure (baseVol e) := by
    have hb' := hband e 0
    have eq := hbox e 3 4 (by norm_num) (by norm_num)
    norm_num [Real.volume_Icc] at hb' eq
    exact ⟨lt_of_le_of_lt (eq ▸ hb') hKb⟩
  have hW :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).1
  have hNe (q : P) : φ q ≠ 0 := (hW.1.2.1 q).1.ne'
  have hG (p : P) (v : Z) (hz : «ω» w p = 0) : Tmul p v = 0 := by
    change originalScalarGradientCoefficientIsometry _
      (scalarFirstJetProductLower _ («ω» w p) v) = 0
    rw [hz]
    have he : scalarFirstJetProductLower ASDDomains.coefficientDimension 0 v = 0 := by
      apply PiLp.ext
      intro i
      exact zero_mul _
    rw [he,map_zero]
  have hbound (e : Bool) (p : P) (hp : p ∈ R e) (v : Z) :
      ‖Tmul p v‖ ≤ 4 * S.delta e * w p * ‖v‖ := by
    have hδ : 0 < S.delta e := hW.1.2.2.1 e trivial
    have hB : 0 ≤ 2 * S.delta e * w p := mul_nonneg
      (mul_nonneg (by norm_num) hδ.le) (hpos p).le
    have hA (i : Fin 4) : |«ω» w p i| ≤ 2 * S.delta e * w p := by
      rcases le_or_gt (time p) τ with hle|hlt
      · rw [(hsmall p hle).2]
        simpa only [Pi.zero_apply,abs_zero] using hB
      · exact hend e p hp hlt i
    refine (fourFrameBound _ _ v _ hB hA).trans (le_of_eq ?_)
    ring
  refine ⟨u,cyl,a,hu,hReads,hweak,hc,hTime,hVol,hpos,
    (fun p hp v => hG p v (hsmall p hp).2),
    (fun p hp v => hG p v (hbody p hp).2),hbound,?_,?_⟩
  · intro e
    letI : IsFiniteMeasure (baseVol e) := hfinite e
    have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = volume.restrict timeSet :=
      map_comap_subtype_coe measurableSet_Ioi volume
    letI : SigmaFinite timeVol :=
      SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
    let c : Cyl e → P := fun z => (cyl e z).val
    have hcont : Continuous c := continuous_subtype_val.comp (cyl e).continuous
    have hmeas : Measurable c := hcont.measurable
    let r := fun (t : Time) (x : Base e) => projection (u.val.ofLp 0) (c (x,t))
    have hI (n : ℕ) : ∀ᵐ t : Time ∂timeVol,
        4 < t.val → t.val ≤ 3 + (n : ℝ) → Integrable (r t) (baseVol e) := by
      let bnd : ℝ := 3 + n
      have ha : 1 < bnd := by dsimp only [bnd]; linarith only [Nat.cast_nonneg (α := ℝ) n]
      let η : ℝ → ℝ := fun t => Real.smoothTransition (t - 2) * (1 - Real.smoothTransition (t - bnd))
      have hη : ContDiff ℝ ∞ η :=
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
          (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
      have hs : tsupport η ⊆ Set.Icc 2 (bnd+1) := by
        refine closure_minimal ?_ isClosed_Icc
        intro t h
        constructor
        · by_contra! hlt
          exact h (by simp [η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
        · by_contra! hgt
          exact h (by simp [η,Real.smoothTransition.one_of_one_le (by linarith only [hgt] : 1 ≤ t - bnd)])
      have hcompact : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
      have he : tsupport η ⊆ Set.Ioi 1 := fun _ h => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hs h).1
      obtain ⟨f,hf,hfs,hfx,⟨Kc,hK,hk⟩,hfw,hfo⟩ := profile e η hη hcompact he
      let V : T := fun p => (φ p)⁻¹ • (f p • j p)
      have coreIn :=
        OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
          S hS hAdj hTan
      obtain ⟨core,hcore⟩ := coreIn V Kc hK hk hfw hfo
      let zero := fun (W : T) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) W 0
      have heq (p : P) : zero V p = coef V p := by
        change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
        rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
        apply PiLp.ext
        intro i
        exact one_mul _
      have hV : MemLp (coef V) 2 μ := by
        have hV' : MemLp (zero V) 2 μ := by
          rw [← hcore]
          exact core.val.property.2 (0 : Fin 3)
        rwa [funext heq] at hV'
      let F := fun p : P => inner ℝ (u.val.ofLp 0 p) (coef V p)
      have hF : Integrable F μ := by
        refine (L2.integrable_inner (𝕜 := ℝ) (u.val.ofLp 0) (hV.toLp (coef V))).congr ?_
        filter_upwards [hV.coeFn_toLp] with p hp
        exact congrArg (fun z : Z => inner ℝ (u.val.ofLp 0 p) z) hp
      have hM : Integrable F (Measure.map c ((baseVol e).prod timeVol)) := by
        rw [show Measure.map c ((baseVol e).prod timeVol) = μ.restrict (R e) from hVol e]
        exact hF.integrableOn
      have hC := (integrable_map_measure hM.aestronglyMeasurable hmeas.aemeasurable).mp hM
      filter_upwards [hC.prod_left_ae] with t ht ht' htn
      refine ht.congr (Eventually.of_forall ?_)
      intro x
      let p := c (x,t)
      have hf1 : f p = 1 := by
        rw [hfx p (cyl e (x,t)).property]
        change η (height p.val) = 1
        rw [show height p.val = t.val from hTime e (x,t)]
        have hta : t.val ≤ bnd := htn
        simp only [η, Real.smoothTransition.one_of_one_le
          (by linarith only [ht'] : (1 : ℝ) ≤ t.val - 2), Real.smoothTransition.zero_of_nonpos
          (sub_nonpos.mpr hta), sub_zero, mul_one]
      have hcoef : coef V p = (φ p)⁻¹ • coef j p := by
        let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b
        change B ((φ p)⁻¹ • (f p • j p)) = (φ p)⁻¹ • B (j p)
        rw [map_smul,map_smul,hf1,one_smul]
      change inner ℝ (u.val.ofLp 0 p) (coef V p) =
        inner ℝ ((φ p)⁻¹ • u.val.ofLp 0 p) (coef j p)
      rw [hcoef,real_inner_smul_left,real_inner_smul_right]
    have ha' : ∀ᵐ t : Time ∂timeVol, (∫ x, r t x ∂baseVol e) = a e := by
      dsimp only [r,projection]
      rw [← hu]
      exact hconst horth e
    filter_upwards [ae_all_iff.mpr hI,ha'] with t ht hmean hτt
    have ht' : 4 < t.val := hτ.trans_lt hτt
    obtain ⟨n,hn⟩ := exists_nat_gt t.val
    have hr : Integrable (r t) (baseVol e) := ht n ht' (by linarith only [hn])
    refine ⟨hr,hmean,?_⟩
    have hcent : (fun x : Base e => projection (center u a) (cyl e (x,t)).val) =
        (fun x => r t x - a e / (baseVol e).real Set.univ) := by
      funext x
      let p := c (x,t)
      have hp : p ∈ R e := (cyl e (x,t)).property
      have hχ : χ e p = 1 := by
        have htq : height p.val = t.val := hTime e (x,t)
        simp only [χ,if_pos hp,htq,Real.smoothTransition.one_of_one_le
          (by linarith only [ht'] : (1:ℝ) ≤ t.val - 2)]
      have hχ' (d : Bool) (h : p ∉ R d) : axis d p = 0 := by
        simp only [axis,χ,if_neg h,mul_zero,zero_smul]
      have haxisZ (d : Bool) : axis d p =
          (show CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
            from (φ p * χ d p) • coef j p) := rfl
      have haxis : center u a p =
          (show Z from u.val.ofLp 0 p) - (a e / (baseVol e).real Set.univ) • (show Z from φ p • coef j p) := by
        have hax : axis e p = (show Z from φ p • coef j p) := by
          rw [haxisZ,hχ,mul_one]
        dsimp only [center]
        cases e
        · rw [hax,hχ' true (fun h => Set.disjoint_left.mp hdis hp h),smul_zero,sub_zero]
        · rw [hax,hχ' false (fun h => Set.disjoint_left.mp hdis h hp),smul_zero,sub_zero]
      change inner ℝ ((φ p)⁻¹ • center u a p) (coef j p) =
        inner ℝ ((φ p)⁻¹ • u.val.ofLp 0 p) (coef j p) - _
      rw [haxis,smul_sub,smul_comm (φ p)⁻¹ (a e / (baseVol e).real Set.univ),
        inv_smul_smul₀ (hNe p)]
      have hunitp : ‖coef j p‖ = 1 := hunit p
      simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      rw [hunitp,one_pow,mul_one]
    rw [hcent]
    exact centeredIntegral (baseVol e) _ (r t) hr hmean
  · obtain ⟨hD,hT,hSum⟩ := hTest u hweak u
    let F := fun p : P => w p * ‖Dm u p‖ ^ 2
    let G₀ := fun p : P => inner ℝ (Tmul p (u.val.ofLp 0 p)) (Dm u p)
    let A₀ := fun (e : Bool) (p : P) => inner ℝ (Tmul p (axis e p)) (Dm u p)
    let m := fun e : Bool => a e / (baseVol e).real Set.univ
    have hiF : Integrable F μ := by
      simpa only [F,real_inner_self_eq_norm_sq] using hD
    have hiG : Integrable G₀ μ := hT
    have hiA (e : Bool) : Integrable (fun p => m e * A₀ e p) μ :=
      (hcancelDrift e).1.const_mul _
    have hzA (e : Bool) : (∫ p, m e * A₀ e p ∂μ) = 0 := by
      rw [integral_const_mul,show (∫ p, A₀ e p ∂μ) = 0 from (hcancelDrift e).2,mul_zero]
    have hf : (∫ p, F p + G₀ p ∂μ) = 0 := by
      simpa only [F,G₀,Tmul,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] using hSum
    have he : (fun p : P => inner ℝ (Tmul p (center u a p)) (Dm u p)) =
        (fun p => G₀ p - m false * A₀ false p - m true * A₀ true p) := by
      funext p
      simp only [G₀,A₀,Tmul,center,m,map_sub,map_smul,inner_sub_left,real_inner_smul_left]
    refine ⟨hiF,?_,?_⟩
    · rw [he]
      exact (hiG.sub (hiA false)).sub (hiA true)
    · have hiD : Integrable (fun p => G₀ p - m false * A₀ false p) μ := hiG.sub (hiA false)
      rw [he,integral_sub hiD (hiA true),integral_sub hiG (hiA false),
        hzA true,hzA false,sub_zero,sub_zero]
      rw [integral_add hiF hiG] at hf
      linarith only [hf]

theorem the_same_actual_scalar_equation_pairs_its_centered_drift_with_the_negative_gradient :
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
  let dt := fun (p : P) (i : Fin 4) =>
    mvfderiv (𝓡 4) time p (CovariantSobolev.metricFrame g p i);
  let cut := fun t : ℝ => ∫ s in (4 : ℝ)..t, Real.smoothTransition (s - 4);
  let ramp := fun (e : Bool) (p : P) =>
    @ite ℝ (p ∈ R e) (Classical.propDecidable _) (cut (time p)) 0;
  let w := fun p : P => ((φ p)⁻¹ * (φ p)⁻¹) *
    Real.exp (-2 * (S.delta false * ramp false p + S.delta true * ramp true p));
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
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∀ y : Y, y ∈ L.rangeᗮ → (∀ e, inner ℝ y (col e 1) = 0) →
  ∃ (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (h : H) (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P))
      (a : Bool → ℝ),
    zeroY y = h.val.ofLp 0 ∧ reads Dp Dm ∧
    (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) ∧
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), time (cyl e p).val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    (∀ p : P, 0 < w p) ∧
    (∀ (p : P), time p ≤ 4 → ∀ v : Z, Tmul p v = 0) ∧
    (∀ (p : P), (∀ e, p ∉ R e) → ∀ v : Z, Tmul p v = 0) ∧
    (∀ e, ∀ p ∈ R e, ∀ v : Z, ‖Tmul p v‖ ≤ 4 * S.delta e * w p * ‖v‖) ∧
    (∀ e, ∀ᵐ t : Time ∂timeVol, 4 < t.val →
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
  intro M H Core₁ jet₁ GradF grad reads good α «ω» time dt cut ramp w Tmul axis center projection
  intro col hcol L hL y hy horth
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨hw,hb,ha,hpos,hsmall,hbody,hends,lower,Dp,Dm,_,hd,hReads,hGreen,hTest⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation.the_same_actual_low_equation_uses_the_true_two_end_clipped_reciprocal_weight
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  have hW :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).1
  have hend (e : Bool) (p : P) (hp : p ∈ R e) (_ : (4:ℝ) < time p) (i : Fin 4) :
      |«ω» w p i| ≤ 2 * S.delta e * w p := by
    have hδ : 0 < S.delta e := hW.1.2.2.1 e trivial
    obtain ⟨hi,hi'⟩ := (hends e p hp).2.2 i
    change «ω» w p i = -2 * S.delta e * w p * Real.smoothTransition (time p - 4) * dt p i at hi'
    rw [hi']
    exact frameDriftBound _ _ _ _ hδ (hpos p) hi
  exact ⟨Dp,Dm,the_same_centered_energy_works_past_any_later_true_plateau
    S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom
    4 le_rfl w hw hb hpos hsmall hbody hend col hcol L hL lower Dp Dm hd hReads hGreen hTest y hy horth⟩

end KnotHolonomy.ProofExecution20261113.OriginalDualScalarEnergyUsesItsActualCenteredCartanDrift
