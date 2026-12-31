import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 183000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113 Module
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (weakArrow)
open private gauge_conjugation_on_core gauge_conjugation_equiv conjAdjointFiber conjAdjointFiber_toEnd from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private originalTensorReadout_bijective pointTensorOfReadout readout_pointTensor
  pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachPhysicalHighPair

universe u

/-- The gauge need not stabilize a preferred base point.  Its first jet is
kept unchanged when a pair of conjugate tangent vectors is added. -/
private theorem a_single_high_pair_extends_by_the_actual_linear_conjugation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    let _gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd s
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight
      let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
      ∀ (β : ASDAdjoint.CovariantTensor E 1) (incl : X → S.Configuration),
        (∀ (x : X) (v : ASDAdjoint.CovariantTensor E 1),
          phys (enc x) v → read (incl x) (β+v)) →
        ∃ U : S.Gauge → (X ≃L[ℝ] X),
        (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
          v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 →
          ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) ∧
        ∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
          ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z)) := by
  classical
  intro G P E J H g Aref Dref μ ad Tan TanMap AdjMap EM EF s gm
    hGeom hTan hAdj hEnd q₀ X hX enc phys read β incl hi
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : MeasurableSpace P := borel P
  let b_ad := ASDDomains.coefficientBasis
  let W := ASDAdjoint.CovariantTensor E 1
  let t : X → W := fun x q =>
    pointTensorOfReadout E J g q 1 (S.weight q • x.val.ofLp 0 q)
  have hR (v : W) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) v q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 1) ad g q b_ad (v q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hreal (x : X) : phys (enc x) (t x) := by
    refine Eventually.of_forall ?_
    intro q
    exact (hR (t x) q).trans (readout_pointTensor E J g q 1 (S.weight q • x.val.ofLp 0 q))
  have hl (x : X) : read (incl x) (β+t x) := hi x (t x) (hreal x)
  have hadd (x z : X) : ∀ᵐ q ∂μ, t (x+z) q = t x q + t z q := by
    filter_upwards [Lp.coeFn_add (x.val.ofLp 0) (z.val.ofLp 0)] with q hq
    change (x+z).val.ofLp 0 q = x.val.ofLp 0 q + z.val.ofLp 0 q at hq
    unfold t
    rw [hq, smul_add, map_add]
  have hstep (x : X) (a : W) (ha : read (incl x) a) (z : X) :
      read (incl (x+z)) (a + t z) := by
    filter_upwards [ha,hl x,hl (x+z),hadd x z] with q h₁ h₂ h₃ h₄
    have e : CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) a q =
        CovariantWeakSobolev.weightedTensor ad g b_ad (fun _ => 1) (β+t x) q :=
      h₁.trans h₂.symm
    rw [hR,hR] at e
    have he : a q = (β+t x) q := (originalTensorReadout_bijective E J g q 1).1 e
    refine Eq.trans ?_ h₃
    rw [hR,hR]
    have ea : (a+t z) q = (β+t (x+z)) q := by
      change a q = β q + t x q at he
      change a q + t z q = β q + t (x+z) q
      rw [he,h₄,add_assoc]
    rw [ea]
  obtain ⟨U,hU⟩ := gauge_conjugation_equiv S hGeom hTan hAdj hEnd q₀ X hX
  have ht (u : S.Gauge) (z : X) : ∀ᵐ q ∂μ, ∀ (v : Tan q) (r : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (t (U u z) q ![v]) r =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (t z q ![v]) (((gm u).map q).symm r)) := by
    filter_upwards [hU u z] with q hq
    let L := (conjAdjointFiber E (gm u) q).toContinuousLinearEquiv.toContinuousLinearMap
    have he : t (U u z) q = L.compContinuousMultilinearMap (t z q) := by
      unfold t
      rw [hq,map_smul,map_smul,pointTensor_readout E J g q 1]
      apply ContinuousMultilinearMap.ext
      intro v
      exact (map_smul (conjAdjointFiber E (gm u) q) (S.weight q) _).symm
    intro v r
    rw [he]
    exact conjAdjointFiber_toEnd E (gm u) q (t z q ![v]) r
  refine ⟨U,?_,?_⟩
  · let CoreA := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 s
    let Jt := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 s
    let R_ad (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b_ad
    obtain ⟨lift4, _one, inv, _mul, h4, _hOne, hInv, _hMul, hFaith⟩ :=
      OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
        S hGeom hTan hEnd
    obtain ⟨K_tot, hK_tot, hCoreLim⟩ :=
      gauge_conjugation_on_core S hGeom hTan hAdj hEnd q₀ X hX inv hInv hFaith lift4 h4
    refine ⟨K_tot,hK_tot,?_⟩
    intro u v hv
    have he : v = inv u := hFaith (hv.trans (hInv u).symm)
    subst v
    let C := K_tot * (1 + ‖u.val.2‖) * (1 + ‖(inv u).val.2‖)
    have onCore (a : CoreA) (y : X) (hy : y.val = Jt a) : ‖U u y‖ ≤ C * ‖y‖ := by
      obtain ⟨z,hb,hz⟩ := hCoreLim u a
      have e : U u y = z := by
        have hinj := AdjointZeroJetFaithfulness.zeroJet_injective
          E J S.atlas g μ Aref Dref 1 s hGeom.volume
        have hzero : (U u y).val.ofLp 0 = z.val.ofLp 0 := by
          apply Lp.ext
          filter_upwards [hU u y,hz,(a.val.property.2 (0 : Fin (s+1))).coeFn_toLp]
            with q heq hq haq
          have ha0 : (Jt a).ofLp 0 q = R_ad q (a.val.val q) := by
            change (a.val.property.2 (0 : Fin (s + 1))).toLp _ q = _
            rw [haq]
            apply PiLp.ext; intro i
            let dirs (l : Fin 1) := CovariantSobolev.metricFrame g q (i.1 l)
            have hDir : (fun l => FiberBundle.extend (Model 4) (dirs l) q) = dirs :=
              funext fun l => FiberBundle.extend_apply_self _ _
            simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt, one_mul, R_ad,
              CFCMetricReadout.originalTensorReadout_full_value]
            change CovariantSobolev.metricFiberCoefficient ad b_ad q
                (a.val.val q (fun l => FiberBundle.extend (Model 4) (dirs l) q)) i.2 =
              CovariantSobolev.metricFiberCoefficient ad b_ad q (a.val.val q dirs) i.2
            rw [hDir]
          rw [hy,ha0] at heq
          rw [heq,hq]
          exact congrArg (fun a => R_ad q
            ((conjAdjointFiber E (gm u) q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap a))
            (pointTensor_readout E J g q 1 (a.val.val q))
        have henc : enc (U u y) = enc z := @hinj (enc (U u y)) (enc z) hzero
        exact Subtype.ext (congrArg (fun b : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s => b.val) henc)
      rw [e]
      change ‖z‖ ≤ C * ‖y.val‖
      rw [hy]
      exact hb
    intro x
    have hx : x.val ∈ closure (Set.range Jt) := by
      change x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s
      rw [← hX]
      exact x.property
    obtain ⟨z,hz,htz⟩ := mem_closure_iff_seq_limit.mp hx
    let xn (n : ℕ) : X := ⟨z n, by
      change z n ∈ (X : Set _)
      rw [hX]
      exact subset_closure (hz n)⟩
    have ht' : Tendsto xn atTop (𝓝 x) :=
      Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr htz
    have hi' := (((U u).continuous.tendsto x).comp ht').norm
    have ho : Tendsto (fun n => C * ‖xn n‖) atTop (𝓝 (C * ‖x‖)) :=
      tendsto_const_nhds.mul ht'.norm
    refine le_of_tendsto_of_tendsto hi' ho (Eventually.of_forall ?_)
    intro n
    obtain ⟨a,ha⟩ := hz n
    exact onCore a (xn n) ha.symm
  intro u a b hab z
  obtain ⟨a₁,a₂,T,h₁,h₂,hjet,hm,he⟩ := hab
  refine ⟨a₁+t z,a₂+t (U u z),T,hstep _ _ h₁ z,hstep _ _ h₂ (U u z),hjet,hm,?_⟩
  intro hm'
  filter_upwards [he hm',ht u z] with q hq hcov
  intro v w
  have hfv : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    exact congrArg (fun j : Fin 1 => ![v] j) (Subsingleton.elim 0 i)
  have h := hcov v (u.val.1.map q w)
  change ASDAdjoint.AdjointFiber.toEnd _ (t (U u z) q ![v]) (u.val.1.map q w) =
    u.val.1.map q
      (ASDAdjoint.AdjointFiber.toEnd _ (t z q ![v]) ((u.val.1.map q).symm (u.val.1.map q w))) at h
  rw [ContinuousLinearEquiv.symm_apply_apply, ← hfv] at h
  have hAdd₁ : ASDAdjoint.AdjointFiber.toEnd _ ((a₂ + t (U u z)) q (fun _ => v))
        (u.val.1.map q w) =
      ASDAdjoint.AdjointFiber.toEnd _ (a₂ q (fun _ => v)) (u.val.1.map q w) +
        ASDAdjoint.AdjointFiber.toEnd _ (t (U u z) q (fun _ => v)) (u.val.1.map q w) := rfl
  have hAdd₂ : ASDAdjoint.AdjointFiber.toEnd _ ((a₁ + t z) q (fun _ => v)) w =
      ASDAdjoint.AdjointFiber.toEnd _ (a₁ q (fun _ => v)) w +
        ASDAdjoint.AdjointFiber.toEnd _ (t z q (fun _ => v)) w := rfl
  have h₃ := (congrArg (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v)) w + ·)
    hAdd₁).trans (add_assoc _ _ _).symm
  have h₄ := (congrArg (u.val.1.map q) hAdd₂).trans ((u.val.1.map q).map_add _ _)
  exact h₃.trans ((congrArg₂ (· + ·) (hq v w) h).trans h₄.symm)

/-- This is exactly the high restriction of the original weak equivalence
relation. Every map that has one common gauge is automatically affine. -/
private theorem the_actual_high_restriction_is_exactly_a_group_of_affine_homeomorphisms.{v} :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let Tan := TangentSpace (𝓡 4) (M := P)
  let TanMap := Model 4 →L[ℝ] Model 4
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.OriginalDomainGaugeAdmissionOutput →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration), Function.Injective incl →
    ∀ U : S.Gauge → (X ≃L[ℝ] X),
    (∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
      ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z))) →
    let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
    Ad id ∧
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) ∧
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) ∧
    (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) ∧
    (∀ F, Ad F → ∀ x y, ∃ u, weakArrow S u (incl x) (incl (F x)) ∧
        weakArrow S u (incl y) (incl (F y))) ∧
    ∀ F, Ad F → ∃ u : S.Gauge,
      (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
      (∀ x z, F (x+z) = F x + U u z) ∧
      (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
      ContDiff ℝ ∞ F := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro Tan TanMap hGeom hTan hDom X _ _ incl hi U hstep Ad
  obtain ⟨_,⟨one,_,h1⟩,inv,mul,_⟩ :=
    OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously.the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hGeom hTan hDom
  have hAffine (F : X → X) (u : S.Gauge)
      (hF : ∀ x, weakArrow S u (incl x) (incl (F x))) (x z : X) :
      F (x+z) = F x + U u z :=
    hi ((hDom.gauge_action hGeom.order_admissible u (incl (x+z))).unique
      (hF (x+z)) (hstep u x (F x) (hF x) z))
  have base (F : X → X) (u : S.Gauge)
      (hF : ∀ x, weakArrow S u (incl x) (incl (F x))) (x : X) :
      F x = F 0 + U u x := by
    simpa only [zero_add] using hAffine F u hF 0 x
  have homeo (F : X → X) (u : S.Gauge)
      (hF : ∀ x, weakArrow S u (incl x) (incl (F x))) :
      ∃ e : X ≃ₜ X, ∀ x, e x = F x := by
    let e := (U u).toHomeomorph.trans (Homeomorph.addLeft (F 0))
    exact ⟨e,fun x => (base F u hF x).symm⟩
  refine ⟨⟨one,fun x => h1 _⟩,?_,?_,?_,?_,?_⟩
  · rintro F H ⟨v,hv⟩ ⟨u,hu⟩
    obtain ⟨w,_,hw⟩ := mul u v
    exact ⟨w,fun x => hw _ _ _ (hu x) (hv (H x))⟩
  · rintro F ⟨u,hu⟩
    obtain ⟨v,_,hv⟩ := inv u
    obtain ⟨e,he⟩ := homeo F u hu
    have hfe : ∀ x, F (e.symm x) = x := fun x =>
      (he (e.symm x)).symm.trans (e.apply_symm_apply x)
    refine ⟨e.symm,⟨v,?_⟩,?_,funext hfe⟩
    · intro x
      have h := hv _ _ (hu (e.symm x))
      rw [hfe] at h
      exact h
    · funext x
      change e.symm (F x) = x
      rw [← he x, e.symm_apply_apply]
  · intro x y
    constructor
    · rintro ⟨u,hxy⟩
      let F : X → X := fun z => y + U u (z-x)
      refine ⟨F,⟨u,?_⟩,by simp [F]⟩
      intro z
      have h := hstep u x y hxy (z-x)
      rw [add_comm x (z-x), sub_add_cancel] at h
      exact h
    · rintro ⟨F,⟨u,hu⟩,rfl⟩
      exact ⟨u,hu x⟩
  · rintro F ⟨u,hu⟩ x y
    exact ⟨u,hu x,hu y⟩
  · rintro F ⟨u,hu⟩
    refine ⟨u,hu,hAffine F u hu,homeo F u hu,?_⟩
    rw [show F = fun x => F 0 + U u x from funext (base F u hu)]
    exact contDiff_const.add (U u).contDiff

theorem one_fixed_gauge_extends_each_physical_high_pair :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    S.OriginalDomainGaugeAdmissionOutput →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight
      let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
      ∀ (β : ASDAdjoint.CovariantTensor E 1) (incl : X → S.Configuration),
        Function.Injective incl →
        (∀ (x : X) (v : ASDAdjoint.CovariantTensor E 1),
          phys (enc x) v → read (incl x) (β+v)) →
        ∃ U : S.Gauge → (X ≃L[ℝ] X),
        (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
          v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 →
          ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) ∧
        (∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
          ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z))) ∧
        let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
        Ad id ∧
        (∀ F H, Ad F → Ad H → Ad (F ∘ H)) ∧
        (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) ∧
        (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) ∧
        (∀ F, Ad F → ∀ x y, ∃ u, weakArrow S u (incl x) (incl (F x)) ∧
            weakArrow S u (incl y) (incl (F y))) ∧
        ∀ F, Ad F → ∃ u : S.Gauge,
          (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
          (∀ x z, F (x+z) = F x + U u z) ∧
          (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
          ContDiff ℝ ∞ F := by
  intro K disk ν omega S G P E J H g Aref Dref μ ad Tan TanMap AdjMap EM EF s
    hGeom hTan hAdj hEnd hDom q₀ X hX enc phys read β incl hinj hi
  obtain ⟨U,hbound,htrans⟩ :=
    a_single_high_pair_extends_by_the_actual_linear_conjugation
      S hGeom hTan hAdj hEnd q₀ X hX β incl hi
  refine ⟨U,hbound,htrans,?_⟩
  exact the_actual_high_restriction_is_exactly_a_group_of_affine_homeomorphisms
    S hGeom hTan hDom ↥X incl hinj U htrans

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let AdjMap := ad →L[ℝ] ad
    let EM := ASDWeightedGauge.EndModel
    let EF := ASDWeightedGauge.EndFiber E
    let s := S.order
    S.GeometryConditions →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
    S.OriginalDomainGaugeAdmissionOutput →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight
      let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
      ∀ (β : ASDAdjoint.CovariantTensor E 1) (incl : X → S.Configuration),
        Function.Injective incl →
        (∀ (x : X) (v : ASDAdjoint.CovariantTensor E 1),
          phys (enc x) v → read (incl x) (β+v)) →
        ∃ U : S.Gauge → (X ≃L[ℝ] X),
        (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
          v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 →
          ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) ∧
        (∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
          ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z))) ∧
        let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
        Ad id ∧
        (∀ F H, Ad F → Ad H → Ad (F ∘ H)) ∧
        (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) ∧
        (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) ∧
        (∀ F, Ad F → ∀ x y, ∃ u, weakArrow S u (incl x) (incl (F x)) ∧
            weakArrow S u (incl y) (incl (F y))) ∧
        ∀ F, Ad F → ∃ u : S.Gauge,
          (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
          (∀ x z, F (x+z) = F x + U u z) ∧
          (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
          ContDiff ℝ ∞ F := one_fixed_gauge_extends_each_physical_high_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachPhysicalHighPair
