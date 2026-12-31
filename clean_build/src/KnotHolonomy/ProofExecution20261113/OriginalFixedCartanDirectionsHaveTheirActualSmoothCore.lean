import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 35000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open private axisSquare from KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
open private conjAdjointFiber conjAdjointTensor conjAdjointFiber_toEnd core_conjugation_and_bound from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private coefficient_readout zero_jet_is_coefficient dense_range_of_subtype_image from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalTensorReadout_bijective from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_smul_fun from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private core_add core_smul jetMap_add jetMap_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore
universe u

/-- On the original weighted space and with its actual split-circle action,
the fixed directions are precisely the physical Cartan directions. They are
approximated by actual orbifold cores with pointwise, not just a.e., commutation. -/
theorem the_same_actual_split_circle_has_a_dense_fixed_cartan_core :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1) (incl : Ah → S.Configuration),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m (incl x) (b + readAh x)) →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x))) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) ∧
      let Core := ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
      let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
        ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
      (∀ x : Ah, ρ Complex.I x = x ↔ ∀ᵐ q ∂μ, Comm (readAh x) q) ∧
      ∀ x : Ah, ρ Complex.I x = x →
      ∃ (t : ℕ → Core) (y : ℕ → Ah), Tendsto y atTop (𝓝 x) ∧ ∀ n,
        (y n).val = jt (t n) ∧ ρ Complex.I (y n) = y n ∧
        CovariantSobolev.SmoothTensor ad (phys (t n)) ∧
        ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ
          (encAh (y n)) (phys (t n)) ∧
        (∀ q, Comm (t n).val.val q) ∧ (∀ q, Comm (phys (t n)) q) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    inter central J hAct Ah hX encAh readAh incl hEnc hReal hIncl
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
  obtain ⟨δ,ρ,hcont,hcomp,haction⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart.the_same_original_split_circle_acts_continuously_on_its_actual_weighted_chart
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA
      J hAct Ah hX encAh readAh incl hEnc hReal hIncl
  refine ⟨δ,ρ,hcont,hcomp,haction,?_⟩
  intro Core jt phys Comm
  let Z := fun q : P => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (J q 0)
  let γ := fun (q : P) (w : ℂ) => (δ w).val.1.map q
  have hZ (q : P) : ∀ s, Z q (Z q s) = -s := by
    refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
      (ASDAdjoint.AdjointFiber.toEnd _ (J q 0)) (hAct q)
    intro s
    simp only [pr,ContinuousLinearEquiv.symm_apply_apply]
  have hγ (q : P) (w : ℂ) (hw : ‖w‖ = 1) (s : E.Fiber q) :
      γ q w s = w.re • s + w.im • Z q s :=
    (haction w hw).1 q s
  let T := fun (x : Ah) (q : P) (v : Tan q) =>
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (readAh x q ![v])
  have hConj (w : ℂ) (hw : ‖w‖ = 1) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T (ρ w x) q v s = γ q w (T x q v ((γ q w).symm s)) :=
    (haction w hw).2.2.2.2 x
  have hγi (q : P) (s : E.Fiber q) : γ q Complex.I s = Z q s := by
    rw [hγ q Complex.I Complex.norm_I,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_add]
  have hEq (x y : Ah) (heq : ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      T x q v s = T y q v s) : x = y := by
    apply encAh.injective
    apply AdjointZeroJetFaithfulness.zeroJet_injective E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      hGeom.volume
    change (encAh x).val.ofLp 0 = (encAh y).val.ofLp 0
    apply Lp.ext
    filter_upwards [heq, hReal x, hReal y] with q hq hx hy
    have hr : readAh x q = readAh y q := by
      apply ContinuousMultilinearMap.ext
      intro f
      have hf : f = ![f 0] := by funext i; fin_cases i; rfl
      rw [hf]
      apply Subtype.ext
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      exact hq (f 0)
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q at hx
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh y) q =
      φ q • (encAh y).val.ofLp 0 q at hy
    have hφ : φ q ≠ 0 := (hWeight.1.2.1 q).1.ne'
    apply smul_right_injective _ hφ
    dsimp only
    rw [← hx, ← hy, coefficient_readout E S.adjoint g (readAh x) q,
      coefficient_readout E S.adjoint g (readAh y) q, hr]
  have hiff (x : Ah) : ρ Complex.I x = x ↔ ∀ᵐ q ∂μ, Comm (readAh x) q := by
    have hi := hConj Complex.I Complex.norm_I x
    constructor
    · intro hx
      rw [hx] at hi
      filter_upwards [hi] with q hq
      intro v s
      have ht := hq v (γ q Complex.I s)
      rw [ContinuousLinearEquiv.symm_apply_apply,hγi,hγi] at ht
      exact ht.symm
    · intro h
      apply hEq
      filter_upwards [h,hi] with q hc hq
      intro v s
      obtain ⟨r,rfl⟩ := (γ q Complex.I).surjective s
      rw [hq, ContinuousLinearEquiv.symm_apply_apply, hγi, hγi]
      exact hc v r
  refine ⟨hiff,?_⟩
  -- Only core vectors, never arbitrary elements of Ah, are lifted to smooth tensors.
  let Tensor := ASDAdjoint.CovariantTensor E
  let V := ASDAdjoint.Fiber E
  let Phys := ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E S.adjoint g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E S.adjoint g Dref.val T q
  have nativeClosure : (Ah : Set _) = closure (Set.range jt) := hX
  let core (v : Core) : Ah := ⟨jt v, by
    change jt v ∈ (Ah : Set _)
    rw [nativeClosure]
    exact subset_closure (mem_range_self v)⟩
  have dense : DenseRange core :=
    dense_range_of_subtype_image jt core (fun _ => rfl) nativeClosure
  have physCore (v : Core) : Phys (encAh (core v)) (phys v) := by
    have hread : (fun q => (jt v).ofLp 0 q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) v.val.val 0 :=
      (v.val.property.2 0).coeFn_toLp
    change coeff (phys v) =ᵐ[μ] (fun q => φ q • (encAh (core v)).val.ofLp 0 q)
    rw [hEnc]
    filter_upwards [hread] with q hq
    have hh := hq.trans ((jet_zero v.val.val q).trans (coeff_eq v.val.val q))
    calc
      coeff (phys v) q = readLin 1 q (φ q • v.val.val q) := coeff_eq (phys v) q
      _ = φ q • readLin 1 q (v.val.val q) := map_smul (readLin 1 q) _ _
      _ = φ q • (jt v).ofLp 0 q := congrArg (fun z : Val 1 => φ q • z) hh.symm
  have readCore (v : Core) : ∀ᵐ q ∂μ, readAh (core v) q = phys v q := by
    have hh := (hReal (core v)).trans (physCore v).symm
    filter_upwards [hh] with q hq
    exact (originalTensorReadout_bijective E S.adjoint g q 1).1
      ((coeff_eq (readAh (core v)) q).symm.trans (hq.trans (coeff_eq (phys v) q)))
  have hn : Nonempty P := by
    obtain ⟨y⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) false)
    let z : UnitS3 × Completion.PositiveTime := ⟨y.val,⟨2,by change (0 : ℝ) < 2; norm_num⟩⟩
    refine ⟨⟨Completion.innerOpenEnd disk z,?_⟩⟩
    change Completion.innerOpenEnd disk z ∉ Set.range (Completion.surfaceMap disk)
    intro hz
    change z ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hz
    rw [G.innerOpenEnd_surface_preimage] at hz
    exact y.property hz
  obtain ⟨q₀⟩ := hn
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  -- The smooth representative is obtained independently. Its pointwise
  -- equality is checked using the very same J, not equality of choices.
  obtain ⟨δ₀,hδ₀⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer.the_original_split_circle_stabilizes_its_same_actual_gauge_class_with_exact_center
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA J hAct
  obtain ⟨u,hu⟩ := (hδ₀ Complex.I Complex.norm_I).1
  let γ₀ := ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val
  have hu₀ : (δ₀ Complex.I).val.1 = γ₀ := congrArg Prod.fst hu
  have haxis (q : P) (s : E.Fiber q) : γ₀.map q s = Z q s := by
    rw [← hu₀, (hδ₀ Complex.I Complex.norm_I).2.2.1 q s,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add] <;> rfl
  obtain ⟨_,_,hcore⟩ := core_conjugation_and_bound S hGeom hTan hAdj hEnd q₀
  let op (v : Core) (q : P) (d : Tan q) :=
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (v.val.val q ![d])
  have readOp (v : Core) : ∀ᵐ q ∂μ, ∀ (d : Tan q) (s : E.Fiber q),
      T (core v) q d s = φ q • op v q d s := by
    filter_upwards [readCore v] with q hq
    intro d s
    dsimp only [T]
    rw [hq]
    change ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (φ q • v.val.val q ![d]) s = _
    rw [map_smul,ContinuousLinearMap.smul_apply]
    <;> rfl
  have average (v : Core) : ∃ t : Core,
      core t = (1/2 : ℝ) • (core v + ρ Complex.I (core v)) ∧
      (∀ q, Comm t.val.val q) ∧ (∀ q, Comm (phys t) q) := by
    obtain ⟨w,hw,_⟩ := hcore u v
    have hconj (q : P) (d : Tan q) (s : E.Fiber q) :
        op w q d (Z q s) = Z q (op v q d s) := by
      change ASDAdjoint.AdjointFiber.toEnd _ (w.val.val q ![d]) (Z q s) = _
      rw [hw, ← haxis q s]
      change ASDAdjoint.AdjointFiber.toEnd _ (conjAdjointFiber E γ₀ q (v.val.val q ![d]))
        (γ₀.map q s) = _
      rw [conjAdjointFiber_toEnd, ContinuousLinearEquiv.symm_apply_apply,haxis]
      <;> rfl
    have hwρ : core w = ρ Complex.I (core v) := by
      apply hEq
      filter_upwards [readOp w, readOp v, hConj Complex.I Complex.norm_I (core v)] with q hw' hv hi
      intro d s
      obtain ⟨r,rfl⟩ := (γ q Complex.I).surjective s
      rw [hi,ContinuousLinearEquiv.symm_apply_apply,hw',hv,hγi,hγi,hconj,map_smul]
    let t := core_smul E S.adjoint S.atlas g μ Aref.val.val Dref 1 m (1/2 : ℝ)
      (core_add E S.adjoint S.atlas g μ Aref.val.val Dref 1 m v w)
    have ht (q : P) : Comm t.val.val q := by
      intro d s
      have hrev := hconj q d (Z q s)
      rw [hZ,map_neg] at hrev
      have hrev' : op v q d (Z q s) = Z q (op w q d s) := by
        have he := congrArg (Z q) hrev
        rw [map_neg,hZ] at he
        exact (neg_inj.mp he).symm
      let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      have hop (r : E.Fiber q) : I (t.val.val q ![d]) r =
          (1/2 : ℝ) • (op v q d r + op w q d r) := by
        change I ((1/2 : ℝ) • (v.val.val q ![d] + w.val.val q ![d])) r = _
        rw [map_smul,map_add,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply]
        <;> rfl
      change Z q (I (t.val.val q ![d]) s) = I (t.val.val q ![d]) (Z q s)
      rw [hop,hop,map_smul,map_add,hconj,hrev',add_comm (Z q (op v q d s))]
    refine ⟨t,?_,ht,?_⟩
    · rw [← hwρ]
      apply Subtype.ext
      exact (jetMap_smul E S.adjoint S.atlas g μ Aref.val.val Dref 1 m (1/2 : ℝ)
        (core_add E S.adjoint S.atlas g μ Aref.val.val Dref 1 m v w)).trans
          (congrArg (fun r : ASDLinearization.SourceSpace μ m => (1/2 : ℝ) • r)
            (jetMap_add E S.adjoint S.atlas g μ Aref.val.val Dref 1 m v w))
    · intro q d s
      let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      change Z q (I (φ q • t.val.val q ![d]) s) = I (φ q • t.val.val q ![d]) (Z q s)
      simp only [map_smul,ContinuousLinearMap.smul_apply]
      exact congrArg (fun r : E.Fiber q => φ q • r) (ht q d s)
  intro x hx
  obtain ⟨y,hy,hyx⟩ := mem_closure_iff_seq_limit.mp (dense x)
  choose v hv using (show ∀ n, ∃ v : Core, core v = y n from hy)
  choose t ht using fun n => average (v n)
  refine ⟨t,fun n => core (t n),?_,?_⟩
  · let f : Ah → Ah := fun z => (1/2 : ℝ) • (z + ρ Complex.I z)
    have hf : Continuous f := (continuous_const_smul (1/2 : ℝ)).comp
      (continuous_id.add (ρ Complex.I).continuous)
    have hfx : f x = x := by
      change (1/2 : ℝ) • (x + ρ Complex.I x) = x
      rw [hx,← two_smul ℝ x,smul_smul]
      norm_num
    have hh : Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) := (hf.tendsto x).comp hyx
    rw [hfx] at hh
    apply hh.congr
    intro n
    rw [← hv n]
    exact (ht n).1.symm
  · intro k
    have hc := (ht k).2
    refine ⟨rfl,(hiff _).mpr ?_,smooth_smul_fun E S.adjoint φ hφsm (t k).val.val
      (t k).val.property.1,physCore _,hc.1,hc.2⟩
    filter_upwards [readCore (t k)] with q hq
    intro d s
    rw [hq]
    exact hc.2 q d s

end KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore
