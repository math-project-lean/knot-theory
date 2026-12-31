import KnotHolonomy.ProofExecution20261113.OriginalFullResidualJetsAreTransportedByTheirMeasuredGauge
import KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCompactBodyAffineAtomFirstJet
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
open KnotHolonomy.ProofExecution20261113.OriginalFullResidualJetsAreTransportedByTheirMeasuredGauge
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_test_through from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private physical_fiber_end from
  KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows

namespace KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceArrowsUseTheSameConjugatedGraph
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The precise original uncut-ends implication is a hypothesis, not a replacement
for the full graph nor a theorem claimed here. -/
def SameUncutInput : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions →
    ∀ (u : ArrowCore S) (a a' : ConnCore S), coreArrow S u a a' →
    ∀ (R : EndRestrictionOutput S (coreConnection S a)) («Π₀» : FamilyAt K)
      (V : ∀ e, SmoothGradientOutput ν («Π₀» e)) (path : Bool → ℝ → Perturbation)
      (γ : ℝ) (ε C M L B : Bool → ℝ) (F F' W : ASDClosedGraph.TwoForm S.bundle),
      actualTimedLift S «Π₀» V path (coreConnection S a) R W →
      sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
      (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F' q v) (u.val.map q s) =
          u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (F q v) s)) →
      ∃ (R' : EndRestrictionOutput S (coreConnection S a')) (W' : ASDClosedGraph.TwoForm S.bundle),
        actualTimedLift S «Π₀» V path (coreConnection S a') R' W' ∧
        (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (W' q v) (u.val.map q s) =
            u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (W q v) s)) ∧
        (∀ q, readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W') q =
          rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q)) ∧
        sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a' R' F' W'


theorem intertwiningCurvatureAt (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ArrowCore S) (a a' : ConnCore S)
    (A A' : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F F' : ASDClosedGraph.TwoForm S.bundle)
    (ha : sameNativeSmoothPrototype S a A F)
    (ha' : sameNativeSmoothPrototype S a' A' F')
    (hi : ASDConfiguration.Intertwines S.bundle u.val A A') :
    letI := S.completion.ambientCharts
    ∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) s,
      ASDAdjoint.AdjointFiber.toEnd _ (F' q v) (u.val.map q s) =
        u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (F q v) s) := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro q v w
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
  let us : ASDAdjoint.OriginalSection E := fun p => u.val.map p (s p)
  have hus : ASDAdjoint.SmoothOriginalSection E us := u.val.smooth.comp hs
  let Zs (Z : ASDConfiguration.VectorField (G := G)) : ASDAdjoint.OriginalSection E :=
    fun p => A.val.val s p (Z p)
  have hZZ (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothOriginalSection E (Zs Z) := by
    have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hZ p)
  have he (Z : ASDConfiguration.VectorField (G := G)) :
      (fun p => A'.val.val us p (Z p)) = (fun p => u.val.map p (Zs Z p)) :=
    funext (fun p => hi s hs p (Z p))
  have hc := ha.2.1 X Y s hX hY hs q
  have hc' := ha'.2.1 X Y us hX hY hus q
  have hv : ![X q,Y q] = v := by
    rw [hXq,hYq]
    funext i
    fin_cases i <;> rfl
  have ht : us q = u.val.map q w := congrArg (u.val.map q) hsq
  rw [hv,hsq] at hc
  rw [hv,ht] at hc'
  rw [← hc',← hc]
  unfold ASDClosedGraph.nativeCurvatureAction
  have hL : ∀ r, A'.val.val us q r = u.val.map q (A.val.val s q r) := hi s hs q
  rw [he Y,he X]
  have hY' := hi (Zs Y) (hZZ Y hY) q (X q)
  have hX' := hi (Zs X) (hZZ X hX) q (Y q)
  rw [hY',hX',hL,map_sub,map_sub]


theorem fiber_transport_iff (S : ASDSetup.Raw.{u} disk ν omega)
    (w : ArrowCore S) (A B : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    (∀ q v, B q v = physicalFiberAction S
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle w.val) q q (A q v)) ↔
    (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (B q v) (w.val.map q s) =
        w.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q v) s)) := by
  letI := S.completion.ambientCharts
  constructor
  · intro he q v s
    rw [he,physical_fiber_end]
    change w.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q v)
      ((w.val.map q).symm (w.val.map q s))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · intro he q v
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (B q v) =
      ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S
        (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle w.val) q q (A q v))
    rw [physical_fiber_end]
    apply ContinuousLinearMap.ext
    intro s
    have hs := he q v ((w.val.map q).symm s)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hs
    exact hs

theorem plus_point_transport (S : ASDSetup.Raw.{u} disk ν omega)
    (w : ArrowCore S) (A B : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    let U := fun q => physicalFiberAction S
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle w.val) q q
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (∀ q v, B q v = U q (A q v)) →
    ∀ q v, plus B q v = U q (plus A q v) := by
  letI := S.completion.ambientCharts
  intro U plus h q v
  simp only [plus, ASDClosedGraph.selfDualPart, ASDGeometry.hodgeAt,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, map_add,
    ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smulRight_apply,
    ContinuousAlternatingMap.sum_apply, h, map_sum, map_smul]

def twistPhysical (S : ASDSetup.Raw.{u} disk ν omega)
    (w : ArrowCore S) (D : ASDClosedGraph.TwoForm S.bundle) :
    ASDClosedGraph.TwoForm S.bundle := by
  letI := S.completion.ambientCharts
  intro q
  let U := physicalFiberAction S (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle w.val) q q
  exact U.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (D q)

theorem twist_plus (S : ASDSetup.Raw.{u} disk ν omega)
    (w : ArrowCore S) (D : ASDClosedGraph.TwoForm S.bundle)
    (hD : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric D = D) :
    ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (twistPhysical S w D) =
      twistPhysical S w D := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have h := plus_point_transport S w D (twistPhysical S w D) (fun _ _ => rfl) q v
  rw [hD] at h
  exact h


def ExpectedTransportOfTheSameFullGraph : Prop :=
  SameUncutInput.{u} →
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S Z value further B Ω →
    ∀ (P : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν (P e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₀ : Bool → ℝ)
      (b : Coefficients) (g : S.Gauge) (x x' : S.Configuration)
      (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
      (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
    weakArrow S g x x' →
    actualFullZeroTrace S P V path γ ε C M L B₀ Ω b x a y F W →
    ∃ (un : ℕ → ArrowCore S) (a' : ℕ → ActualCore S) (y' : ℕ → EquationSpace S)
      (F' W' : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto (arrowRead S ∘ un) atTop (𝓝 g.val) ∧
      actualFullZeroTrace S P V path γ ε C M L B₀ Ω b x' a' y' F' W' ∧
      ∀ n, coreArrow S (un n) (a n) (a' n) ∧
        ∃ (D D' : ASDClosedGraph.TwoForm S.bundle) (d d' : EquationCore S),
          (readOriginalFullCurvature S D =ᵐ[S.measure] fun q => Ω (a n) b q) ∧
          (readOriginalFullCurvature S D' =ᵐ[S.measure] fun q => Ω (a' n) b q) ∧
          (y n).val = residualJet S d ∧ (y' n).val = residualJet S d' ∧
          ∀ q v,
            let U := physicalFiberAction S
              (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (un n).val) q q
            F' n q v = U (F n q v) ∧ W' n q v = U (W n q v) ∧
            D' q v = U (D q v) ∧ d'.val.val q v = U (d.val.val q v)

theorem the_same_weak_arrow_preserves_the_original_full_zero_trace :
    ExpectedTransportOfTheSameFullGraph.{u} := by
  classical
  intro h2 K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hM X value further B Ω hTable P V path γ ε C M L B₀ b u x x' a y F W hu hz
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  obtain ⟨⟨z,hz,haz⟩,hrows⟩ := hz
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp haz
  have hy : Tendsto (fun n => (y n).val) atTop (𝓝 0) := by
    rw [← hz]
    have hy' : Tendsto (fun n => y n) atTop (𝓝 z) := (continuous_snd.tendsto _).comp haz
    exact (continuous_subtype_val.tendsto z).comp hy'
  have hDom := (the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure S hGeom hM).1
  -- Only the zero coefficient is needed to lift the prescribed source sequence.
  have hzero (n : ℕ) : Ω (a n) (0 : Coefficients) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hB,_⟩ := hTable.2.2 (a n)
    have h : ‖Ω (a n) (0 : Coefficients)‖^2 / (2 : ℝ) ≤ 0 := by
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hB 0
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg ‖Ω (a n) (0 : Coefficients)‖]
  have hl : Tendsto (fun n => Ω (a n) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hzero n).symm
  obtain ⟨un,a',_,har,hun,ha',_,_,_⟩ :=
    the_original_weak_arrow_transports_the_same_summed_body_limit_without_replacing_the_core_sequence S
      X value further B Ω hTable hGeom hM hDom 0 u x x' a 0 hu ha hl
  have hdata (n : ℕ) : ∃ (D : ASDClosedGraph.TwoForm S.bundle) (d : EquationCore S),
      plus D = D ∧
      (readOriginalFullCurvature S D =ᵐ[S.measure] fun q => Ω (a n) b q) ∧
      (y n).val = residualJet S d ∧
      ∀ q, d.val.val q = (plus (F n) q).toContinuousMultilinearMap +
        (plus (W n) q).toContinuousMultilinearMap + (D q).toContinuousMultilinearMap := by
    obtain ⟨_,_,D,d,_,_,_,h₁,h₂,h₃,h₄⟩ := hrows n
    exact ⟨D,d,h₁,h₂,h₃,h₄⟩
  choose D d hD hΩ hjet hfull using hdata
  have hd : Tendsto (residualJet S ∘ d) atTop (𝓝 0) := hy.congr hjet
  obtain ⟨d',hconj,hend⟩ :=
    the_same_measured_gauge_transports_the_whole_vanishing_residual_jet S hGeom hM u un d hun hd
  let y' : ℕ → EquationSpace S := fun n =>
    ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-2) (d' n)
  have hy' : Tendsto y' atTop (𝓝 z) := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr
    rw [hz]
    exact hend
  have hstage (n : ℕ) :
      ∃ F' W' : ASDClosedGraph.TwoForm S.bundle,
        fullCoreRows S P V path γ ε C M L B₀ Ω b (a' n) (y' n) F' W' ∧
        (readOriginalFullCurvature S (twistPhysical S (un n) (D n)) =ᵐ[S.measure]
          fun q => Ω (a' n) b q) ∧
        ∀ q v,
          let U := physicalFiberAction S
            (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (un n).val) q q
          F' q v = U (F n q v) ∧ W' q v = U (W n q v) := by
    obtain ⟨A,R,_,_,hA,hw,hs,_,_,_,_⟩ := hrows n
    obtain ⟨A',F',hA'⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S (a' n)
    have hT := the_same_sharp_body_table_commutes_with_its_actual_native_core_arrows S
      X value further B Ω hTable (un n) (a n) (a' n) (har n)
    have hf := intertwiningCurvatureAt S (un n) (a n) (a' n) A A' (F n) F' hA hA'
      (hT.1 A A' hA.1 hA'.1)
    obtain ⟨R',W',hw',hv,_,hs'⟩ := h2 S hν hGeom (un n) (a n) (a' n) (har n)
      R P V path γ ε C M L B₀ (F n) F' (W n) hw hs hf
    have hf' := (fiber_transport_iff S (un n) (F n) F').mpr hf
    have hv' := (fiber_transport_iff S (un n) (W n) W').mpr hv
    let D' := twistPhysical S (un n) (D n)
    have hΩ' : readOriginalFullCurvature S D' =ᵐ[S.measure] fun q => Ω (a' n) b q :=
      ((hT.2 b).2 (D n) D' (hΩ n)).mpr
        (Eventually.of_forall ((fiber_transport_iff S (un n) (D n) D').mp fun _ _ => rfl))
    refine ⟨F',W',?_,hΩ',fun q v => ⟨hf' q v,hv' q v⟩⟩
    refine ⟨A',R',D',d' n,hA',hw',hs',twist_plus S (un n) (D n) (hD n),hΩ',rfl,?_⟩
    intro q
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hconj n q v,hfull n q]
    let U := physicalFiberAction S
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (un n).val) q q
    change U (plus (F n) q v + plus (W n) q v + D n q v) =
      plus F' q v + plus W' q v + U (D n q v)
    rw [map_add,map_add,plus_point_transport S (un n) (F n) F' hf' q v,
      plus_point_transport S (un n) (W n) W' hv' q v]
  choose F' W' hrows' hbody hlink using hstage
  refine ⟨un,a',y',F',W',hun,⟨⟨z,hz,ha'.prodMk_nhds hy'⟩,hrows'⟩,fun n => ?_⟩
  refine ⟨har n,D n,twistPhysical S (un n) (D n),d n,d' n,hΩ n,hbody n,hjet n,rfl,?_⟩
  intro q v
  exact ⟨(hlink n q v).1,(hlink n q v).2,rfl,hconj n q v⟩


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``intertwiningCurvatureAt
  let some (.thmInfo info) := env.find? decl | throwError "B3036 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``smooth_test_through, 2),
    (``smoothOriginalSection_surjective_at, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3036 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3036_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3036 unexpected axioms {decl} {axs}"
  logInfo m!"B3036_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``fiber_transport_iff
  let some (.thmInfo info) := env.find? decl | throwError "B3036 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``physical_fiber_end, 9)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3036 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3036_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3036 unexpected axioms {decl} {axs}"
  logInfo m!"B3036_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``twist_plus
  let some (.thmInfo info) := env.find? decl | throwError "B3036 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``plus_point_transport, 10)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3036 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3036_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3036 unexpected axioms {decl} {axs}"
  logInfo m!"B3036_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_same_weak_arrow_preserves_the_original_full_zero_trace
  let some (.thmInfo info) := env.find? decl | throwError "B3036 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest.the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows.the_original_weak_arrow_transports_the_same_summed_body_limit_without_replacing_the_core_sequence, 23),
    (``KnotHolonomy.ProofExecution20261113.OriginalFullResidualJetsAreTransportedByTheirMeasuredGauge.the_same_measured_gauge_transports_the_whole_vanishing_residual_jet, 12),
    (``KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces.actual_core_smooth_cartan_reads_the_same_weak_row, 6),
    (``KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows.the_same_sharp_body_table_commutes_with_its_actual_native_core_arrows, 14),
    (``intertwiningCurvatureAt, 15),
    (``fiber_transport_iff, 8),
    (``twist_plus, 8),
    (``plus_point_transport, 10)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3036 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3036_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3036 unexpected axioms {decl} {axs}"
  logInfo m!"B3036_STD3 {decl} {axs}"

#print axioms the_same_weak_arrow_preserves_the_original_full_zero_trace
end KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceArrowsUseTheSameConjugatedGraph
