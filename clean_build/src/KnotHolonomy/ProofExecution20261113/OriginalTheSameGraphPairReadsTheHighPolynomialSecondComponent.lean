import KnotHolonomy.ProofExecution20261113.OriginalOneWeightedVariationReadsTheHalfQuadraticSecondSlot
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 156000
set_option synthInstance.maxHeartbeats 5900000
set_option synthInstance.maxSize 7800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

open OriginalOneWeightedVariationReadsTheHalfQuadraticSecondSlot
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGraphPairReadsTheHighPolynomialSecondComponent

universe u

private theorem choose_section_ae.{v,w} {P : Type v} [MeasurableSpace P] (μ : Measure P)
    (V : P → Type w) [∀ p, Zero (V p)] (r : ∀ p, V p → Prop)
    (h : ∀ᵐ p ∂μ, ∃ v, r p v) :
    ∃ v : ∀ p, V p, ∀ᵐ p ∂μ, r p (v p) := by
  have aux (p : P) : ∃ w : V p, (∃ v, r p v) → r p w := by
    by_cases hp : ∃ v, r p v
    · obtain ⟨v, hv⟩ := hp
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun h' => False.elim (hp h')⟩
  choose v hv using aux
  exact ⟨v, h.mono fun p hp => hv p hp⟩

/-- B5680N 225–241 are used only on the diagonal. The domain is the
actual CoreGraph, not an assertion that all smooth variations lie in it. -/
theorem the_same_graph_pair_reads_the_actual_second_component_of_the_high_polynomial :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let readSD := fun (H : TF) (q : P) =>
      (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (readSD H)) →
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ A D m (fun _ => 1) →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ (x : X) (y : Y), (x.val, y.val) ∈ ASDLinearization.CoreGraph E J S.atlas g μ A D m φ β →
    ∀ᵐ q ∂μ, (Φ (incl x)).val 0 q =
      φ q • ((WithLp.ofLp (y + (1/2 : ℝ) • B x x).val).2 0 q) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro ad basis T TF phys
    Low readSD Φ hΦ hG hφ hPDE a β hβ X hX enc PhysOne incl hi Y targetFrame
    Aall B hrow hpair x y hxy
  obtain ⟨b, u₀, u₂, r₀, r₂, F, hx, hy, _, _, hu, he, _, hr⟩ := hxy
  have hb : PhysOne x b.val.val :=
    same_original_core_has_its_literal_unweighted_physical_realization S 1 m b (enc x) hx
  let v : T 1 := fun q => φ q • b.val.val q
  have hv : CovariantSobolev.SmoothTensor ad v := by
    intro q index
    let e := extChartAt (𝓡 4) q
    let Z := trivializationAt ad (ASDAdjoint.Fiber E) q
    have hχ : ContDiffOn ℝ ∞ (φ ∘ e.symm) (e.target ∩ e.symm ⁻¹' Z.baseSet) :=
      ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn).mono
        (fun _ hz => hz.1)
    apply (hχ.smul (b.val.property.1 q index)).congr
    intro z hz
    exact (Z.linear ℝ hz.2).2 _ _
  let Alt := fun q : P => TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q
  let cond := fun (q : P) (U : Alt q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    let isC := fun i j k : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
      op k t = op i (op j t) - op j (op i t)
    let sd := (1 / 2 : ℝ) • (U + ASDGeometry.hodgeAt G g q U)
    targetFrame q (Aall (B x x) q) = (WithLp.toLp 2 (0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
        basis sd.toContinuousMultilinearMap) : NativePointRows) ∧
      ∀ i j, ∃ r s : ASDAdjoint.Fiber E q,
        isC (b.val.val q ![i]) (b.val.val q ![j]) r ∧
        isC (b.val.val q ![j]) (b.val.val q ![i]) s ∧
        U ![i,j] = φ q • (r - s)
  obtain ⟨W, hW⟩ := choose_section_ae μ Alt cond
    (hpair x x b.val.val b.val.val hb hb)
  have hW₀ := hW.mono fun q hq => hq.2
  have hl := the_same_core_curvature_gives_the_unweighted_second_slot_with_factor_one_half
    S Φ hΦ hG hPDE a β hβ (incl x) b.val.val F W (hi x _ hb) hv he hW₀ u₂ r₂ hu hr
  let f := (WithLp.ofLp y.val).2 0
  let w := (WithLp.ofLp (B x x).val).2 0
  have hf : f = u₂.val 0 := by
    change y.val = WithLp.toLp 2 (u₀.val, u₂.val) at hy
    unfold f
    exact congrArg (fun z : ASDLinearization.TargetSpace μ m => (WithLp.ofLp z).2 0) hy
  have hs : (WithLp.ofLp (y + (1/2 : ℝ) • B x x).val).2 0 =
      f + (1/2 : ℝ) • w := by rfl
  filter_upwards [hl, hW, hrow (B x x),
    Lp.coeFn_add f ((1/2 : ℝ) • w), Lp.coeFn_smul (1/2 : ℝ) w] with q hlq hwq hq hsum hc
  have hquad : w q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 2) ad g q basis (readSD W q) :=
    congrArg (fun A : NativePointRows => (WithLp.ofLp A).2) (hq.symm.trans hwq.1)
  rw [hs, hsum]
  change _ = φ q • (f q + ((1/2 : ℝ) • w) q)
  rw [hc]
  change _ = φ q • (f q + (1/2 : ℝ) • w q)
  rw [hf, hquad]
  exact hlq

/-- Use the graph closure in Realizes exactly once. Neither the coefficients
of the pointwise multiplier nor their derivatives have to be estimated. -/
private theorem a_pointwise_scalar_relation_on_the_literal_core_graph_survives_its_closure.{v,w,z,t}
    {P : Type v} {X₀ : Type w} {Y₀ : Type z} {V : Type t} [MeasurableSpace P] [MetricSpace X₀] [MetricSpace Y₀]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure P) (φ : P → ℝ) (X : Set X₀) (Y : Set Y₀)
    (T : X → Y) (D : Set (X₀ × Y₀))
    (hgraph : range (fun x : X => (x.val, (T x).val)) = closure D)
    (f g : X → Lp V 2 μ) (hf : Continuous f) (hg : Continuous g)
    (hD : ∀ x : X, (x.val, (T x).val) ∈ D → ∀ᵐ q ∂μ, f x q = φ q • g x q) :
    ∀ x : X, ∀ᵐ q ∂μ, f x q = φ q • g x q := by
  intro x
  have h : (x.val, (T x).val) ∈ closure D := by
    rw [← hgraph]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp h
  have hpoint (n : ℕ) : ∃ w : X, (w.val, (T w).val) = z n := by
    change z n ∈ range (fun w : X => (w.val, (T w).val))
    rw [hgraph]
    exact subset_closure (hz n)
  choose w hw using hpoint
  have hwlim : Tendsto w atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact hlim.fst_nhds.congr fun n => congrArg Prod.fst (hw n).symm
  have hrows (n : ℕ) : ∀ᵐ q ∂μ, f (w n) q = φ q • g (w n) q :=
    hD (w n) (by rw [hw n]; exact hz n)
  have h₁ := (hf.tendsto x).comp hwlim
  have h₂ := (hg.tendsto x).comp hwlim
  obtain ⟨n₁, hn₁, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, hright⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hn₁.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hleft, hright, ae_all_iff.2 hrows] with q hl hr hall
  apply tendsto_nhds_unique (hl.comp hn₂.tendsto_atTop)
  exact (hr.const_smul (φ q)).congr' (Eventually.of_forall fun n => (hall (n₁ (n₂ n))).symm)

private theorem zero_of_scaled_row_iff.{v,w}
    {P : Type v} {V : Type w} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure P) (φ : P → ℝ) (hφ : ∀ q, 0 < φ q)
    (f g : Lp V 2 μ) (h : ∀ᵐ q ∂μ, f q = φ q • g q) :
    f = 0 ↔ g = 0 := by
  constructor
  · intro hf
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_zero (E := V) (p := 2) (μ := μ)] with q hq hz
    change (0 : Lp V 2 μ) q = 0 at hz
    rw [hf, hz] at hq
    exact ((smul_eq_zero.mp hq.symm).resolve_left (hφ q).ne').trans hz.symm
  intro hg
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_zero (E := V) (p := 2) (μ := μ)] with q hq hz
  change (0 : Lp V 2 μ) q = 0 at hz
  rw [hg, hz, smul_zero] at hq
  exact hq.trans hz.symm

private theorem admitted_jet_vanishes_exactly_when_its_first_slot_vanishes
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (j k : ℕ) (wt : ASDGeometry.Complement S.completion → ℝ)
    (ha : S.SobolevAdmissionOutput j k wt)
    (z : ASDDomains.JetSpace S.measure j k)
    (hz : z ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint j k) : z = 0 ↔ z 0 = 0 := by
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let Z := ASDDomains.Sobolev E J S.atlas g μ A D j k
  have h0 : (0 : ASDDomains.JetSpace μ j k) ∈
      ASDDomains.SobolevJetSet E J S.atlas g μ A D j k := by
    rw [← AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ A D j k]
    exact (AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D j k).zero_mem
  constructor
  · rintro rfl
    rfl
  intro h
  have hsame : (⟨z,hz⟩ : Z) = (⟨0,h0⟩ : Z) := ha.faithful h
  exact congrArg Subtype.val hsame

private theorem second_component_of_the_fixed_target
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (y : ASDLinearization.TargetSpace S.measure S.order)
    (hy : y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order) :
    (WithLp.ofLp y).2 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1) := by
  let μ := S.measure
  let m := S.order
  let Y := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 2 (m-1)
  let proj : ASDLinearization.TargetSpace μ m →L[ℝ] ASDDomains.JetSpace μ 2 (m-1) :=
    WithLp.sndL 2 ℝ _ _
  have hc : IsClosed Y := isClosed_closure
  change y ∈ proj ⁻¹' Y
  apply closure_minimal _ (hc.preimage proj.continuous) hy
  rintro z ⟨b₀, b₂, F, rfl, _⟩
  exact subset_closure (mem_range_self b₂)

/-- Vanishing of the entire high two-form jet is equivalent to the original
unweighted ASD equation. The high scalar jet can be arbitrary. -/
private theorem the_second_target_jet_vanishes_exactly_at_the_original_solution :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    S.OriginalDomainGaugeAdmissionOutput → (∀ q : P, 0 < φ q) →
    ∀ Φ : S.Configuration → Low,
    (∀ x z, (x,z) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ A D m ↔ Φ x = z) →
    ∀ (x : S.Configuration) (y : ASDLinearization.TargetSpace μ m),
    y ∈ ASDLinearization.TargetSet E J S.atlas g μ A D m →
    (∀ᵐ q ∂μ, (Φ x).val 0 q = φ q • ((WithLp.ofLp y).2 0 q)) →
    (ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1) x ↔
      (WithLp.ofLp y).2 = 0) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro Low hadm hφ Φ hgraph x y hy hrow
  have he : ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1) x ↔
      (Φ x).val = 0 := by
    constructor
    · rintro ⟨b, hb, h⟩
      rw [(hgraph _ _).mp h]
      exact hb
    exact fun hz => ⟨Φ x, hz, (hgraph _ _).mpr rfl⟩
  rw [he,
    admitted_jet_vanishes_exactly_when_its_first_slot_vanishes S 2 (m-2) (fun _ => 1)
      hadm.equation _ (Φ x).property,
    admitted_jet_vanishes_exactly_when_its_first_slot_vanishes S 2 (m-1) φ
      hadm.selfDualTarget _ (second_component_of_the_fixed_target S y hy)]
  exact zero_of_scaled_row_iff μ φ hφ _ _ hrow

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let readSD := fun (H : TF) (q : P) =>
      (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (readSD H)) →
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ A D m (fun _ => 1) →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ (x : X) (y : Y), (x.val, y.val) ∈ ASDLinearization.CoreGraph E J S.atlas g μ A D m φ β →
    ∀ᵐ q ∂μ, (Φ (incl x)).val 0 q =
      φ q • ((WithLp.ofLp (y + (1/2 : ℝ) • B x x).val).2 0 q) := the_same_graph_pair_reads_the_actual_second_component_of_the_high_polynomial.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGraphPairReadsTheHighPolynomialSecondComponent
