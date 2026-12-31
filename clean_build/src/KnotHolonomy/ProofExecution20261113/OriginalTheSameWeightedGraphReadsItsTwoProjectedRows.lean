import KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedGraphReadsItsTwoProjectedRows

universe u

private theorem three_slots.{v, w} {P : Type v} {X : Type w} {U V W Z : Type} [MeasurableSpace P] [TopologicalSpace Z] [T2Space Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure P) (J₀ : X →L[ℝ] Lp U 2 μ) (J₁ : X →L[ℝ] Lp V 2 μ)
    (R : X →L[ℝ] Lp W 2 μ) (A : P → U × V → Z) (B : P → W → Z)
    (hA : ∀ q, Continuous (A q)) (hB : ∀ q, Continuous (B q)) :
    IsClosed {x : X | ∀ᵐ q ∂μ, B q (R x q) = A q (J₀ x q,J₁ x q)} := by
  refine IsSeqClosed.isClosed ?_
  intro x w hx hw
  obtain ⟨n₀,hn₀,h₀⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((J₀.continuous.tendsto w).comp hw)).exists_seq_tendsto_ae
  obtain ⟨n₁,hn₁,h₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (((J₁.continuous.tendsto w).comp hw).comp
      hn₀.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨n₂,hn₂,h₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (((R.continuous.tendsto w).comp hw).comp
      (hn₀.tendsto_atTop.comp hn₁.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h₀,h₁,h₂,ae_all_iff.2 hx] with q hq₀ hq₁ hq₂ hall
  have h0 := hq₀.comp (hn₁.tendsto_atTop.comp hn₂.tendsto_atTop)
  have h1 := hq₁.comp hn₂.tendsto_atTop
  apply tendsto_nhds_unique ((hB q).continuousAt.tendsto.comp hq₂)
  exact ((hA q).continuousAt.tendsto.comp (h0.prodMk_nhds h1)).congr'
    (Eventually.of_forall fun n => (hall (n₀ (n₁ (n₂ n)))).symm)

private theorem first_row_after_weight :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A D 1 k
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let s := preferredOrientationSign G
    let firstRows := fun q => nativeFirstRows (s q)
    let cut := fun q => actualOriginalCutoffRows (s q)
      (fun i => d q (CovariantSobolev.metricFrame g q i))
    let one := fun k : ℕ => (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ : Fin (k+1+1))
    S.GeometryConditions →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (k l : ℕ) (ι : X 1 (k+1) →L[ℝ] X 1 (l+1)),
    (∀ (a : Core (k+1)) (x : X 1 (k+1)), x.val = jet (k+1) a →
      ∃ b : Core (l+1), (ι x).val = jet (l+1) b ∧ b.val.val = fun q => φ q • a.val.val q) →
    ∀ (x : X 1 (k+1)), ∀ᵐ q ∂μ,
      firstRows q ((ι x).val (one l) q) =
        φ q • (firstRows q (x.val (one k) q) + cut q (x.val 0 q)) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ A D φ X Core jet d s firstRows cut one hG hφ hp k l ι hι x
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let proj₀ : ASDDomains.JetSpace μ 1 (k+1) →L[ℝ] Lp (NativeCoordinate 1) 2 μ :=
    PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (k+1+1))
  let proj₁ (n : ℕ) : ASDDomains.JetSpace μ 1 (n+1) →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    PiLp.proj (𝕜 := ℝ) 2 _ (one n)
  let J₀ : X 1 (k+1) →L[ℝ] Lp (NativeCoordinate 1) 2 μ :=
    proj₀.comp (X 1 (k+1)).subtypeL
  let J₁ : X 1 (k+1) →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    (proj₁ k).comp (X 1 (k+1)).subtypeL
  let R : X 1 (k+1) →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    (proj₁ l).comp ((X 1 (l+1)).subtypeL.comp ι)
  let F (q : P) (p : NativeCoordinate 1 × NativeCoordinate 2) :=
    φ q • (firstRows q p.2 + cut q p.1)
  have hF (q : P) : Continuous (F q) := by
    have hS : Continuous (fun p : NativeCoordinate 1 × NativeCoordinate 2 =>
        firstRows q p.2) :=
      (firstRows q).continuous.comp continuous_snd
    have hC : Continuous (fun p : NativeCoordinate 1 × NativeCoordinate 2 =>
        cut q p.1) :=
      (cut q).continuous.comp continuous_fst
    exact (hS.add hC).const_smul (φ q)
  have hClosed := three_slots μ J₀ J₁ R F (fun q => firstRows q) hF (fun q => (firstRows q).continuous)
  have hX : (X 1 (k+1) : Set _) = closure (range (jet (k+1))) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)
  let lift (a : Core (k+1)) : X 1 (k+1) := ⟨jet (k+1) a,by
    change jet (k+1) a ∈ (X 1 (k+1) : Set _)
    rw [hX]
    exact subset_closure (mem_range_self a)⟩
  have hDense : DenseRange lift := by
    intro w
    apply closure_subtype.mpr
    have he : ((Subtype.val : X 1 (k+1) → ASDDomains.JetSpace μ 1 (k+1)) '' range lift) =
        range (jet (k+1)) := by
      apply Set.ext
      intro v
      constructor
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨lift a,mem_range_self a,rfl⟩
    rw [he,← hX]
    exact w.property
  refine closure_minimal ?_ hClosed (hDense x)
  rintro _ ⟨a,rfl⟩
  obtain ⟨v,hv,ht⟩ := hι a (lift a) rfl
  let U := a.val.val
  have hi := hφ.inv₀ (fun q => (hp q).ne')
  obtain ⟨Tb,Tn,_,_,hb,hn,hs⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor S hG φ hφ hi hp U a.val.property.1
  let T : ASDAdjoint.CovariantTensor E 2 := fun q => φ q • Tn q
  have hT (q : P) (w : Fin 2 → TangentSpace (𝓡 4) q) :
      T q w = CovariantSobolev.jetAt ad g D.val v.val.val 1 q w := by
    change φ q • Tn q w = _
    rw [hn,smul_inv_smul₀ (hp q).ne',ht]
  have h0 : (fun q => jet (k+1) a 0 q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) U 0 :=
    (a.val.property.2 0).coeFn_toLp
  have h1 : (fun q => jet (k+1) a (one k) q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) U 1 :=
    (a.val.property.2 (one k)).coeFn_toLp
  have h2 : (fun q => jet (l+1) v (one l) q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) v.val.val 1 :=
    (v.val.property.2 (one l)).coeFn_toLp
  filter_upwards [h0,h1,h2] with q hq0 hq1 hq2
  change firstRows q ((ι (lift a)).val (one l) q) =
    φ q • (firstRows q (jet (k+1) a (one k) q) + cut q (jet (k+1) a 0 q))
  rw [hv,hq0,hq1,hq2,← same_first_tensor_read_is_the_original_first_jet S v.val.val T hT q]
  let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q b
  have hNorm := same_normalized_first_rows_are_the_actual_two_jet_formula S d U Tb Tn hb hs q
  change firstRows q (read (φ q • Tn q)) = _
  rw [map_smul,map_smul]
  exact congrArg (fun v => φ q • v) hNorm

private theorem restrict_realized_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let X := fun k : ℕ => ASDLinearization.SourceSpace μ k
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (l m : ℕ) (h : l ≤ m)
      (U : Submodule ℝ (X l)) (V : Submodule ℝ (Y l))
      (U' : Submodule ℝ (X m)) (V' : Submodule ℝ (Y m))
      (T : U →L[ℝ] V) (T' : U' →L[ℝ] V'),
      ASDLinearization.Realizes E J S.atlas g μ A D l S.weight β U V T →
      ASDLinearization.Realizes E J S.atlas g μ A D m S.weight β U' V' T' →
    ∀ x : U', ∃ z : U, z.val = actualOriginalJetRestriction S 1 l m h x.val ∧
      (T z).val = actualOriginalTargetJetRestriction S l m h (T' x).val := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ A D X Y β l m h U V U' V' T T' hT hT' x
  let core (k : ℕ) := ASDLinearization.CoreGraph E J S.atlas g μ A D k S.weight β
  let rx := actualOriginalJetRestriction S 1 l m h
  let ry := actualOriginalTargetJetRestriction S l m h
  let R : X m × Y m → X l × Y l := fun v => (rx v.1,ry v.2)
  have hR : Continuous R :=
    (rx.continuous.comp continuous_fst).prodMk (ry.continuous.comp continuous_snd)
  have hsub : core m ⊆ R ⁻¹' closure (core l) := by
    rintro v ⟨b,u₀,u₂,r₀,r₂,F,hx,hy,ht,h₀,h₂,hF,hr,hp⟩
    change R v ∈ closure (core l)
    apply subset_closure
    let sob (p k : ℕ) := ASDDomains.Sobolev E J S.atlas g μ A.val.val D p k
    let drop (p : ℕ) (u : sob p (m-1)) : sob p (l-1) :=
      ⟨actualOriginalJetRestriction S p (l-1) (m-1) (Nat.sub_le_sub_right h 1) u.val,
        actual_original_jet_restriction_maps_sobolev_set S p (l-1) (m-1)
          (Nat.sub_le_sub_right h 1) u.val u.property⟩
    refine ⟨actualOriginalCoreRestriction S 1 l m h b,drop 0 u₀,drop 2 u₂,r₀,r₂,F,?_,?_,
      actual_original_target_jet_restriction_maps_target_set S l m h v.2 ht,
      h₀,h₂,hF,hr,hp⟩
    · change rx v.1 = _
      rewrite [hx]
      rfl
    · change ry v.2 = _
      rewrite [hy]
      rfl
  have hhigh : (x.val,(T' x).val) ∈ closure (core m) := by
    change (x.val,(T' x).val) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ A D m S.weight β
    rw [← hT'.2.2.2.2]
    exact ⟨x,rfl⟩
  have hlow : (rx x.val,ry (T' x).val) ∈
      ASDLinearization.ClosedGraph E J S.atlas g μ A D l S.weight β :=
    closure_minimal hsub (isClosed_closure.preimage hR) hhigh
  rw [← hT.2.2.2.2] at hlow
  obtain ⟨z,hz⟩ := hlow
  exact ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem weighted_high_read :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let L := fun q => actualOriginalCutoffRows (s q) (fun i => d q (CovariantSobolev.metricFrame g q i))
    let read := fun (k : ℕ) (a : Y k) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
      (Pa : X 1 1 →L[ℝ] TY) (T : X 1 4 →L[ℝ] W)
      (B : P → NativeCoordinate 1 →L[ℝ] NativePointRows) (ι : X 1 4 →L[ℝ] X 1 3),
      ASDLinearization.Realizes E J S.atlas g μ A D 1 φ β (X 1 1) TY Pa →
      ASDLinearization.Realizes E J S.atlas g μ A D 4 φ β (X 1 4) W T →
      (∀ z : X 1 1, read 1 (Pa z).val =ᵐ[μ]
        fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
      (∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
        ∃ b : Core 3, (ι x).val = jet 3 b ∧ b.val.val = fun q => φ q • a.val.val q) →
      (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ x : X 1 4, ∀ᵐ q ∂μ,
      R q ((ι x).val 1 q) + B q ((ι x).val 0 q) = φ q • read 4 (T x).val q := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ A D φ X Y Core jet d s R L read hφ hp β TY W Pa T B ι hPa hT ha hCore hι x
  obtain ⟨z,hz,hpaz⟩ := restrict_realized_graph S β 1 4 (by decide)
    (X 1 1) TY (X 1 4) W Pa T hPa hT x
  have hx0 : z.val 0 = x.val 0 := by
    rewrite [hz,actual_original_jet_restriction_value]
    rfl
  have hx1 : z.val 1 = x.val 1 := by
    rewrite [hz,actual_original_jet_restriction_value]
    rfl
  have hy : read 1 (Pa z).val = read 4 (T x).val := by
    rewrite [hpaz]
    rfl
  have hi := first_row_after_weight S hGeom hφ hp 3 2 ι hCore x
  filter_upwards [ha z,hi,hι x] with q aq iq eq
  change read 1 (Pa z).val q =
    R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q) at aq
  change R q ((ι x).val 1 q) = φ q • (R q (x.val 1 q) + L q (x.val 0 q)) at iq
  rw [hy,hx0,hx1] at aq
  rw [iq,eq,aq,map_smul,← smul_add]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let L := fun q => actualOriginalCutoffRows (s q) (fun i => d q (CovariantSobolev.metricFrame g q i))
    let read := fun (k : ℕ) (a : Y k) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
      (Pa : X 1 1 →L[ℝ] TY) (T : X 1 4 →L[ℝ] W)
      (B : P → NativeCoordinate 1 →L[ℝ] NativePointRows) (ι : X 1 4 →L[ℝ] X 1 3),
      ASDLinearization.Realizes E J S.atlas g μ A D 1 φ β (X 1 1) TY Pa →
      ASDLinearization.Realizes E J S.atlas g μ A D 4 φ β (X 1 4) W T →
      (∀ z : X 1 1, read 1 (Pa z).val =ᵐ[μ]
        fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
      (∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
        ∃ b : Core 3, (ι x).val = jet 3 b ∧ b.val.val = fun q => φ q • a.val.val q) →
      (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ x : X 1 4, ∀ᵐ q ∂μ,
      R q ((ι x).val 1 q) + B q ((ι x).val 0 q) = φ q • read 4 (T x).val q := weighted_high_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedGraphReadsItsTwoProjectedRows
