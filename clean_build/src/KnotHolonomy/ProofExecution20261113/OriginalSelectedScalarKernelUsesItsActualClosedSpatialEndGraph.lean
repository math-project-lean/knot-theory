import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualBoundedEndCurlTests
import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
open OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap
  (the_same_bounded_physical_slices_have_their_actual_closed_graph_gap)
open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
open OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationGradientBochnerBridge
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalSelectedScalarKernelHasItsActualEndModesRemoved
open OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

open private readValue readCurl
  from KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
open private oneTensor
  from KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph

abbrev Covector (K : Representative) := (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

abbrev tensor {K : Representative} (a : Covector K) (q : Complement K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

abbrev ValueRow := EuclideanSpace ℝ (Fin 3)
abbrev JetRow := EuclideanSpace ℝ (Fin 3 × Fin 3)

def valueRead (K : Representative) (n : ℕ) (a : Covector K) (q : Complement K) : ValueRow :=
  WithLp.toLp 2 (fun i => a q (patchedConeFrame K (n : ℝ) 1 q i))

def jetRead (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Covector K) (q : Complement K) : JetRow :=
  WithLp.toLp 2 (fun ij =>
    let e := patchedConeFrame K (n : ℝ) 1
    jetAt ℝ (BoundaryConeMetric.metric K (n : ℝ) hn)
      (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ)
      (tensor a) 1 q ![e q ij.1,e q ij.2])

def axisLift (K : Representative) (n : ℕ) (a : Covector K) : Prop :=
  let E := ℝ × E2
  let Φ := fun (s : Circle) (x : E) =>
    tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
  let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
    (x.1, CompatibleCover.normalRotation c.val x.2)
  ∀ s : Circle,
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
      let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
      ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
        (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
        ∀ x ∈ U, x.2 ≠ 0 →
          ∃ hx : Φ s x ∉ range K, ∀ v : E,
            let q : Complement K := ⟨Φ s x,hx⟩
            α x v = a q
              ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse
                (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))

abbrev GraphSpace (K : Representative) (n : ℕ) :=
  WithLp 2 (Lp ValueRow 2 (patchedConeMeasure K (n : ℝ)) ×
    Lp JetRow 2 (patchedConeMeasure K (n : ℝ)))

abbrev Core (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :=
  {a : Covector K // SmoothTensor ℝ (tensor a) ∧ axisLift K n a ∧
    MemLp (valueRead K n a) 2 (patchedConeMeasure K (n : ℝ)) ∧
    MemLp (jetRead K n hn a) 2 (patchedConeMeasure K (n : ℝ))}

def graphRead (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Core K n hn) : GraphSpace K n :=
  WithLp.toLp 2 (a.property.2.2.1.toLp (valueRead K n a.val),
    a.property.2.2.2.toLp (jetRead K n hn a.val))

def closedGraph (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    Submodule ℝ (GraphSpace K n) :=
  (Submodule.span ℝ (range (graphRead K n hn))).topologicalClosure

end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph

universe u

private theorem endGraphLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (X : Submodule ℝ E) (hX : IsClosed (X : Set E))
    (f : ℕ → Lp E 2 μ) (g : Lp E 2 μ)
    (hf : ∀ n, ∀ᵐ t ∂μ, f n t ∈ X) (hl : Tendsto f atTop (𝓝 g)) :
    ∃ a : ℝ → X, MemLp a 2 μ ∧ ∀ᵐ t ∂μ, (a t).val = g t := by
  classical
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hg : ∀ᵐ t ∂μ, g t ∈ X := by
    filter_upwards [hφ, ae_all_iff.mpr hf] with t ht ht'
    exact hX.mem_of_tendsto ht (Eventually.of_forall fun n => ht' (φ n))
  let a : ℝ → X := fun t => if h : g t ∈ X then ⟨g t,h⟩ else 0
  have he : ∀ᵐ t ∂μ, (a t).val = g t := by
    filter_upwards [hg] with t ht
    simp [a, ht]
  have hm : AEStronglyMeasurable a μ :=
    (hX.isClosedEmbedding_subtypeVal.isEmbedding.aestronglyMeasurable_comp_iff).mp
      ((Lp.memLp g).aestronglyMeasurable.congr (Filter.EventuallyEq.symm he))
  refine ⟨a,(Lp.memLp g).mono hm ?_,he⟩
  filter_upwards [he] with t ht
  change ‖(a t).val‖ ≤ ‖g t‖
  exact le_of_eq (congrArg norm ht)
section Packing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}

private theorem packRows (ι : Type*) [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (ν : Measure ℝ) :
    ∃ T : (ι → Lp (Lp ℝ 2 μ) 2 ν) →L[ℝ] Lp (Lp (EuclideanSpace ℝ ι) 2 μ) 2 ν,
      ∀ f, ∀ᵐ t ∂ν, ∀ᵐ q ∂μ, ∀ i, T f t q i = f i t q := by
  let A := Lp (Lp ℝ 2 μ) 2 ν
  let J (i : ι) := ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single i (1 : ℝ))
  let K (i : ι) := (J i).compLpL 2 μ
  let T (i : ι) := ((K i).compLpL 2 ν).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => A) i)
  refine ⟨∑ i, T i, ?_⟩
  intro f
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => T i f),
    ae_all_iff.mpr (fun i => (K i).coeFn_compLp (f i))] with t ht he
  rw [ht, Finset.sum_apply]
  change ∀ᵐ q ∂μ, ∀ i, (∑ j, (K j).compLp (f j) t) q i = f i t q
  simp_rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => K i (f i t)),
    ae_all_iff.mpr (fun i => (J i).coeFn_compLp (f i t))] with q hq hj
  intro i
  rw [hq, Finset.sum_apply]
  change (∑ j, (J j).compLp (f j t) q) i = _
  simp_rw [hj]
  simp [J, Pi.single_apply]

private theorem packBoth (H V : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure ℝ) :
    ∃ T : (Lp H 2 ν × Lp V 2 ν) →L[ℝ] Lp (WithLp 2 (H × V)) 2 ν,
      ∀ f g, ∀ᵐ t ∂ν, T (f,g) t = WithLp.toLp 2 (f t,g t) := by
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ H V).symm.toContinuousLinearMap
  let A := E.comp (ContinuousLinearMap.inl ℝ H V)
  let B := E.comp (ContinuousLinearMap.inr ℝ H V)
  refine ⟨(A.compLpL 2 ν).coprod (B.compLpL 2 ν), ?_⟩
  intro f g
  change ∀ᵐ t ∂ν, (A.compLp f + B.compLp g) t = E (f t,g t)
  filter_upwards [Lp.coeFn_add (A.compLp f) (B.compLp g),
    A.coeFn_compLp f, B.coeFn_compLp g] with t ht ha hb
  rw [ht,Pi.add_apply,ha,hb]
  change E (f t,0) + E (0,g t) = _
  rw [← map_add]
  simp

private theorem signedPairMem {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Submodule ℝ (WithLp 2 (Lp H 2 μ × Lp V 2 μ)))
    (σ : ℝ) (hσ : σ * σ = 1) (U : Lp H 2 μ) (J : Lp V 2 μ)
    (a : Ω → H) (b : Ω → V)
    (hu : ∀ᵐ q ∂μ, U q = σ • a q) (hj : ∀ᵐ q ∂μ, J q = σ • b q)
    (hs : ∀ (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      WithLp.toLp 2 (ha.toLp a, hb.toLp b) ∈ X) :
    WithLp.toLp 2 (U,J) ∈ X := by
  have hu' : ⇑(σ • U) =ᵐ[μ] a := by
    filter_upwards [Lp.coeFn_smul σ U, hu] with q hq h
    rw [hq,Pi.smul_apply,h,smul_smul,hσ,one_smul]
  have hj' : ⇑(σ • J) =ᵐ[μ] b := by
    filter_upwards [Lp.coeFn_smul σ J, hj] with q hq h
    rw [hq,Pi.smul_apply,h,smul_smul,hσ,one_smul]
  have ha := (memLp_congr_ae hu').mp (Lp.memLp (σ • U))
  have hb := (memLp_congr_ae hj').mp (Lp.memLp (σ • J))
  have ht := hs ha hb
  rw [show ha.toLp a = σ • U from Lp.ext (ha.coeFn_toLp.trans hu'.symm),
      show hb.toLp b = σ • J from Lp.ext (hb.coeFn_toLp.trans hj'.symm)] at ht
  change σ • (WithLp.toLp 2 (U,J) : WithLp 2 (Lp H 2 μ × Lp V 2 μ)) ∈ X at ht
  simpa only [smul_smul,hσ,one_smul] using X.smul_mem σ ht

private theorem graphFromSignedRows {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (X : Submodule ℝ (WithLp 2 (Lp (EuclideanSpace ℝ I) 2 μ × Lp (EuclideanSpace ℝ J) 2 μ)))
    (hX : IsClosed (X : Set (WithLp 2 (Lp (EuclideanSpace ℝ I) 2 μ × Lp (EuclideanSpace ℝ J) 2 μ)))) (σ : ℝ) (hσ : σ * σ = 1)
    (U : ℕ → I → Lp (Lp ℝ 2 μ) 2 ν) (Y : ℕ → J → Lp (Lp ℝ 2 μ) 2 ν)
    (u : I → Lp (Lp ℝ 2 μ) 2 ν) (y : J → Lp (Lp ℝ 2 μ) 2 ν)
    (hu : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hy : ∀ j, Tendsto (fun n => Y n j) atTop (𝓝 (y j)))
    (h : ∀ n, ∀ᵐ t ∂ν, ∃ (a : Ω → EuclideanSpace ℝ I) (b : Ω → EuclideanSpace ℝ J),
      (∀ᵐ q ∂μ, ∀ i, U n i t q = σ * a q i) ∧
      (∀ᵐ q ∂μ, ∀ j, Y n j t q = σ * b q j) ∧
      ∀ (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
        WithLp.toLp 2 (ha.toLp a,hb.toLp b) ∈ X) :
    ∃ A : ℝ → X, MemLp A 2 ν ∧ ∀ᵐ t ∂ν, ∀ᵐ q ∂μ,
      (∀ i, (WithLp.ofLp (A t).val).1 q i = u i t q) ∧
      (∀ j, (WithLp.ofLp (A t).val).2 q j = y j t q) := by
  obtain ⟨P,hP⟩ := packRows I μ ν
  obtain ⟨R,hR⟩ := packRows J μ ν
  obtain ⟨T,hT⟩ := packBoth (Lp (EuclideanSpace ℝ I) 2 μ) (Lp (EuclideanSpace ℝ J) 2 μ) ν
  have hi (n : ℕ) : ∀ᵐ t ∂ν, T (P (U n), R (Y n)) t ∈ X := by
    filter_upwards [h n, hP (U n), hR (Y n), hT (P (U n)) (R (Y n))] with t ht hp hr he
    obtain ⟨a,b,ha,hb,hm⟩ := ht
    rw [he]
    refine signedPairMem X σ hσ _ _ a b ?_ ?_ hm
    · filter_upwards [hp,ha] with q hq hqa
      exact PiLp.ext fun i => (hq i).trans (hqa i)
    · filter_upwards [hr,hb] with q hq hqb
      exact PiLp.ext fun j => (hq j).trans (hqb j)
  have hp : Tendsto (fun n => P (U n)) atTop (𝓝 (P u)) :=
    (P.continuous.tendsto u).comp (tendsto_pi_nhds.mpr hu)
  have hr : Tendsto (fun n => R (Y n)) atTop (𝓝 (R y)) :=
    (R.continuous.tendsto y).comp (tendsto_pi_nhds.mpr hy)
  obtain ⟨A,hA,hAE⟩ := endGraphLift X hX _ (T (P u,R y)) hi
    ((T.continuous.tendsto _).comp (hp.prodMk_nhds hr))
  refine ⟨A,hA,?_⟩
  filter_upwards [hAE,hT (P u) (R y),hP u,hR y] with t ht he hp' hr'
  rw [ht,he]
  filter_upwards [hp',hr'] with q hq hq' using ⟨hq,hq'⟩

end Packing

private theorem lift_actual_uncut_sample_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let Kb := ASDGeometry.endKnot (K := K) side
    let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS.metric.1)
    let μ := endBaseVolume K ν side
    let z := fun p : ℝ × EndBase K side => c (endTimeCylinder K side p)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (β : ℕ → (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ n, SmoothTensor ℝ (fun q => (β n q).toContinuousMultilinearMap)) →
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        (∀ n, ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β n q = 0) →
        (∀ n, HasActualAxisLift S (β n)) →
        ∀ (U : ℕ → Fin 3 → AxialSlice μ) (Y : ℕ → Fin 3 × Fin 3 → AxialSlice μ)
          (u : Fin 3 → AxialSlice μ) (y : Fin 3 × Fin 3 → AxialSlice μ),
          (∀ n i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            U n i t q = β n (z (t,q)).val ![frame (z (t,q)) 0,frame (z (t,q)) i.succ]) →
          (∀ n ij, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            Y n ij t q = jetAt ℝ g D (fun w => (β n w).toContinuousMultilinearMap)
              1 (z (t,q)).val ![frame (z (t,q)) ij.1.succ,frame (z (t,q)) 0,
                frame (z (t,q)) ij.2.succ]) →
          (∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i))) →
          (∀ ij, Tendsto (fun n => Y n ij) atTop (𝓝 (y ij))) →
          ∃ a : ℝ → closedGraph Kb ν hn, MemLp a 2 Axial ∧ ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            (∀ i, (WithLp.ofLp (a t).val).1 q i = u i t q) ∧
            (∀ ij, (WithLp.ofLp (a t).val).2 q ij = y ij t q) := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D Kb hn μ z frame hFrame β hSmooth hStar hSupp hAxis U Y u y hU hY hu hy
  let X := closedGraph Kb ν hn
  let σ := ASDGeometry.endTimeSign side
  have hσ : σ * σ = 1 := by cases side <;> norm_num [σ, ASDGeometry.endTimeSign]
  have hX : IsClosed (X : Set (GraphSpace Kb ν)) := by
    change IsClosed (((Submodule.span ℝ (range (graphRead Kb ν hn))).topologicalClosure :
      Submodule ℝ (GraphSpace Kb ν)) : Set (GraphSpace Kb ν))
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  obtain ⟨_,_,_,_,_,_,_,_,_,hSlices⟩ :=
    the_same_bounded_physical_slices_have_their_actual_closed_graph_gap Kb ν hS.metric.1 hn
  apply graphFromSignedRows X hX σ hσ U Y u y hu hy
  intro n
  obtain ⟨a,B,_,ha,hRows⟩ :=
    the_same_original_supported_sample_has_bounded_actual_spatial_value_and_every_signed_jet
      S hS side c frame hFrame (β n) (hSmooth n) (hStar n) (hSupp n) (hAxis n)
  have hUAll := ae_all_iff.mpr (hU n)
  have hYAll := ae_all_iff.mpr (hY n)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1 : ℝ))),
    hUAll,hYAll] with t ht hUt hYt
  let τ : Completion.PositiveTime := ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩
  refine ⟨valueRead Kb ν (a τ), jetRead Kb ν hn (a τ), ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hUt] with q hq
    exact fun i => (hq i).trans ((hRows t ht q).2.1 i)
  · filter_upwards [ae_all_iff.mpr hYt] with q hq
    exact fun ij => (hq ij).trans ((hRows t ht q).2.2 ij.1 ij.2)
  · intro h₀ h₁
    obtain ⟨b,_,heq,_,_,_,_,_,_⟩ :=
      hSlices (a τ) (ha τ) h₀ h₁ ⟨B,fun q => (hRows t ht q).1⟩
    have hm : b.val ∈ X := b.property
    exact heq ▸ hm
/-- Preserve the original selected graph, bounded end tests and their mode
    exclusion, and put the same uncut limiting values and all nine spatial
    jets into the actual three-dimensional closed graph over axial time. -/
theorem the_same_selected_scalar_kernel_has_its_actual_closed_spatial_graph_on_uncut_ends :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions),
          let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ));
          let spaceVol := endBaseVolume K ν;
          let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol;
          ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
            (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
              Fin 4 → TangentSpace (𝓡 4) q.val)
            (P₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (P₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (L₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Slice side)
            (L₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Slice side),
            let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
            let endRead := fun side x => (z side x).val;
            (∀ side, ActualUncutEndRead S side (c side)) ∧
            (∀ side, MeasurePreserving (endRead side) (timeVol.prod (spaceVol side))
              (μ.restrict (nativeEndRegion G side))) ∧
            (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              ∀ (T : ℝ) (N₀ : Set (Completion.Ambient disk)), IsOpen N₀ →
                Completion.surfaceMap disk s ∈ N₀ → N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set (Completion.Ambient disk), IsOpen W₀ ∧
                    Completion.surfaceMap disk s ∈ W₀ ∧ W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set (Completion.Ambient disk))
                      (χ : Completion.Ambient disk → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X),
                          (∀ n, (y n).val = graph (β n) ∧ (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                          let ys := fun (cut : Bool) n => if cut then Cut (y n) else y n;
                          let xs := fun (cut : Bool) => if cut then Cut x else x;
                          let βs := fun (cut : Bool) n => if cut then γ n else β n;
                          (∀ (cut side : Bool) (i k : Fin 4),
                            Tendsto (fun n => L₀ side i k (Z (ys cut n))) atTop
                              (𝓝 (L₀ side i k (Z (xs cut))))) ∧
                          (∀ (cut side : Bool) (i k l : Fin 4),
                            Tendsto (fun n => L₁ side i k l (A (ys cut n))) atTop
                              (𝓝 (L₁ side i k l (A (xs cut))))) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₀ side i k (Z (ys cut n)) t yb =
                                (βs cut n).val (endRead side (t,yb))
                                  ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k]) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₁ side i k l (A (ys cut n)) t yb =
                                CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                  (endRead side (t,yb))
                                    ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                      frame side (z side (t,yb)) l]) ∧
                              let Cδ := fun (side : Bool) (v : X) (i : Fin 4) =>
                                -(∑ j : Fin 4, L₁ side j j i (A v));
                              let Y := fun (side : Bool) (v : X) (j i : Fin 3) =>
                                L₁ side j.succ 0 i.succ (A v);
                              let curl := fun (side : Bool) (v : X) =>
                                (![Y side v 1 2 - Y side v 2 1, Y side v 2 0 - Y side v 0 2,
                                  Y side v 0 1 - Y side v 1 0] : Fin 3 → Slice side);
                              let div := fun (side : Bool) (v : X) => -(∑ i : Fin 3, Y side v i i);
                              let defect := fun (side : Bool) (v : X) (i : Fin 3) =>
                                L₁ side 0 0 i.succ (A v) - curl side v i;
                          (∀ (cut side : Bool) (i : Fin 4),
                            ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
                          (∀ (cut side : Bool),
                            Cδ side (xs cut) 0 = -div side (xs cut) ∧
                            ∀ i : Fin 3, Cδ side (xs cut) i.succ = -defect side (xs cut) i) ∧
                          (∀ side : Bool, div side x = 0 ∧ ∀ i : Fin 3, defect side x i = 0) ∧
                          (∀ (cut side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (xs cut)))
                              (L₁ side 0 0 i.succ (A (xs cut)))) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z x)) (curl side x i)) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (Cut x)))
                              (curl side (Cut x) i - Cδ side (Cut x) i.succ)) ∧
                          let axialRhs := fun (cut side : Bool) (v : X) (i : Fin 3) =>
                            if cut then curl side v i - Cδ side v i.succ else curl side v i;
                          (∀ (cut side : Bool) (b : Fin 3 → Lp ℝ 2 (spaceVol side)),
                            ((∀ᵐ t ∂timeVol,
                                (∑ i, inner ℝ (axialRhs cut side (xs cut) i t) (b i)) = 0) ∨
                              (∀ n, ∀ᵐ t ∂timeVol,
                                (∑ i, inner ℝ (axialRhs cut side (ys cut n) i t) (b i)) = 0)) →
                            ∀ᵐ t ∂timeVol,
                              (∑ i, inner ℝ (L₀ side 0 i.succ (Z (xs cut)) t) (b i)) = 0) ∧
                          ∀ (side : Bool),
                            let Kb := ASDGeometry.endKnot (K := K) side;
                            let hn : (ν : ℝ) ≠ 0 := (by exact_mod_cast (Nat.ne_of_gt hG.metric.1));
                            let IsBoundedClosed := fun (b : (q : EndBase K side) →
                                TangentSpace (𝓡 3) q →L[ℝ] ℝ) =>
                              CovariantSobolev.SmoothTensor ℝ (fun q =>
                                ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (b q)) ∧
                              MemLp (readValue Kb ν b) 2 (spaceVol side) ∧
                              MemLp (readCurl Kb ν hn b) 2 (spaceVol side) ∧
                              (∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖readValue Kb ν b q‖ ≤ B) ∧
                              (∀ q, readCurl Kb ν hn b q = 0);
                            let boundedMode : Set (Fin 3 → Lp ℝ 2 (spaceVol side)) :=
                              {a | ∃ b, IsBoundedClosed b ∧
                                ∀ i, ∀ᵐ q ∂(spaceVol side), a i q = readValue Kb ν b q i};
                            (∀ (b : (q : EndBase K side) → TangentSpace (𝓡 3) q →L[ℝ] ℝ),
                              CovariantSobolev.SmoothTensor ℝ (fun q =>
                                ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (b q)) →
                              (∀ i : Fin 3, HasCompactSupport (fun q => readValue Kb ν b q i)) →
                              ∃ b₀ b₁ : Fin 3 → Lp ℝ 2 (spaceVol side),
                                (∀ i, ∀ᵐ q ∂(spaceVol side), b₀ i q = readValue Kb ν b q i) ∧
                                (∀ i, ∀ᵐ q ∂(spaceVol side), b₁ i q = readCurl Kb ν hn b q i) ∧
                                (∀ n, ∀ᵐ t ∂timeVol,
                                  (∑ i, inner ℝ (curl side (y n) i t) (b₀ i)) =
                                  (∑ i, inner ℝ (L₀ side 0 i.succ (Z (y n)) t) (b₁ i))) ∧
                                (∀ᵐ t ∂timeVol,
                                  (∑ i, inner ℝ (curl side x i t) (b₀ i)) =
                                  (∑ i, inner ℝ (L₀ side 0 i.succ (Z x) t) (b₁ i))) ∧
                                ((∀ q, readCurl Kb ν hn b q = 0) →
                                  ∀ᵐ t ∂timeVol, (∑ i, inner ℝ (L₀ side 0 i.succ (Z x) t) (b₀ i)) = 0)) ∧
                            (∀ (b : (q : EndBase K side) → TangentSpace (𝓡 3) q →L[ℝ] ℝ),
                              CovariantSobolev.SmoothTensor ℝ (fun q =>
                                ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (b q)) →
                              MemLp (readValue Kb ν b) 2 (spaceVol side) →
                              MemLp (readCurl Kb ν hn b) 2 (spaceVol side) →
                              ∀ B : ℝ, 0 ≤ B → (∀ q, ‖readValue Kb ν b q‖ ≤ B) →
                              ∃ b₀ b₁ : Fin 3 → Lp ℝ 2 (spaceVol side),
                                (∀ i, ∀ᵐ q ∂(spaceVol side), b₀ i q = readValue Kb ν b q i) ∧
                                (∀ i, ∀ᵐ q ∂(spaceVol side), b₁ i q = readCurl Kb ν hn b q i) ∧
                                (∀ n, ∀ᵐ t ∂timeVol,
                                  (∑ i, inner ℝ (curl side (y n) i t) (b₀ i)) =
                                  (∑ i, inner ℝ (L₀ side 0 i.succ (Z (y n)) t) (b₁ i))) ∧
                                (∀ᵐ t ∂timeVol,
                                  (∑ i, inner ℝ (curl side x i t) (b₀ i)) =
                                  (∑ i, inner ℝ (L₀ side 0 i.succ (Z x) t) (b₁ i))) ∧
                                ((∀ q, readCurl Kb ν hn b q = 0) →
                                  ∀ᵐ t ∂timeVol, (∑ i, inner ℝ (L₀ side 0 i.succ (Z x) t) (b₀ i)) = 0)) ∧
                            (∀ a ∈ (Submodule.span ℝ boundedMode).topologicalClosure,
                              ∀ᵐ t ∂timeVol, (∑ i, inner ℝ (L₀ side 0 i.succ (Z x) t) (a i)) = 0) ∧
                            ∃ b : ℝ → closedGraph Kb ν hn, MemLp b 2 timeVol ∧
                              ∀ᵐ t ∂timeVol, ∀ᵐ q ∂(spaceVol side),
                                (∀ i : Fin 3, (WithLp.ofLp (b t).val).1 q i =
                                  L₀ side 0 i.succ (Z x) t q) ∧
                                (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (b t).val).2 q ij =
                                  Y side x ij.1 ij.2 t q) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z hFrames
  obtain ⟨star,Jnative,δ,d,hGlobal⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualBoundedEndCurlTests.the_same_selected_scalar_kernel_uses_its_actual_bounded_end_curl_tests S hFrames
  refine ⟨star,Jnative,δ,d,?_⟩
  obtain ⟨hJnative,hδ,hKernel,endData⟩ := hGlobal
  refine ⟨hJnative,hδ,hKernel,?_⟩
  intro hG timeVol spaceVol Slice
  obtain ⟨c,frame,P₀,P₁,L₀,L₁,hEnds⟩ := endData hG
  refine ⟨c,frame,P₀,P₁,L₀,L₁,?_⟩
  intro z endRead
  obtain ⟨hActual,hMP,hFrame,hL₀,hL₁,makeLocal⟩ := hEnds
  refine ⟨hActual,hMP,hFrame,hL₀,hL₁,?_⟩
  intro s C U coverMap T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀,hW₀,hsW₀,hWSub,hCutData⟩ := makeLocal s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀,hW₀,hsW₀,hWSub,?_⟩
  obtain ⟨O,Q,χ,Cut,hCutRows⟩ := hCutData
  refine ⟨O,Q,χ,Cut,?_⟩
  intro L
  obtain ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,hxData⟩ := hCutRows
  refine ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,?_⟩
  intro x hx
  obtain ⟨hPhys,hSequences⟩ := hxData x hx
  refine ⟨hPhys,?_⟩
  obtain ⟨β,γ,y,hApprox⟩ := hSequences
  refine ⟨β,γ,y,?_⟩
  obtain ⟨hSeq,hy,hdy,hdc,hEndRows⟩ := hApprox
  refine ⟨hSeq,hy,hdy,hdc,?_⟩
  intro ys xs βs
  obtain ⟨hZlimit,hAlimit,hBread,hJread,hEndLaw⟩ := hEndRows
  refine ⟨hZlimit,hAlimit,hBread,hJread,?_⟩
  intro Cδ Y curl div defect
  obtain ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut,hEndRemain⟩ := hEndLaw
  refine ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut,?_⟩
  intro axialRhs
  obtain ⟨hMode,hCompact⟩ := hEndRemain
  refine ⟨hMode,?_⟩
  intro side Kb hn IsBoundedClosed boundedMode
  obtain ⟨hCompactSide,hBoundedSide,hClosedModes⟩ := hCompact side
  refine ⟨hCompactSide,hBoundedSide,hClosedModes,?_⟩
  let U₀ (n : ℕ) (i : Fin 3) := L₀ side 0 i.succ (Z (y n))
  let J (n : ℕ) (ij : Fin 3 × Fin 3) := Y side (y n) ij.1 ij.2
  let u (i : Fin 3) := L₀ side 0 i.succ (Z x)
  let j (ij : Fin 3 × Fin 3) := Y side x ij.1 ij.2
  refine lift_actual_uncut_sample_graph S hG side (c side) (frame side) (hFrame side)
    (fun n => (β n).val) (fun n => (β n).property.2.1) (fun n => (β n).property.1)
    (fun n => (β n).property.2.2.1) (fun n => (β n).property.2.2.2.1)
    U₀ J u j ?_ ?_ ?_ ?_
  · exact fun n i => hBread false n side 0 i.succ
  · exact fun n ij => hJread false n side ij.1.succ 0 ij.2.succ
  · exact fun i => hZlimit false side 0 i.succ
  · exact fun ij => hAlimit false side ij.1.succ 0 ij.2.succ

end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph
