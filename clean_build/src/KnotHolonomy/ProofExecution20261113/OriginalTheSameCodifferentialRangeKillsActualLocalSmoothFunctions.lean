import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe
import KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open private plateau from KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCodifferentialRangeKillsActualLocalSmoothFunctions

universe u

section Window

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- We only shrink the given ball. In particular its closed inverse image
   in the chart is the very compact set supplied by the range theorem. -/
private def window (p : P) (r : ℝ) : Set P :=
  let c := extChartAt (𝓡 4) p
  c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)

private theorem window_open (p : P) (r : ℝ) :
    IsOpen (window p r) :=
  (continuousOn_extChartAt (I := 𝓡 4) p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball

private theorem center_mem_window (p : P) {r : ℝ} (hr : 0 < r) :
    p ∈ window p r :=
  ⟨mem_extChartAt_source p, Metric.mem_ball_self (half_pos hr)⟩

private theorem window_subset (p : P) {r : ℝ} (hr : 0 < r) :
    let c := extChartAt (𝓡 4) p
    window p r ⊆ c.symm '' Metric.closedBall (c p) r := by
  intro c q hq
  have hdist : dist (c q) (c p) < r / 2 := Metric.mem_ball.mp hq.2
  exact ⟨c q, Metric.mem_closedBall.mpr (hdist.le.trans (half_le_self hr.le)),
    c.left_inv hq.1⟩

/- Support is the ordinary nonzero locus in the hypothesis. Its closure
   still lies in the source because the compact set is closed in P. -/
private theorem window_closure [T2Space P] (p : P) {r : ℝ} (hr : 0 < r) :
    let c := extChartAt (𝓡 4) p
    let C := c.symm '' Metric.closedBall (c p) r
    IsCompact C → C ⊆ c.source →
    IsCompact (closure (window p r)) ∧ closure (window p r) ⊆ c.source := by
  intro c C hC hsource
  have h : closure (window p r) ⊆ C :=
    closure_minimal (window_subset p hr) hC.isClosed
  exact ⟨hC.of_isClosed_subset isClosed_closure h, h.trans hsource⟩

private theorem off_window_derivative (p : P) (r : ℝ) (s : P → ℝ)
    (hs : Function.support s ⊆ window p r)
    (hsource : closure (window p r) ⊆ (extChartAt (𝓡 4) p).source)
    (q : P) (hq : q ∉ (extChartAt (𝓡 4) p).source) :
    mvfderiv (𝓡 4) s q = 0 := by
  have hout : q ∈ (closure (window p r))ᶜ := fun h => hq (hsource h)
  have hzero : s =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with x hx
    by_contra hn
    exact hx (subset_closure (hs hn))
  rw [KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
    (𝓡 4) hzero, mvfderiv_const]

end Window

section Extension

/- Smoothness is local on the full target. We make no assertion about
   the inverse chart function at points outside its target. -/
private theorem cutoff_extension
    (K T : Set (Model 4)) (hK : IsClosed K) (hT : IsOpen T) (hKT : K ⊆ T)
    (ξ f : Model 4 → ℝ) (hξ : ContDiff ℝ ∞ ξ) (ht : tsupport ξ ⊆ K)
    (hf : ContDiffOn ℝ ∞ f T) :
    ContDiff ℝ ∞ (fun w => ξ w * f w) ∧
    tsupport (fun w => ξ w * f w) ⊆ K := by
  have hs : tsupport (fun w => ξ w * f w) ⊆ K :=
    (tsupport_mul_subset_left (f := ξ) (g := f)).trans ht
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hs⟩
  intro w
  by_cases hw : w ∈ K
  · have hn : T ∈ 𝓝 w := hT.mem_nhds (hKT hw)
    exact hξ.contDiffAt.mul (hf.contDiffAt hn)
  · have hzero : (fun v => ξ v * f v) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hw] with v hv
      by_contra hne
      exact hv (hs (subset_closure hne))
    exact contDiffAt_const.congr_of_eventuallyEq hzero

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

private theorem read_extension
    (p : P) (r : ℝ) (s : P → ℝ) (hs : Function.support s ⊆ window p r)
    (ξ : Model 4 → ℝ)
    (hone : ∀ w ∈ Metric.closedBall (extChartAt (𝓡 4) p p) (r / 2),
      ∀ᶠ v in 𝓝 w, ξ v = 1) :
    let c := extChartAt (𝓡 4) p
    EqOn s ((fun w => ξ w * (s ∘ c.symm) w) ∘ c) c.source := by
  intro c q hq
  change s q = ξ (c q) * s (c.symm (c q))
  rw [c.left_inv hq]
  by_cases h : s q = 0
  · rw [h, mul_zero]
  · have hb : c q ∈ Metric.ball (c p) (r / 2) := (hs h).2
    have hξ : ξ (c q) = 1 :=
      (hone (c q) (Metric.ball_subset_closedBall hb)).self_of_nhds
    rw [hξ, one_mul]

variable [IsManifold (𝓡 4) ∞ P]

private theorem make_extension
    (p : P) {r : ℝ} (hr : 0 < r)
    (s : P → ℝ) (hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s)
    (hsupp : Function.support s ⊆ window p r) :
    let c := extChartAt (𝓡 4) p
    let K := Metric.closedBall (c p) r
    K ⊆ c.target →
    ∃ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ K ∧ EqOn s (ψ ∘ c) c.source := by
  intro c K hK
  obtain ⟨ξ, hξ, _, ht, hone⟩ := plateau (c p) r hr
  have hf : ContDiffOn ℝ ∞ (s ∘ c.symm) c.target :=
    (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) p)).contDiffOn
  let ψ := fun w => ξ w * (s ∘ c.symm) w
  obtain ⟨hψ, hsub⟩ := cutoff_extension K c.target Metric.isClosed_closedBall
    (isOpen_extChartAt_target p) hK ξ (s ∘ c.symm) hξ ht.subset hf
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall (c p) r).of_isClosed_subset isClosed_closure hsub
  exact ⟨ψ, hψ, hc, hsub, read_extension p r s hsupp ξ hone⟩

/- Differentiate the equality on the open source in the forward chart
   direction. Thus the derivative of c acts on the original tangent vector,
   exactly as in the input to the Euclidean probe theorem. -/
private theorem chain_on_source
    (p : P) (s : P → ℝ) (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    let c := extChartAt (𝓡 4) p
    EqOn s (ψ ∘ c) c.source →
    ∀ q ∈ c.source, ∀ v : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) s q v =
        fderiv ℝ ψ (c q) (mfderiv (𝓡 4) (𝓡 4) c q v) := by
  intro c he q hq v
  have hg : s =ᶠ[𝓝 q] ψ ∘ c := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds hq] with x hx
    exact he hx
  have hchart : q ∈ (chartAt (Model 4) p).source := by
    rw [← extChartAt_source (𝓡 4)]
    exact hq
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) c q :=
    mdifferentiableAt_extChartAt hchart
  have hp : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ψ (c q) :=
    (hψ.contMDiff (c q)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply q hp hd v
  rw [mvfderiv_eq_fderiv] at hchain
  rw [KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
    (𝓡 4) hg]
  exact hchain

private theorem physical_reading
    (p : P) (r : ℝ) (s : P → ℝ)
    (hs : Function.support s ⊆ window p r)
    (hsource : closure (window p r) ⊆ (extChartAt (𝓡 4) p).source)
    (e : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (ψ : Model 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    let c := extChartAt (𝓡 4) p
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q
    EqOn s (ψ ∘ c) c.source →
    (fun q : P => if q ∈ c.source then
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) :
        EuclideanSpace ℝ (Fin 4)) else 0) =
    (fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
      mvfderiv (𝓡 4) s q (e q i)) : EuclideanSpace ℝ (Fin 4))) := by
  intro c j he
  funext q
  split_ifs with hq
  · apply PiLp.ext
    intro i
    exact (chain_on_source p s ψ hψ he q hq (e q i)).symm
  · have hz := off_window_derivative p r s hs hsource q hq
    apply PiLp.ext
    intro i
    change (0 : ℝ) = mvfderiv (𝓡 4) s q (e q i)
    exact (congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] ℝ => L (e q i)) hz).symm

end Extension

theorem the_same_codifferential_range_kills_actual_local_smooth_functions :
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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
    ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s → Function.support s ⊆ U →
      let d := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) s q (e q i)) : V₁);
      ∀ δ' : X →L[ℝ] H₁,
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
        ∀ y ∈ range δ', Integrable (fun q => ⟪d q, y q⟫_ℝ) μ ∧
          (∫ q, ⟪d q, y q⟫_ℝ ∂μ) = 0 := by
  intro K₀ disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A hS hFrames
  obtain ⟨_, _, hlocal⟩ :=
    OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe.the_physical_codifferential_range_annihilates_every_local_scalar_probe
      S hS hFrames
  intro p
  let c := extChartAt (𝓡 4) p
  obtain ⟨r, hr, hK, hC, hsource, _, htest⟩ :=
    hlocal p (c p) (mem_extChartAt_target p)
  obtain ⟨hc, hsub⟩ := window_closure p hr hC hsource
  refine ⟨window p r, window_open p r, center_mem_window p hr, hc, ?_⟩
  intro s hs hsupp d δ' hδ' y hy
  obtain ⟨ψ, hψ, hcompact, ht, he⟩ := make_extension p hr s hs hsupp hK
  have hread := physical_reading p r s hsupp hsub e ψ hψ he
  have hpair := ((htest ψ hψ hcompact ht).2 δ' hδ').2 y hy
  rw [← show _ = d from hread]
  exact hpair

private theorem checkedExpected :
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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
    ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s → Function.support s ⊆ U →
      let d := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) s q (e q i)) : V₁);
      ∀ δ' : X →L[ℝ] H₁,
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
        ∀ y ∈ range δ', Integrable (fun q => ⟪d q, y q⟫_ℝ) μ ∧
          (∫ q, ⟪d q, y q⟫_ℝ ∂μ) = 0 := the_same_codifferential_range_kills_actual_local_smooth_functions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCodifferentialRangeKillsActualLocalSmoothFunctions
