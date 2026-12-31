import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakEndJetsHaveTheirActualWeightedTests
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let bdim := ASDWeightedGauge.endCoefficientDimension;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let Word := fun k : ℕ => Fin k → Fin 4;
  let rankEq : ∀ k : ℕ, CovariantSobolev.tensorRank 0 k = k := fun k =>
    Nat.rec (motive := fun n => CovariantSobolev.tensorRank 0 n = n) rfl
      (fun n ih => congrArg Nat.succ ih) k;
  let empty : Word 0 := fun j => Fin.elim0 j;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  S.GeometryConditions →
  ∀ (a : M) (r : ℝ), 0 < r →
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Z => c a + z;
    let D := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a;
    let q := fun z : Z => c.symm (coord z);
    let B := Metric.ball (0 : Z) r;
    let K := Metric.closedBall (0 : Z) r;
    K ⊆ D →
    ∀ ρ : Z → ℝ, Measurable ρ → ContDiffOn ℝ ∞ ρ D →
      (∀ z ∈ D, 0 < ρ z ∧ ρ z = PhysicalChartL2Comparison.chartDensity G g a (coord z)) →
    let phys := ((volume : Measure Z).restrict B).withDensity (fun z => ENNReal.ofReal (ρ z));
    ∀ C : Fin 4 → Z → X →L[ℝ] X,
      (∀ i z (x : X), C i z x = ∑ out : Fin bdim, (∑ j : Fin bdim,
        CovariantWeakSobolev.connectionCoefficient X DE.val b a i out j (coord z) *
          b.repr x j) • b out) →
    let Γ := fun (z : Z) (i j l : Fin 4) => CovariantSobolev.christoffel g a (coord z) l i j;
    let read := fun (k : ℕ) (T : Tensor k) (w : Word k) (z : Z) =>
      (trivializationAt X Y a).continuousLinearMapAt ℝ (q z)
        (T (q z) (fun j => KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a (coord z) (w j)));
    let correction := fun (k : ℕ) (i : Fin 4) (w : Word k) (u : Word k → X) (z : Z) =>
      C i z (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • u (Function.update w l j);
    ∀ (u : Gauge) (jets : J) (T : ASDWeightedGauge.WeakJets E m),
      ASDWeightedGauge.WeakJetRealization E H g μ A DE m u jets T →
    let value := fun z : Z => (trivializationAt X Y a).continuousLinearMapAt ℝ (q z)
      (show Y (q z) from (u.map (q z)).toContinuousLinearMap);
    ∃ VJ : ∀ k : ℕ, Word k → Lp X 2 phys,
      ContinuousOn value D ∧ ((fun z : Z => VJ 0 empty z) =ᵐ[phys] value) ∧
      (∀ (k : ℕ) (hk : k ≤ m) (w : Word k),
        let Tₖ := T ⟨k, Nat.lt_succ_of_le hk⟩;
        MemLp (read (CovariantSobolev.tensorRank 0 k) Tₖ (fun j => w (Fin.cast (rankEq k) j))) 2 phys ∧
        ((fun z : Z => VJ k w z) =ᵐ[phys]
          read (CovariantSobolev.tensorRank 0 k) Tₖ (fun j => w (Fin.cast (rankEq k) j)))) ∧
      ∀ k, k < m → ∀ (i : Fin 4) (w : Word k) (v : Z → X),
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
        let δρ := fun z => fderiv ℝ v z (d i) + (fderiv ℝ ρ z (d i) / ρ z) • v z;
        (∫ z : Z, inner ℝ (VJ (k+1) (Fin.cons i w) z) (v z) ∂phys) =
          -(∫ z : Z, inner ℝ (VJ k w z) (δρ z) ∂phys) +
          (∫ z : Z, inner ℝ (correction k i w (fun j => VJ k j z) z) (v z) ∂phys)

private abbrev Coord := Model 4
private abbrev EndX := ASDWeightedGauge.EndModel
private abbrev Index (r k : ℕ) := (Fin k → Fin 4) × Fin r
private abbrev Array (r k : ℕ) := EuclideanSpace ℝ (Index r k)
private abbrev Word (k : ℕ) := Fin k → Fin 4

open private bounded_density from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
open private slotRead slotRead_value translated_coefficient_memLp translation_fderiv
  translated_unit_select tensor_rank_transport_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
open private reading_of_rank_cast coordinate_of_basis_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets
open private integrable_inner_fields from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

private theorem reconstruct_partial
    {F : Type*} [AddCommGroup F] [Module ℝ F] {r k : ℕ}
    (b : Module.Basis (Fin r) ℝ F) (c : Fin r → Fin r → ℝ) (Γ : Fin 4 → Fin 4 → ℝ)
    (w : Word k) (prior : Word k → Fin r → ℝ) (next : Fin r → ℝ) :
    (∑ out : Fin r, (next out - (∑ j : Fin r, c out j * prior w j) +
      ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j * prior (Function.update w l j) out) • b out) =
      (∑ out, next out • b out) -
        ((∑ out : Fin r, (∑ j : Fin r, c out j * prior w j) • b out) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j • (∑ out, prior (Function.update w l j) out • b out)) := by
  classical
  have hswap : (∑ out : Fin r, (∑ l : Fin k, ∑ j : Fin 4,
        Γ (w l) j * prior (Function.update w l j) out) • b out) =
      ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j • (∑ out : Fin r, prior (Function.update w l j) out • b out) := by
    simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    exact Finset.sum_comm
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap]
  abel

private theorem restore_covariant_test {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Coord} {x y c t v dv : Coord → F}
    (hx : MemLp x 2 μ) (hv : MemLp v 2 μ)
    (hy : Integrable (fun z => inner ℝ (y z) (v z)) μ)
    (hEq : y =ᵐ[μ] fun z => x z - c z)
    (hWeak : (∫ z, inner ℝ (y z) (v z) ∂μ) =
        -(∫ z, inner ℝ (t z) (dv z) ∂μ)) :
    (∫ z, inner ℝ (x z) (v z) ∂μ) =
      -(∫ z, inner ℝ (t z) (dv z) ∂μ) + ∫ z, inner ℝ (c z) (v z) ∂μ := by
  have hIntX := integrable_inner_fields hx hv
  have hCEq : (fun z => inner ℝ (c z) (v z)) =ᵐ[μ]
      fun z => inner ℝ (x z) (v z) - inner ℝ (y z) (v z) := by
    filter_upwards [hEq] with z hz
    rw [hz, inner_sub_left, sub_sub_cancel]
  have hIntC : Integrable (fun z => inner ℝ (c z) (v z)) μ :=
    (hIntX.sub hy).congr hCEq.symm
  have hSum : (fun z => inner ℝ (x z) (v z)) =ᵐ[μ] fun z =>
      inner ℝ (y z) (v z) + inner ℝ (c z) (v z) := by
    filter_upwards [hEq] with z hz
    rw [hz, inner_sub_left, sub_add_cancel]
  rw [integral_congr_ae hSum, integral_add hy hIntC, hWeak]

private theorem continuous_actual_gauge_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (a : ASDWeightedGauge.ContinuousGauge E) :
    Continuous (fun q : ASDGeometry.Complement G =>
      (⟨q, (a.map q).toContinuousLinearMap⟩ :
        TotalSpace EndX (ASDWeightedGauge.EndFiber E))) := by
  let P := ASDGeometry.Complement G
  let FS := TotalSpace EndX (ASDWeightedGauge.EndFiber E)
  let OS := ASDWeightedGauge.OriginalTotal E
  change @Continuous _ _ _ (TopologicalSpace.induced
    (fun p : FS => (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd _ p.snd⟩ :
      TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E))) _) _
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro q
  let e := trivializationAt SU2Model E.Fiber q
  have hq := FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q
  let U (p : P) : SU2Model →L[ℂ] SU2Model :=
    ContinuousLinearMap.inCoordinates SU2Model E.Fiber SU2Model E.Fiber q p q p
      (a.map p).toContinuousLinearMap
  change ContinuousAt (fun p : P => (⟨p,(a.map p).toContinuousLinearMap⟩ :
    TotalSpace (SU2Model →L[ℂ] SU2Model) (fun p => E.Fiber p →L[ℂ] E.Fiber p))) q
  apply (continuousAt_hom_bundle (RingHom.id ℂ) _).mpr
  refine ⟨continuousAt_id, ?_⟩
  change ContinuousAt U q
  let d := Module.finrank ℂ SU2Model
  let b : SU2Model ≃L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ (n := d)).symm
  let R := (b.arrowCongr (1 : SU2Model ≃L[ℂ] SU2Model)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have hR (i : Fin d) : ContinuousAt (fun p => R (U p) i) q := by
    let v := b.symm (Pi.single i 1)
    let σ (p : P) : OS := ⟨p,e.symm p v⟩
    let g (z : OS) : OS := ⟨z.proj,a.map z.proj z.snd⟩
    have hσ : ContinuousAt σ q := by
      apply (e.continuousAt_symm_prodMk_left (v := v) hq).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
      exact e.mk_symm hp v
    have hsource : g (σ q) ∈ e.source := e.mem_source.mpr hq
    have hgσ : ContinuousAt (g ∘ σ) q :=
      (a.continuous.continuousAt (x := σ q)).comp hσ
    have he : ContinuousAt (fun z : OS => e z) (g (σ q)) := e.continuousAt hsource
    have hc : ContinuousAt (fun p => (e (g (σ p))).2) q :=
      (ContinuousAt.comp (f := g ∘ σ) (x := q) he hgσ).snd
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
    have hRide : R (U p) i = U p v := by
      change (b.arrowCongr (1 : SU2Model ≃L[ℂ] SU2Model)) (U p) (Pi.single i 1) = U p v
      rfl
    rw [hRide]
    change ((e.continuousLinearMapAt ℂ p) ((a.map p) (e.symmL ℂ p v))) =
      (e (⟨p,(a.map p) (e.symm p v)⟩ : OS)).2
    rw [e.symmL_apply (R := ℂ) hp, e.continuousLinearMapAt_apply_of_mem (R := ℂ) hp]
  have harray := continuousAt_pi.mpr hR
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    R.symm.continuous.continuousAt.comp harray

set_option maxHeartbeats 8000000 in
theorem the_same_actual_regular_weak_end_slots_satisfy_their_original_density_tests :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : MeasurableSpace M := borel M
  intro Z g μ A DE m b bdim Tensor Word rankEq empty d Gauge J hGeom a r hr c coord D q B Q
    hQD ρ hρmeas hρ hρValue phys C hC Γ read correction u jets T hT value
  let nativeDomain := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a
  let x₀ : Z := c a
  have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
  have hNativeOpen : IsOpen nativeDomain := EndTensorChartWeakGreen.chartDomain_isOpen E H a
  have hDOpen : IsOpen D := hNativeOpen.preimage hCoordSmooth.continuous
  have hB : IsOpen B := Metric.isOpen_ball
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hBQ : B ⊆ Q := Metric.ball_subset_closedBall
  have hClose : closure B ⊆ Q := closure_minimal hBQ Metric.isClosed_closedBall
  have hCompact : IsCompact (closure B) := hQ.of_isClosed_subset isClosed_closure hClose
  let ea := (Homeomorph.addLeft x₀).toOpenPartialHomeomorph
  let e := ea.restrOpen D hDOpen
  have hESource : e.source = D := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    simp [ea]
  have hE : (e : Z → Z) = coord := rfl
  have hEDiff : ContDiffOn ℝ ∞ (fun z : Z => e z) e.source := by
    rw [hE]
    exact hCoordSmooth.contDiffOn
  have hESymm : ContDiffOn ℝ ∞ (fun z : Z => e.symm z) e.target := by
    change ContDiffOn ℝ ∞ (fun z : Z => -x₀ + z) e.target
    exact (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun z : Z => -x₀ + z)).contDiffOn
  have hEClosed : closure B ⊆ e.source := by
    rw [hESource]
    exact hClose.trans hQD
  have hEImage : (e : Z → Z) '' closure B ⊆ nativeDomain := by
    rw [hE]
    exact image_subset_iff.mpr (hClose.trans hQD)
  have hρe : ContDiffOn ℝ ∞ ρ e.source := hESource.symm ▸ hρ
  have hρpose : ∀ z ∈ e.source, 0 < ρ z := by
    rw [hESource]
    exact fun z hz => (hρValue z hz).1
  obtain ⟨upper, hUpper, hPhysUpper⟩ := bounded_density B ρ hB hCompact
    (hρ.continuousOn.mono (hClose.trans hQD))
  let _ : IsFiniteMeasure ((volume : Measure Z).restrict B) :=
    isFiniteMeasure_restrict.mpr
      (measure_lt_top_of_subset hBQ (hQ.measure_lt_top (μ := (volume : Measure Z))).ne).ne
  let _ : IsFiniteMeasure phys := by
    refine ⟨(hPhysUpper univ).trans_lt ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hUpper.lt_top (measure_lt_top (volume.restrict B) univ)
  have hInB : ∀ᵐ z ∂phys, z ∈ B :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hB.measurableSet)
  have hInD : ∀ᵐ z ∂phys, z ∈ D :=
    hInB.mono (fun _ hz => hQD (hBQ hz))

  let tr := trivializationAt X Y a
  let σ (p : M) : TotalSpace X Y := ⟨p, (u.map p).toContinuousLinearMap⟩
  have hσ : Continuous σ := continuous_actual_gauge_section E u
  have hValue : ContinuousOn value D := by
    have hCont : ContinuousOn (fun z : Z => (tr (σ (q z))).2) D := by
      intro z hz
      have hy : coord z ∈ nativeDomain := hz
      have hSource : σ (q z) ∈ tr.source := tr.mem_source.mpr hy.2
      have hq : ContinuousAt q z :=
        (continuousAt_extChartAt_symm'' (I := 𝓡 4) hy.1).comp hCoordSmooth.continuous.continuousAt
      have hFrame : ContinuousAt (fun p : M => (tr (σ p)).2) (q z) :=
        ((tr.continuousAt hSource).comp hσ.continuousAt).snd
      exact (hFrame.comp hq).continuousWithinAt
    refine hCont.congr ?_
    intro z hz
    have hy : coord z ∈ nativeDomain := hz
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr hy.2
      (show Y (q z) from (u.map (q z)).toContinuousLinearMap)

  let tensorAt (k : ℕ) (hk : k ≤ m) : Tensor k :=
    cast (congrArg Tensor (rankEq k)) (T ⟨k, Nat.lt_succ_of_le hk⟩)
  have hWeak (k : ℕ) (hk : k < m) :
      CovariantWeakSobolev.WeakCovariantDerivative X g DE.val b (tensorAt k hk.le)
        (tensorAt (k+1) (Nat.succ_le_of_lt hk)) := by
    let j : Fin m := ⟨k, hk⟩
    exact tensor_rank_transport_weak (rankEq k) g DE.val b (T j.castSucc) (T j.succ)
      (hT.2.1 j)
  have hm : 4 ≤ m := hGeom.order_admissible
  let f (k : ℕ) (hk : k ≤ m) (w : Word k) : Z → X := read k (tensorAt k hk) w
  let coeff (k : ℕ) (hk : k ≤ m) (w : Word k) (l : Fin bdim) (z : Z) : ℝ :=
    CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk) a w l (coord z)
  have hReadSum (k : ℕ) (hk : k ≤ m) (w : Word k) (z : Z) (hz : z ∈ D) :
      f k hk w z = ∑ l : Fin bdim, coeff k hk w l z • b l := by
    have hy : coord z ∈ nativeDomain := hz
    let Tq := tensorAt k hk (q z) (fun j => chartFrame a (coord z) (w j))
    have hEval : f k hk w z = (tr ⟨q z, Tq⟩).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) tr hy.2 Tq
    rw [hEval]
    exact (b.sum_repr ((tr ⟨q z, Tq⟩).2)).symm
  have hLoc (k : ℕ) (hk : k ≤ m) (w : Word k) (l : Fin bdim) :
      CovariantWeakSobolev.LocallyL2 nativeDomain
        (CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk) a w l) := by
    cases k with
    | zero =>
      have h0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hm
      exact (hWeak 0 h0).1 a w l
    | succ k =>
      exact (hWeak k (Nat.succ_le_iff.mp hk)).2.1 a w l
  have hMem (k : ℕ) (hk : k ≤ m) (w : Word k) : MemLp (f k hk w) 2 phys := by
    have hc (l : Fin bdim) : MemLp (coeff k hk w l) 2 (volume.restrict B) :=
      translated_coefficient_memLp hQ hBQ x₀ (image_subset_iff.mpr hQD) _ (hLoc k hk w l)
    let L (l : Fin bdim) := (ContinuousLinearMap.id ℝ ℝ).smulRight (b l)
    have hSum : MemLp (fun z => ∑ l : Fin bdim, coeff k hk w l z • b l) 2
        (volume.restrict B) :=
      memLp_finsetSum _ (fun l _ => (L l).comp_memLp' (hc l))
    refine (hSum.of_measure_le_smul hUpper hPhysUpper).ae_eq ?_
    filter_upwards [hInD] with z hz
    exact (hReadSum k hk w z hz).symm
  let VJ (k : ℕ) (w : Word k) : Lp X 2 phys :=
    if hk : k ≤ m then (hMem k hk w).toLp (f k hk w) else 0
  have hStored (k : ℕ) (hk : k ≤ m) (w : Word k) :
      (fun z => VJ k w z) =ᵐ[phys] f k hk w := by
    simp only [VJ, dite_eq_left hk]
    exact (hMem k hk w).coeFn_toLp
  have hGaugeTensor : tensorAt 0 (Nat.zero_le m) = ASDWeightedGauge.gaugeTensor E u := by
    change T 0 = ASDWeightedGauge.gaugeTensor E u
    exact hT.1
  have hZero : f 0 (Nat.zero_le m) empty = value :=
    calc
      _ = read 0 (ASDWeightedGauge.gaugeTensor E u) empty :=
        congrArg (fun t => read 0 t empty) hGaugeTensor
      _ = _ := rfl
  refine ⟨VJ, hValue, ?_, ?_, ?_⟩
  · rw [← hZero]
    exact hStored 0 (Nat.zero_le m) empty
  · intro k hk w
    dsimp only
    have hh : f k hk w = read (CovariantSobolev.tensorRank 0 k) (T ⟨k, Nat.lt_succ_of_le hk⟩)
        (fun j => w (Fin.cast (rankEq k) j)) := by
      funext z
      exact reading_of_rank_cast read (rankEq k) (T ⟨k, Nat.lt_succ_of_le hk⟩) w z
    rw [← hh]
    exact ⟨hMem k hk w, hStored k hk w⟩
  · intro k hk i w v hv hvK hvB δρ
    let ar : Z → Array bdim k := fun y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk.le) a γ.1 γ.2 y
    let dar : Fin 4 → Z → Array bdim k := fun j y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient X g DE.val b (tensorAt k hk.le)
        (tensorAt (k+1) (Nat.succ_le_of_lt hk)) a j γ.1 γ.2 y
    let uE : Z → X := fun z => slotRead b w (ar (coord z))
    let duE : Z → X := fun z => slotRead b w (dar i (coord z))
    have hh :=
      OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests.the_original_weak_covariant_tensors_have_their_actual_density_chart_identity
        S k a (tensorAt k hk.le) (tensorAt (k+1) (Nat.succ_le_of_lt hk)) (hWeak k hk)
        e B hB hCompact hEClosed hEImage hEDiff hESymm (fun _ => slotRead b w) contDiffOn_const
        ρ hρe hρpose
    let fromChart : Z → X := fun z => slotRead b w (∑ l : Fin 4,
      (fderiv ℝ (fun x : Z => coord x) z (d i)).ofLp l • dar l (coord z))
    have hFromChart : fromChart = duE := by
      funext z
      change slotRead b w (∑ l : Fin 4,
          (fderiv ℝ (fun x : Z => coord x) z (d i)).ofLp l • dar l (coord z)) =
        slotRead b w (dar i (coord z))
      have hDeriv : fderiv ℝ (fun x : Z => coord x) z = ContinuousLinearMap.id ℝ Z :=
        translation_fderiv x₀ z
      rw [hDeriv, ContinuousLinearMap.id_apply]
      exact congrArg (slotRead b w) (translated_unit_select i (fun l => dar l (coord z)))
    have hPlain :
        Integrable (fun z => inner ℝ (fromChart z) (v z)) phys ∧
        (∫ z, inner ℝ (fromChart z) (v z) ∂phys) =
          -(∫ z, inner ℝ (uE z) (δρ z) ∂phys) := by
      have h := hh.2.2.2.2.2.2.2 i v hv hvK hvB
      have h' : Integrable (fun z => inner ℝ (fromChart z) (v z)) phys ∧
          Integrable (fun z => inner ℝ (uE z) (δρ z)) phys ∧
          (∫ z, inner ℝ (fromChart z) (v z) ∂phys) =
            -(∫ z, inner ℝ (uE z) (δρ z) ∂phys) := by
        simpa only [fromChart, uE, ar, dar, hE, fderiv_const_apply, zero_apply, zero_add] using h
      exact ⟨h'.1, h'.2.2⟩
    rw [hFromChart] at hPlain
    have hUvalue (z : Z) (hz : z ∈ D) : uE z = f k hk.le w z :=
      (slotRead_value b w _).trans (hReadSum k hk.le w z hz).symm
    let conn (z : Z) (out j : Fin bdim) : ℝ :=
      CovariantWeakSobolev.connectionCoefficient X DE.val b a i out j (coord z)
    have hCvalue (z : Z) (hz : z ∈ D) :
        C i z (f k hk.le w z) =
          ∑ out : Fin bdim, (∑ j : Fin bdim, conn z out j * coeff k hk.le w j z) • b out := by
      have hrepr (j : Fin bdim) : b.repr (f k hk.le w z) j = coeff k hk.le w j z := by
        rw [hReadSum k hk.le w z hz]
        exact coordinate_of_basis_sum b (fun l => coeff k hk.le w l z) j
      rw [hC i z (f k hk.le w z)]
      simp only [hrepr, conn]
    have hCons : (fun j => Fin.cases i w j) = Fin.cons i w := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hPartial (z : Z) (l : Fin bdim) :
        CovariantWeakSobolev.weakPartialCoefficient X g DE.val b
          (tensorAt k hk.le) (tensorAt (k+1) (Nat.succ_le_of_lt hk)) a i w l (coord z) =
        coeff (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) l z -
          (∑ j : Fin bdim, conn z l j * coeff k hk.le w j z) +
          ∑ s : Fin k, ∑ j : Fin 4, Γ z i (w s) j * coeff k hk.le (Function.update w s j) l z := by
      unfold CovariantWeakSobolev.weakPartialCoefficient
      rw [hCons]
    have hDvalue (z : Z) (hz : z ∈ D) :
        duE z = f (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) z -
          correction k i w (fun j => f k hk.le j z) z := by
      change slotRead b w (dar i (coord z)) = _
      simp only [dar, slotRead_value, hPartial]
      change _ = f (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) z -
        (C i z (f k hk.le w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • f k hk.le (Function.update w l j) z)
      rw [hCvalue z hz]
      simp only [hReadSum _ _ _ z hz]
      exact reconstruct_partial b (conn z) (Γ z i) w
        (fun a l => coeff k hk.le a l z)
        (fun l => coeff (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) l z)
    have hAePrev : ∀ᵐ z ∂phys, ∀ j : Word k, VJ k j z = f k hk.le j z :=
      ae_all_iff.mpr (fun j => hStored k hk.le j)
    have hAeDiff : duE =ᵐ[phys] fun z =>
        VJ (k+1) (Fin.cons i w) z - correction k i w (fun j => VJ k j z) z := by
      filter_upwards [hInD, hAePrev, hStored (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w)]
        with z hz hp hn
      rw [hDvalue z hz, hn]
      have hpf : (fun j => VJ k j z) = fun j => f k hk.le j z := funext hp
      rw [hpf]
    have hSameWeak : (∫ z, inner ℝ (duE z) (v z) ∂phys) =
        -(∫ z, inner ℝ (VJ k w z) (δρ z) ∂phys) := by
      apply hPlain.2.trans
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hInD, hStored k hk.le w] with z hz h
      rw [hUvalue z hz, h]
    have hvLp : MemLp v 2 phys := hv.continuous.memLp_of_hasCompactSupport hvK
    exact restore_covariant_test (Lp.memLp (VJ (k+1) (Fin.cons i w))) hvLp
      hPlain.1 hAeDiff hSameWeak

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakEndJetsHaveTheirActualWeightedTests
