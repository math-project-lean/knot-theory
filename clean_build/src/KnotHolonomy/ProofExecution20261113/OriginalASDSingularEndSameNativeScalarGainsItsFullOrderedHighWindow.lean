import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceAndNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Matrix.Norms.Elementwise _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndSameNativeScalarGainsItsFullOrderedHighWindow

universe u

private abbrev Coords := Model (4 : ℕ)

private abbrev Word := List (Fin 4)

private abbrev Flat (O : Set Coords) :=
  (volume : Measure Coords).restrict O

private abbrev Ordered {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : Set Coords) (k : ℕ) (v : Word → Lp F 2 (Flat O)) : Prop :=
  ∀ (word : Word) (i : Fin 4), word.length < k →
    ∀ ψ : Coords → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ z, inner ℝ (v (i :: word) z) (ψ z) ∂(Flat O)) =
        -(∫ z, inner ℝ (v word z)
          (fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ))) ∂(Flat O))

private theorem restrict_ordered_slots (r : ℕ) {O P : Set Coords}
    (hO : IsOpen O) (hP : IsOpen P) (hSub : P ⊆ O)
    (k : ℕ) (w : Word → Lp (EuclideanSpace ℝ (Fin r)) 2 (Flat O))
    (hw : Ordered O k w) :
    ∃ v : Word → Lp (EuclideanSpace ℝ (Fin r)) 2 (Flat P),
      Ordered P k v ∧
        (∀ word, (fun z : Coords => v word z) =ᵐ[Flat P] fun z => w word z) ∧
        (∀ word, ‖v word‖ ≤ ‖w word‖) := by
  obtain ⟨R, hNorm, hRead, hWeak, _⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r O P hO hP hSub
  have hIn (word : Word) (i : Fin 4) (hi : word.length < k)
      (ψ : Coords → EuclideanSpace ℝ (Fin r))
      (ht : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O) :=
    hw word i hi ψ ht.1 ht.2.1 ht.2.2
  have hOut := hWeak k w hIn
  exact ⟨fun word => R (w word),
    fun word i hi ψ hψ hc ht => hOut word i hi ψ ⟨hψ, hc, ht⟩,
    fun word => hRead (w word), fun word => hNorm (w word)⟩

private theorem ordered_subtract {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {O : Set Coords} {k : ℕ} {a b : Word → Lp F 2 (Flat O)}
    (ha : Ordered O k a) (hb : Ordered O k b) :
    Ordered O k (fun word => a word - b word) := by
  intro word i hw ψ hs hc ht
  let μ := Flat O
  let dψ : Coords → F := fun z => fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ))
  have hψ : MemLp ψ 2 μ := hs.continuous.memLp_of_hasCompactSupport hc
  have hdSmooth : ContDiff ℝ ∞ dψ :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hdψ : MemLp dψ 2 μ :=
    hdSmooth.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have subPair (A B : Lp F 2 μ) (v : Coords → F) (hv : MemLp v 2 μ) :
      (∫ z, inner ℝ ((A - B) z) (v z) ∂μ) =
        (∫ z, inner ℝ (A z) (v z) ∂μ) - ∫ z, inner ℝ (B z) (v z) ∂μ := by
    have hp (C : Lp F 2 μ) : Integrable (fun z => inner ℝ (C z) (v z)) μ :=
      (L2.integrable_inner (𝕜 := ℝ) C (hv.toLp v)).congr
        (hv.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (C z)) hz)
    rw [← integral_sub (hp A) (hp B)]
    exact integral_congr_ae ((Lp.coeFn_sub A B).mono fun z hz => by
      simp only [hz, Pi.sub_apply, inner_sub_left])
  change (∫ z, inner ℝ ((a (i :: word) - b (i :: word)) z) (ψ z) ∂μ) =
    -(∫ z, inner ℝ ((a word - b word) z) (dψ z) ∂μ)
  rw [subPair _ _ ψ hψ, subPair _ _ dψ hdψ, ha word i hw ψ hs hc ht, hb word i hw ψ hs hc ht]
  ring

private theorem flat_ball_absolutelyContinuous {U : Set Coords} {x₀ : Coords} {r : ℝ} (hSub : Metric.ball x₀ r ⊆ U)
    {ρ : Coords → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ z, 0 < ρ z) :
    Flat (Metric.ball x₀ r) ≪ (Flat U).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
  have hAEMeas : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (Flat U) :=
    hρ.continuous.measurable.ennreal_ofReal.aemeasurable
  have hUAC : Flat U ≪ (Flat U).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    apply withDensity_absolutelyContinuous' hAEMeas
    exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρpos z)).ne'
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hSub le_rfl)).trans hUAC

private theorem subtract_same_zero_slot {A F : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {flat phys : Measure Coords} (hAC : flat ≪ phys)
    (lith : A ≃ₗᵢ[ℝ] F) (y p f : Lp A 2 phys) (hEq : y - p = f)
    (a b : Lp F 2 flat)
    (ha : (fun z : Coords => a z) =ᵐ[flat] fun z => lith (y z))
    (hb : (fun z : Coords => b z) =ᵐ[flat] fun z => lith (p z)) :
    (fun z : Coords => (a - b) z) =ᵐ[flat] fun z => lith (f z) := by
  have hf : (fun z : Coords => f z) =ᵐ[flat] fun z => y z - p z := by
    rw [← hEq]
    exact hAC.ae_eq (Lp.coeFn_sub y p)
  filter_upwards [Lp.coeFn_sub a b, ha, hb, hf] with z hz hay hbp hfp
  rw [hz, Pi.sub_apply, hay, hbp, hfp, map_sub]

private def wordCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem wordCount_nonneg (k : ℕ) : 0 ≤ wordCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem mass_le {F : Type} [NormedAddCommGroup F] {μ : Measure Coords}
    (k : ℕ) (v : Word → Lp F 2 μ) (C : ℝ)
    (h : ∀ word, word.length ≤ k → ‖v word‖ ≤ C) :
    (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖) ≤ wordCount k * C := by
  unfold wordCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [one_mul]
    exact h _ (by simpa using Nat.lt_succ_iff.mp j.isLt)

private theorem norm_le_sqrt_of_sq_le {a energy : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ energy) (h : a ^ 2 ≤ energy) :
    a ≤ Real.sqrt energy := by
  apply (sq_le_sq₀ ha (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt he]

private def expectedType : Prop :=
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let A := ASDAdjoint.AdjointModel;
    let EndA := A →L[ℝ] A;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let vol := (volume : Measure V);
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ A));
    let lith := (stdOrthonormalBasis ℝ A).repr;
    let m := fun (O : Set V) => vol.restrict O;
    let Weak := fun (O : Set V) (k : ℕ) (w : List (Fin 4) → Lp F 2 (m O)) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
        ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
          (∫ z : V, inner ℝ (w (i :: word) z) (v z) ∂(m O)) =
            -(∫ z : V, inner ℝ (w word z) (fderiv ℝ v z (d i)) ∂(m O));
    let mass := fun (O : Set V) (k : ℕ) (w : List (Fin 4) → Lp F 2 (m O)) =>
      ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖w (List.ofFn a)‖;
    let phys := (m U).withDensity (fun z => ENNReal.ofReal (ρ z));
    ∀ (x₀ : V), x₀ ∈ U →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → EndA) (zero : V → EndA),
      ContDiffOn ℝ ∞ gram U → (∀ z ∈ U, Matrix.PosDef (gram z)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pstar := fun (v : V → A) (z : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram z)) i j) •
          fderiv ℝ (fun y => fderiv ℝ v y (d j)) z (d i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ v z (d i))) + zero z (v z);
      let k := S.order;
      4 ≤ k →
      let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
      let Jet := fun j : ℕ => ASDDomains.JetSpace μ 0 j;
      let Native := fun j : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 j;
      ∀ (X : (j : ℕ) → Submodule ℝ (Jet j)),
        (∀ j, (X j : Set (Jet j)) = Native j) →
      ∀ (L₀ Nref : X 2 →L[ℝ] X 0) (G₀ : Lp Z 2 μ →L[ℝ] Lp A 2 phys),
        ∀ (r₀ : ℝ), 0 < r₀ → Metric.closedBall x₀ r₀ ⊆ U →
          let seedBall := Metric.ball x₀ r₀;
          (∀ (r : ℝ), 0 < r → r ≤ r₀ →
            let big := Metric.ball x₀ r;
            let half := Metric.ball x₀ (r/2);
            ∀ (j : ℕ), 1 ≤ j → j + 1 ≤ k →
              ∃ Cdiff > (0 : ℝ),
                ∀ (x : X 2) (w : List (Fin 4) → Lp F 2 (m big)),
                  ((fun z : V => w [] z) =ᵐ[m big] fun z => lith (G₀ (x.val.ofLp 0) z)) →
                  Weak big (j+1) w →
                  ∃ q : List (Fin 4) → Lp F 2 (m half),
                    ((fun z : V => q [] z) =ᵐ[m half] fun z =>
                      lith (G₀ (((L₀ - Nref) x).val.ofLp 0) z)) ∧
                    Weak half j q ∧
                    (∀ word, word.length ≤ j → ‖q word‖ ≤ Cdiff * mass big (j+1) w)) →
          ∃ (rFinal D : ℝ), 0 < rFinal ∧ rFinal ≤ r₀ ∧ 0 < D ∧
            let small := Metric.ball x₀ rFinal;
            ∀ (x : X 2) (y : X (k-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
              let uG := G₀ (x.val.ofLp 0);
              let fG := G₀ ((Nref x).val.ofLp 0);
              (∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
                (∫ z : V, inner ℝ (uG z) (Pstar v z) ∂phys) =
                  (∫ z : V, inner ℝ (fG z) (v z) ∂phys)) →
              ∀ (h w : List (Fin 4) → Lp F 2 (m seedBall)),
                ((fun z : V => h [] z) =ᵐ[m seedBall] fun z => lith (uG z)) →
                Weak seedBall 2 h →
                ((fun z : V => w [] z) =ᵐ[m seedBall] fun z => lith (G₀ (y.val.ofLp 0) z)) →
                Weak seedBall (k-1) w →
                ∀ E₀ : ℝ, 0 ≤ E₀ → ‖uG‖ ^ 2 + ‖fG‖ ^ 2 ≤ E₀ →
                  (∀ word, word.length ≤ 2 → ‖h word‖ ^ 2 ≤ E₀) →
                  (∀ word, word.length ≤ k-1 → ‖w word‖ ^ 2 ≤ E₀) →
                  ∃ out : List (Fin 4) → Lp F 2 (m small),
                    ((fun z : V => out [] z) =ᵐ[m small] fun z => lith (uG z)) ∧
                    Weak small (k+1) out ∧
                    (∀ word, word.length ≤ k+1 → ‖out word‖ ^ 2 ≤ D * E₀)

set_option linter.style.haveILetI false in
theorem the_same_actual_singular_end_low_solution_has_its_high_native_window_arrays :
    expectedType := by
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
  intro E J g Aref Dref b ad μ hν _hGeom s C U V A EndA Mat ρ d vol F lith m Weak mass phys
    x₀ hx₀ gram lower zero hGram hGramPos hLower hZero Pstar k hk Z Jet Native
    X _hX L₀ Nref G₀ r₀ hr₀ hClosed seedBall hDifference
  have hU : IsOpen U := C.uniformizing_open
  obtain ⟨hρ, hρpos, _, _⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨R, η, hR, hη, hηlt, _, gainAt⟩ :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      U x₀ hU hx₀ gram lower zero ρ hGram hGramPos hLower hZero hρ.contDiffOn (fun z _ => hρpos z)

  -- Fix the contraction and all stage constants before introducing x, y or their energy.
  let rStart := min r₀ R
  have hStart : 0 < rStart := lt_min hr₀ hR
  have hStartSeed : rStart ≤ r₀ := min_le_left _ _
  have hStartReg : rStart ≤ R := min_le_right _ _
  let γ := η / 2
  have hγ : 0 < γ := half_pos hη
  have hγle : γ ≤ 1 := by dsimp only [γ]; linarith
  let rad (n : ℕ) := rStart * γ ^ n
  let mid (n : ℕ) := rad n / 2
  let O (t : ℝ) := Metric.ball x₀ t
  have hRad (n : ℕ) : 0 < rad n := mul_pos hStart (pow_pos hγ n)
  have hRadLe (n : ℕ) : rad n ≤ rStart := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.le hγle) hStart.le).trans_eq (mul_one _)
  have hMid (n : ℕ) : 0 < mid n := half_pos (hRad n)
  have hMidRad (n : ℕ) : mid n ≤ rad n := half_le_self (hRad n).le
  have hMidLe (n : ℕ) : mid n ≤ rStart := (hMidRad n).trans (hRadLe n)
  have hRadSucc (n : ℕ) : rad (n+1) = η * mid n := by
    dsimp only [rad, mid, γ]
    rw [pow_succ]
    ring
  have hOsub {t : ℝ} (ht : t ≤ r₀) : O t ⊆ U :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ht)).trans hClosed
  have hBallAC {t : ℝ} (ht : t ≤ r₀) : m (O t) ≪ phys :=
    flat_ball_absolutelyContinuous (hOsub ht) hρ hρpos

  have differenceAt (n : Fin (k-1)) :=
    hDifference (rad n) (hRad n) ((hRadLe n).trans hStartSeed) (n.val+1) (by omega) (by omega)
  choose Cdiff hCdiff difference using differenceAt
  have ellipticAt (n : Fin (k-1)) :=
    gainAt (mid n) (hMid n) ((hMidLe n).trans hStartReg) (n.val+1)
  choose Ce hCe elliptic using ellipticAt

  let diffScale (n : Fin (k-1)) (B : ℝ) := Cdiff n * (wordCount (n.val+2) * B)
  let stepScale (n : Fin (k-1)) (B : ℝ) :=
    Ce n * (2 + wordCount (n.val+1) * (1 + diffScale n B))
  let bound : ℕ → ℝ := Nat.rec 1 fun n B =>
    if hn : n < k-1 then stepScale ⟨n, hn⟩ B else 1
  have hBound (n : ℕ) : 0 < bound n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih =>
      change 0 < (if hn : n < k-1 then stepScale ⟨n, hn⟩ (bound n) else 1)
      split
      · rename_i hn
        have hDiffPos := (hCdiff ⟨n, hn⟩).le
        have hEllPos := hCe ⟨n, hn⟩
        have hWordsIn := wordCount_nonneg (n+2)
        have hWordsOut := wordCount_nonneg (n+1)
        dsimp only [stepScale, diffScale]
        positivity
      · exact zero_lt_one
  let D := bound (k-1) ^ 2
  refine ⟨rad (k-1), D, hRad _, (hRadLe _).trans hStartSeed, sq_pos_of_pos (hBound _), ?_⟩
  intro small x y hL uG fG hGreen h w hh₀ hhW hw₀ hwW energy hEnergy hUF hhEnergy hwEnergy

  have huNorm : ‖uG‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg uG) hEnergy (by linarith [sq_nonneg ‖fG‖])
  have hfNorm : ‖fG‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg fG) hEnergy (by linarith [sq_nonneg ‖uG‖])
  have hyNorm (word : Word) (hword : word.length ≤ k-1) : ‖w word‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg (w word)) hEnergy (hwEnergy word hword)

  -- The perturbation is the same closed difference on the actual x.
  have hDiffLp : ((L₀ - Nref) x).val.ofLp 0 =
      (L₀ x).val.ofLp 0 - (Nref x).val.ofLp 0 := by
    rw [sub_apply]
    rfl
  have hNativeDifference :
      G₀ (y.val.ofLp 0) - G₀ (((L₀ - Nref) x).val.ofLp 0) = fG := by
    change G₀ (y.val.ofLp 0) - G₀ (((L₀ - Nref) x).val.ofLp 0) =
      G₀ ((Nref x).val.ofLp 0)
    rw [hDiffLp, map_sub, hL, sub_sub_cancel]

  have stage (n : ℕ) (hn : n ≤ k-1) :
      ∃ v : Word → Lp F 2 (m (O (rad n))),
        ((fun z : V => v [] z) =ᵐ[m (O (rad n))] fun z => lith (uG z)) ∧
        Weak (O (rad n)) (n+2) v ∧
        (∀ word, word.length ≤ n+2 → ‖v word‖ ≤ bound n * Real.sqrt energy) := by
    induction n with
    | zero =>
      have hSub : O (rad 0) ⊆ seedBall :=
        Metric.ball_subset_ball ((hRadLe 0).trans hStartSeed)
      obtain ⟨v, hvW, hvRead, hvNorm⟩ := restrict_ordered_slots (Module.finrank ℝ A)
        Metric.isOpen_ball Metric.isOpen_ball hSub 2 h hhW
      refine ⟨v, (hvRead []).trans (ae_mono (Measure.restrict_mono hSub le_rfl) hh₀), hvW, ?_⟩
      intro word hword
      change ‖v word‖ ≤ 1 * Real.sqrt energy
      rw [one_mul]
      exact (hvNorm word).trans
        (norm_le_sqrt_of_sq_le (norm_nonneg (h word)) hEnergy (hhEnergy word hword))
    | succ n ih =>
      have hnlt : n < k-1 := by omega
      let i : Fin (k-1) := ⟨n, hnlt⟩
      obtain ⟨v, hv₀, hvW, hvNorm⟩ := ih (by omega)
      obtain ⟨q, hq₀, hqW, hqNorm⟩ := difference i x v hv₀ hvW
      have hMidSeed : mid n ≤ r₀ := (hMidLe n).trans hStartSeed
      have hSub : O (mid n) ⊆ seedBall := Metric.ball_subset_ball hMidSeed
      obtain ⟨yMid, hyMidW, hyMidRead, hyMidNorm⟩ :=
        restrict_ordered_slots (Module.finrank ℝ A) Metric.isOpen_ball Metric.isOpen_ball
          hSub (k-1) w hwW
      have hyMid₀ : (fun z : V => yMid [] z) =ᵐ[m (O (mid n))]
          fun z => lith (G₀ (y.val.ofLp 0) z) :=
        (hyMidRead []).trans (ae_mono (Measure.restrict_mono hSub le_rfl) hw₀)

      -- Restrict the original higher RHS and subtract the local difference on exactly this measure.
      let source : Word → Lp F 2 (m (O (mid n))) := fun word => yMid word - q word
      have hSourceW : Weak (O (mid n)) (n+1) source := by
        apply ordered_subtract _ hqW
        intro word j hj test hs hc ht
        exact hyMidW word j (by omega) test hs hc ht
      have hSource₀ : (fun z : V => source [] z) =ᵐ[m (O (mid n))] fun z => lith (fG z) :=
        subtract_same_zero_slot (hBallAC hMidSeed) lith _ _ fG hNativeDifference
          (yMid []) (q []) hyMid₀ hq₀
      have hInMass : mass (O (rad n)) (n+2) v ≤
          wordCount (n+2) * (bound n * Real.sqrt energy) :=
        mass_le (n+2) v _ hvNorm
      have hQBound (word : Word) (hword : word.length ≤ n+1) :
          ‖q word‖ ≤ diffScale i (bound n) * Real.sqrt energy := by
        calc
          ‖q word‖ ≤ Cdiff i * mass (O (rad n)) (n+2) v := hqNorm word hword
          _ ≤ Cdiff i * (wordCount (n+2) * (bound n * Real.sqrt energy)) :=
            mul_le_mul_of_nonneg_left hInMass (hCdiff i).le
          _ = _ := by dsimp only [diffScale, i]; ring
      have hSourceNorm (word : Word) (hword : word.length ≤ n+1) :
          ‖source word‖ ≤ (1 + diffScale i (bound n)) * Real.sqrt energy := by
        calc
          ‖source word‖ ≤ ‖yMid word‖ + ‖q word‖ := norm_sub_le _ _
          _ ≤ Real.sqrt energy + diffScale i (bound n) * Real.sqrt energy :=
            add_le_add ((hyMidNorm word).trans (hyNorm word (by omega))) (hQBound word hword)
          _ = _ := by ring
      have hSourceMass := mass_le (n+1) source _ hSourceNorm
      have hSourceForGain (word : Word) (j : Fin 4) (hj : word.length < n+1)
          (test : V → F) (ht : ContDiff ℝ ∞ test ∧ HasCompactSupport test ∧
            tsupport test ⊆ O (mid n)) := hSourceW word j hj test ht.1 ht.2.1 ht.2.2
      obtain ⟨next, hNext₀, hNextW, hNextNorm⟩ :=
        elliptic i uG fG hGreen source hSource₀ hSourceForGain
      have hStep : bound (n+1) = stepScale i (bound n) := by
        change (if h' : n < k-1 then stepScale ⟨n, h'⟩ (bound n) else 1) = _
        rw [dite_eq_left hnlt]
      rw [hRadSucc]
      refine ⟨next, hNext₀, ?_, ?_⟩
      · intro word j hj test hs hc ht
        exact hNextW word j hj test ⟨hs, hc, ht⟩
      · intro word hword
        rw [hStep]
        have hGainNorm := hNextNorm word.length word.get hword
        rw [List.ofFn_get] at hGainNorm
        calc
          ‖next word‖ ≤ Ce i * (‖uG‖ + ‖fG‖ + mass (O (mid n)) (n+1) source) := hGainNorm
          _ ≤ Ce i * (Real.sqrt energy + Real.sqrt energy +
                wordCount (n+1) * ((1 + diffScale i (bound n)) * Real.sqrt energy)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add huNorm hfNorm) hSourceMass) (hCe i).le
          _ = _ := by dsimp only [stepScale, i]; ring

  obtain ⟨out, hout₀, houtW, houtNorm⟩ := stage (k-1) le_rfl
  have hOrder : k - 1 + 2 = k + 1 := by omega
  rw [hOrder] at houtW houtNorm
  refine ⟨out, hout₀, houtW, ?_⟩
  intro word hword
  have hSq := (sq_le_sq₀ (norm_nonneg (out word)) (mul_nonneg (hBound _).le (Real.sqrt_nonneg _))).mpr
    (houtNorm word hword)
  simpa only [D, mul_pow, Real.sq_sqrt hEnergy] using hSq

end KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndSameNativeScalarGainsItsFullOrderedHighWindow
