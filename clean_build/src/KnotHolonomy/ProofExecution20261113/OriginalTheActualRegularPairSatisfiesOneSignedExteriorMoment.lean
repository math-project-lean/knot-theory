import KnotHolonomy.ProofExecution20261113.OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment

universe u

open private weighted_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

/- First restrict a physical exceptional set, then pull it back along
   the inverse of this chart. This works for an arbitrary predicate,
   even when the fields in its statement are only a.e. measurable. -/
private theorem ae_in_coordinates
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet c.source)
    (hc : ContinuousOn c c.source) (hi : ContinuousOn c.symm c.target)
    (hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target)
    {K : Set (Model 4)} (hK : MeasurableSet K) (hKt : K ⊆ c.target)
    (hρ : ContinuousOn ρ K) (hpos : ∀ w ∈ K, 0 < ρ w)
    {T : P → Prop} (ht : ∀ᵐ q ∂μ, T q) :
    ∀ᵐ w ∂volume.restrict K, T (c.symm w) := by
  let V := (volume : Measure (Model 4)).restrict K
  let d := fun w => ENNReal.ofReal (ρ w)
  let D := V.withDensity d
  obtain ⟨hmeas, hinv⟩ := weighted_inverse μ c ρ hs hc hi hmap hK hKt
  have hpush : ∀ᵐ q ∂Measure.map c.symm D, T q := by
    have hback : Measure.map c.symm D = μ.restrict (c.symm '' K) := hinv
    rw [hback]
    exact ae_restrict_of_ae ht
  have hweighted : ∀ᵐ w ∂V.withDensity d, T (c.symm w) :=
    ae_of_ae_map hmeas hpush
  have hd : AEMeasurable d V := by
    have hm : AEMeasurable ρ V := hρ.aemeasurable hK
    exact hm.ennreal_ofReal
  have ha : ∀ᵐ w ∂V, d w ≠ 0 → T (c.symm w) := (ae_withDensity_iff' hd).mp hweighted
  filter_upwards [ha, ae_restrict_mem (μ := volume) hK] with w hw hmem
  exact hw (ENNReal.ofReal_pos.mpr (hpos w hmem)).ne'

/- All three test factors vanish outside the smaller ball, even when
   that ball is strictly smaller than the window for the weak equations.
   Keep a and the trace unrestricted, including at the chart boundary. -/
private theorem outside_window
    {K : Set (Model 4)} (ψ : Model 4 → ℝ) (hs : tsupport ψ ⊆ K)
    (F : Model 4 → Fin 4 → Model 4) (t : Model 4 → Model 4)
    (a : Model 4 → Fin 4 → Fin 4 → ℝ) :
    let dψ := fun w : Model 4 =>
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : Model 4)
    let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
      ψ w * t w i - ∑ k : Fin 4, dψ w k * a w k i) : Model 4)
    ∀ w, w ∉ K → ψ w = 0 ∧ dψ w = 0 ∧ Lψ w = 0 := by
  intro dψ Lψ w hw
  have hout : w ∉ tsupport ψ := fun h => hw (hs h)
  have hval : ψ w = 0 := by
    by_contra hn
    exact hout (subset_tsupport ψ hn)
  have hder : fderiv ℝ ψ w = 0 := fderiv_of_notMem_tsupport ℝ hout
  have hd (k : Fin 4) : dψ w k = 0 := by
    change fderiv ℝ ψ w (F w k) = 0
    rw [hder, _root_.zero_apply]
  refine ⟨hval, ?_, ?_⟩
  · apply PiLp.ext
    exact hd
  · apply PiLp.ext
    intro i
    change ψ w * t w i - ∑ k : Fin 4, dψ w k * a w k i = 0
    simp only [hval, hd, zero_mul, Finset.sum_const_zero, sub_zero]

private theorem shrink_pairing
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : Set (Model 4)} (hKL : K ⊆ L)
    (ρ : Model 4 → ℝ) (y T : Model 4 → E) (hzero : ∀ w, w ∉ K → T w = 0) :
    (∫ w in K, ρ w * ⟪y w, T w⟫_ℝ) = ∫ w in L, ρ w * ⟪y w, T w⟫_ℝ := by
  have hz : ∀ w, w ∉ K → ρ w * ⟪y w, T w⟫_ℝ = 0 := by
    intro w hw
    rw [hzero w hw, inner_zero_right, mul_zero]
  have hz' : ∀ w, w ∉ L → ρ w * ⟪y w, T w⟫_ℝ = 0 :=
    fun w hw => hz w (fun h => hw (hKL h))
  calc
    (∫ w in K, ρ w * ⟪y w, T w⟫_ℝ) =
        ∫ w, ρ w * ⟪y w, T w⟫_ℝ := setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = ∫ w in L, ρ w * ⟪y w, T w⟫_ℝ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz').symm

theorem the_actual_regular_pair_satisfies_one_signed_exterior_moment :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
                fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
              let R := fun w => extDeriv (fun t => ψ t • B t) w;
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                let Y := fun (w : Model 4) (i : Fin 4) =>
                  ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
                MemLp f' 2 (volume.restrict K) ∧ MemLp y' 2 (volume.restrict K) ∧
                ContDiffOn ℝ ∞ B c.target ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict K) ∧
                Integrable (fun w => s * (∑ i : Fin 4, Y w i * W (R w) b i))
                  (volume.restrict K) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict K) ∧
                (∫ w in K, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in K, s * (∑ i : Fin 4, Y w i * W (R w) b i)) =
                  -(∫ w in K, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hwindows⟩ :=
    OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow.the_same_corrected_physical_rows_are_weak_equations_on_one_euclidean_window
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j F mat ρ b a d u W E z hz
  obtain ⟨r₀, hr₀, h₀, s, hs, hcyclic⟩ :=
    OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation.one_regular_cyclic_pairing_uses_the_same_physical_test_and_orientation
      S hS hFrames p z hz
  obtain ⟨r₁, hr₁, _, _, _, _, lo, _, hlo, _, hbounds, hweak⟩ := hwindows p z hz
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro K
  let L := Metric.closedBall z r₁
  have hK₀ : K ⊆ Metric.closedBall z r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hKL : K ⊆ L := Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hKt : K ⊆ c.target := hK₀.trans h₀
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hvol : (volume : Measure (Model 4)).restrict K ≤ volume.restrict L :=
    Measure.restrict_mono_set volume hKL
  have hpos : ∀ w ∈ K, 0 < ρ w :=
    fun w hw => lt_of_lt_of_le hlo (hbounds w (hKL hw)).1
  refine ⟨hKt, s, hs, ?_⟩
  intro ψ hd hc hsupp dψ β B R f y hy htest f' y' Y
  let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
    ψ w * traceRead β (c.symm w) i - ∑ k : Fin 4,
      dψ w k * β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : V₁)
  let T := fun w : Model 4 => ψ w • readZero β.val (c.symm w)
  let U := fun w : Model 4 => s * (∑ i : Fin 4, Y w i * W (R w) b i)
  obtain ⟨hB, hphysical⟩ := hcyclic ψ hd hc (hsupp.trans hK₀) β
  obtain ⟨hf', hy', hiD, hiL, hiT, heD, heL⟩ :=
    hweak ψ hd hc (hsupp.trans hKL) β f y hy htest

  -- Transport the predicate before specializing to the given y. The
  -- common positive density is the one in the actual volume law of S.
  have hsource : MeasurableSet c.source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have hforward : ContinuousOn c c.source := continuousOn_extChartAt (I := 𝓡 4) p
  have hinverse : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm (I := 𝓡 4) p
  have hρ : ContinuousOn ρ c.target :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn
  have hmap : Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun w => ENNReal.ofReal (ρ w))).restrict c.target :=
    hS.volume p
  have hcoord := ae_in_coordinates μ c ρ hsource hforward hinverse hmap hK hKt
    (hρ.mono hKt) hpos hphysical
  have heq : (fun w => ρ w * ⟪y' w, Lψ w⟫_ℝ) =ᵐ[volume.restrict K] U := by
    filter_upwards [hcoord, ae_restrict_mem (μ := volume) hK] with w hw hmem
    have ht := hKt hmem
    have he : c (c.symm w) = w := c.right_inv ht
    have hball : c (c.symm w) ∈ Metric.closedBall z r₀ := by
      rw [he]
      exact hK₀ hmem
    have hp := hw (c.map_target ht) hball (y' w)
    rw [he] at hp
    exact hp

  -- Shrink all three integrals using the same support, then replace the
  -- corrected trace in the smaller integral by its signed exterior row.
  have hout : ∀ w, w ∉ K → ψ w = 0 ∧ dψ w = 0 ∧ Lψ w = 0 :=
    outside_window ψ hsupp F (fun w => traceRead β (c.symm w))
      (fun w k i => β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i])
  have houtT : ∀ w, w ∉ K → T w = 0 := by
    intro w hw
    unfold T
    rw [(hout w hw).1, zero_smul]
  have hD := shrink_pairing hKL ρ y' dψ (fun w hw => (hout w hw).2.1)
  have hL := shrink_pairing hKL ρ y' Lψ (fun w hw => (hout w hw).2.2)
  have hT := shrink_pairing hKL ρ f' T houtT
  have hintL : Integrable (fun w => ρ w * ⟪y' w, Lψ w⟫_ℝ) (volume.restrict K) :=
    hiL.mono_measure hvol
  refine ⟨hf'.mono_measure hvol, hy'.mono_measure hvol, hB, hiD.mono_measure hvol,
    hintL.congr heq, hiT.mono_measure hvol, hD.trans heD, ?_⟩
  calc
    (∫ w in K, U w) = ∫ w in K, ρ w * ⟪y' w, Lψ w⟫_ℝ := integral_congr_ae heq.symm
    _ = ∫ w in L, ρ w * ⟪y' w, Lψ w⟫_ℝ := hL
    _ = -(∫ w in L, ρ w * ⟪f' w, T w⟫_ℝ) := heL
    _ = -(∫ w in K, ρ w * ⟪f' w, T w⟫_ℝ) := congrArg Neg.neg hT.symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
                fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
              let R := fun w => extDeriv (fun t => ψ t • B t) w;
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                let Y := fun (w : Model 4) (i : Fin 4) =>
                  ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
                MemLp f' 2 (volume.restrict K) ∧ MemLp y' 2 (volume.restrict K) ∧
                ContDiffOn ℝ ∞ B c.target ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict K) ∧
                Integrable (fun w => s * (∑ i : Fin 4, Y w i * W (R w) b i))
                  (volume.restrict K) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict K) ∧
                (∫ w in K, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in K, s * (∑ i : Fin 4, Y w i * W (R w) b i)) =
                  -(∫ w in K, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := the_actual_regular_pair_satisfies_one_signed_exterior_moment.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment
