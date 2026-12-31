import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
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
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let W := fun k : ℕ => Fin k → Fin 4;
  let w₀ : W 0 := fun i => Fin.elim0 i;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let bdim := ASDWeightedGauge.endCoefficientDimension;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : Z → A) (i : Fin 4) (x : Z) => fderiv ℝ v x (d i);
  let δword := fun (word : List (Fin 4)) (v : Z → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let twoDet := fun v w : V => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let metric := S.metricData.metric;
  let D := S.nativeEnd;
  S.GeometryConditions →
  ∀ a : M,
    let coord := fun z : Z => extChartAt (𝓡 4) a a + z;
    let nativeDomain := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a;
    let U := coord ⁻¹' nativeDomain;
    let ρ := fun z : Z => PhysicalChartL2Comparison.chartDensity G metric a (coord z);
    (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < Real.pi ∧ Metric.closedBall (0 : Z) r₀ ⊆
      U ∩ coord ⁻¹' AdjointTensorChartReadout.chartDomain E S.adjoint a) ∧
    ∃ (enc : X ≃ₗᵢ[ℝ] A) (F : Fin 4 → Z → X →L[ℝ] X),
      (∀ i, ContDiffOn ℝ ∞ (fun z => (F i z : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) ∧
      (∀ (i : Fin 4) (z : Z) (x : X),
        F i z x = ∑ out : Fin bdim, (∑ j : Fin bdim,
          CovariantWeakSobolev.connectionCoefficient X D.val b a i out j (coord z) *
            b.repr x j) • b out) ∧
      let decode := enc.symm.toContinuousLinearEquiv;
      let C := fun (i : Fin 4) (z : Z) =>
        enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((F i z).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap);
      let Γ := fun (z : Z) (i j l : Fin 4) =>
        CovariantSobolev.christoffel metric a (coord z) l i j;
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (z : Z) =>
        C i z (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • u (Function.update w l j);
      ∀ (radius radius₀ : ℝ), 0 < radius → radius < Real.pi →
        Metric.closedBall (0 : Z) radius ⊆ U → 0 < radius₀ → radius₀ < radius →
      let B := Metric.ball (0 : Z) radius;
      let Q := Metric.closedBall (0 : Z) radius₀;
      let phys := ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
      ∀ (m : ℕ) (uGauge : ASDWeightedGauge.ContinuousGauge E)
        (jets : ASDWeightedGauge.PositiveJetSpace (G := G) S.measure m)
        (T : ASDWeightedGauge.WeakJets E m), 4 ≤ m →
        ASDWeightedGauge.WeakJetRealization E H metric S.measure S.reference.val.val D m uGauge jets T →
      let rank_eq : ∀ k : ℕ, CovariantSobolev.tensorRank 0 k = k := fun k =>
        Nat.rec (motive := fun n => CovariantSobolev.tensorRank 0 n = n)
          rfl (fun n ih => congrArg Nat.succ ih) k;
      let f := fun (k : ℕ) (hk : k ≤ m) (w : W k) (z : Z) =>
        enc (∑ l : Fin bdim, CovariantWeakSobolev.tensorCoefficient X b
          (T ⟨k,Nat.lt_succ_of_le hk⟩) a (fun i => w (Fin.cast (rank_eq k) i)) l (coord z) • b l);
      ∃ (Dcov : ∀ k : ℕ, (Z → A) → W k → Z → A),
            (∀ v, Dcov 0 v w₀ = v) ∧
            (∀ (k : ℕ) (v : Z → A) (i : Fin 4) (w : W k) (x : Z),
              Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
                correction k i w (fun a => Dcov k v a x) x) ∧
            ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ),
              ContDiff ℝ ∞ R ∧
              (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
              ∃ (Kc : Set Z) (raw normalized : ℕ → Z → A) (u : Z → A) (n₀ : ℕ),
                IsCompact Kc ∧ Kc ⊆ B ∧
                (∀ n, ContDiff ℝ ∞ (raw n) ∧ HasCompactSupport (raw n) ∧ tsupport (raw n) ⊆ Kc) ∧
                (∀ n, normalized n = fun x => decode.symm (R (decode (raw n x)))) ∧
                (∀ n, ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
                  tsupport (normalized n) ⊆ Kc) ∧
                Continuous u ∧ TendstoUniformly raw u atTop ∧
                ((fun x : Z => u x) =ᵐ[phys.restrict Q] f 0 (Nat.zero_le m) w₀) ∧
                (∀ x ∈ Q, SU (decode (u x))) ∧
                (∀ n ≥ n₀, ∀ x ∈ Q, SU (decode (normalized n x))) ∧
                TendstoUniformlyOn normalized u atTop Q ∧
                ∃ (ordinary : List (Fin 4) → Lp A 2 phys)
                  (rawOrd : List (Fin 4) → ℕ → Lp A 2 phys)
                  (actual : ∀ k : ℕ, W k → Lp A 2 phys)
                  (normNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                  (∀ word, word.length ≤ m →
                    (∀ n, (fun x : Z => rawOrd word n x) =ᵐ[phys] δword word (raw n)) ∧
                    Tendsto (rawOrd word) atTop (nhds (ordinary word))) ∧
                  ∀ k (hk : k ≤ m) (w : W k),
                    ((fun x : Z => actual k w x) =ᵐ[phys.restrict Q] f k hk w) ∧
                    (∀ n, (fun x : Z => normNative k w n x) =ᵐ[phys] Dcov k (normalized n) w) ∧
                    Tendsto (normNative k w) atTop (nhds (actual k w))



private abbrev RegularZ := Model 4
private abbrev RegularEnd := ASDWeightedGauge.EndModel
private abbrev RegularA := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev Word (k : ℕ) := Fin k → Fin 4
private abbrev RegularIndex (r k : ℕ) := Word k × Fin r
private abbrev RegularArray (r k : ℕ) := EuclideanSpace ℝ (RegularIndex r k)
private abbrev unitDirection (i : Fin 4) : RegularZ := EuclideanSpace.single i 1

open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm

open private bounded_density from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests

open private integrable_inner_fields from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

private def inChartConnection {r : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd)
    (c : Fin 4 → Fin r → Fin r → RegularZ → ℝ) (i : Fin 4) (z : RegularZ) :
    RegularEnd →L[ℝ] RegularEnd :=
  ∑ out : Fin r, ∑ j : Fin r,
    c i out j z • (b.coord j).toContinuousLinearMap.smulRight (b out)

private theorem inChartConnection_value {r : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd)
    (c : Fin 4 → Fin r → Fin r → RegularZ → ℝ)
    (i : Fin 4) (z : RegularZ) (x : RegularEnd) :
    inChartConnection b c i z x = ∑ out : Fin r,
      (∑ j : Fin r, c i out j z * b.repr x j) • b out := by
  simp only [inChartConnection, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    smul_smul, Finset.sum_smul]

private theorem inChartConnection_smooth {r : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd)
    (c : Fin 4 → Fin r → Fin r → RegularZ → ℝ) (U : Set RegularZ)
    (hc : ∀ i out j, ContDiffOn ℝ ∞ (c i out j) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (inChartConnection b c i) U := by
  apply contDiffOn_clm_apply.mpr
  intro x
  let enc : RegularEnd ≃ₗᵢ[ℝ] RegularA := (stdOrthonormalBasis ℝ RegularEnd).repr
  let q (z : RegularZ) (out : Fin r) := ∑ j : Fin r, c i out j z * b.repr x j
  have h (out : Fin r) : ContDiffOn ℝ ∞ (fun z => q z out) U := by
    apply ContDiffOn.sum
    intro j _
    exact (hc i out j).mul contDiffOn_const
  have hEucl : ContDiffOn ℝ ∞ (fun z => ∑ out : Fin r, q z out • enc (b out)) U := by
    apply ContDiffOn.sum
    intro out _
    exact (h out).smul (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : RegularZ => enc (b out)) U)
  refine (enc.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hEucl).congr ?_
  intro z _
  rw [inChartConnection_value]
  change (∑ out : Fin r, q z out • b out) = enc.symm (∑ out : Fin r, q z out • enc (b out))
  simp only [map_sum,map_smul,LinearIsometryEquiv.symm_apply_apply]

private def slotRead {r k : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd) (w : Word k) :
    RegularArray r k →L[ℝ] RegularEnd :=
  ∑ l : Fin r, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RegularIndex r k => ℝ)
    (w,l)).smulRight (b l)

private theorem slotRead_value {r k : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd)
    (w : Word k) (d : RegularIndex r k → ℝ) :
    slotRead b w (WithLp.toLp 2 d) = ∑ l, d (w,l) • b l := by
  simp only [slotRead, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem translated_coefficient_memLp
    {U B K : Set RegularZ} (hK : IsCompact K) (hBK : B ⊆ K)
    (x₀ : RegularZ) (hU : (fun x : RegularZ => x₀ + x) '' K ⊆ U) (a : RegularZ → ℝ)
    (ha : ∀ Q : Set RegularZ, IsCompact Q → Q ⊆ U → MemLp a 2 ((volume : Measure RegularZ).restrict Q)) :
    MemLp (fun x : RegularZ => a (x₀ + x)) 2 ((volume : Measure RegularZ).restrict B) := by
  let e := Homeomorph.addLeft x₀
  have he : MeasurePreserving (e : RegularZ → RegularZ) volume volume :=
    measurePreserving_add_left volume x₀
  have hEmb : MeasurableEmbedding (e : RegularZ → RegularZ) := e.measurableEmbedding
  have hM := he.restrict_image_emb hEmb B
  have h : MemLp a 2 (volume.restrict ((fun x : RegularZ => x₀ + x) '' K)) :=
    ha _ (hK.image (continuous_const.add continuous_id)) hU
  exact (h.mono_measure (Measure.restrict_mono (image_mono hBK) le_rfl)).comp_measurePreserving hM

private theorem reconstruct_weighted_slot {r : ℕ} (b : Module.Basis (Fin r) ℝ RegularEnd)
    (enc : RegularEnd ≃ₗᵢ[ℝ] RegularA) {M : Measure RegularZ}
    {f : Fin r → RegularZ → ℝ} (hf : ∀ j, MemLp (f j) 2 M) :
    MemLp (fun x => enc (∑ j : Fin r, f j x • b j)) 2 M := by
  let L (j : Fin r) := (ContinuousLinearMap.id ℝ ℝ).smulRight (b j)
  have hSum : MemLp (fun x => ∑ j : Fin r, L j (f j x)) 2 M :=
    memLp_finsetSum _ (fun j _ => (L j).comp_memLp' (hf j))
  exact enc.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hSum

private theorem translation_fderiv (x₀ z : RegularZ) :
    fderiv ℝ (fun x : RegularZ => x₀ + x) z = ContinuousLinearMap.id ℝ RegularZ :=
  ((hasFDerivAt_id z).const_add x₀).fderiv

private theorem translated_unit_select {P : Type*} [AddCommMonoid P] [Module ℝ P]
    (i : Fin 4) (a : Fin 4 → P) :
    (∑ j : Fin 4, (unitDirection i).ofLp j • a j) = a i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [unitDirection]
  · intro j _ hj
    simp [unitDirection, hj]
  · simp

private theorem real_four_split :
    Nonempty (RegularZ ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × ℂ)) := by
  let N := WithLp 2 (Model 2 × ℂ)
  have hDim : Module.finrank ℝ N = Module.finrank ℝ RegularZ := by
    rw [(WithLp.linearEquiv 2 ℝ (Model 2 × ℂ)).finrank_eq, Module.finrank_prod]
    simp [RegularZ, Model, Complex.finrank_real_complex]
  exact ⟨(stdOrthonormalBasis ℝ RegularZ).repr.trans
    ((stdOrthonormalBasis ℝ N).reindex (finCongr hDim)).repr.symm⟩

private theorem closedBall_in_regular_box (radius : ℝ) (hr : radius < Real.pi) :
    Metric.closedBall (0 : RegularZ) radius ⊆
      {x : RegularZ | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hnorm : ‖x‖ ≤ radius := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hi : |x.ofLp i| < Real.pi := by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le x i).trans hnorm).trans_lt hr
  exact abs_lt.mp hi

private theorem constant_conjugation_smooth (enc : RegularEnd ≃ₗᵢ[ℝ] RegularA)
    {F : RegularZ → RegularEnd →L[ℝ] RegularEnd} {U : Set RegularZ}
    (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun z => enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((F z).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap)) U :=
  contDiffOn_const.clm_comp (hF.clm_comp contDiffOn_const)

private theorem same_coefficient_correction {r k : ℕ}
    (b : Module.Basis (Fin r) ℝ RegularEnd) (enc : RegularEnd ≃ₗᵢ[ℝ] RegularA)
    (mat : Fin r → Fin r → ℝ) (Γ : Fin 4 → Fin 4 → ℝ)
    (w : Word k) (prior : Word k → Fin r → ℝ) (next : Fin r → ℝ) :
    enc (∑ out : Fin r, (next out - (∑ j : Fin r, mat out j * prior w j) +
      ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j * prior (Function.update w l j) out) • b out) =
      enc (∑ out, next out • b out) -
        (enc (∑ out : Fin r, (∑ j : Fin r, mat out j * prior w j) • b out) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j • enc (∑ out, prior (Function.update w l j) out • b out)) := by
  classical
  have hswap : (∑ out : Fin r, (∑ l : Fin k, ∑ j : Fin 4,
        Γ (w l) j * prior (Function.update w l j) out) • b out) =
      ∑ l : Fin k, ∑ j : Fin 4, Γ (w l) j • (∑ out : Fin r, prior (Function.update w l j) out • b out) := by
    simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    exact Finset.sum_comm
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hswap, map_add, map_sub, map_sum, map_smul]
  abel

private theorem restore_weak_covariant_integral {M : Measure RegularZ} {x y c t v dv : RegularZ → RegularA}
    (hx : MemLp x 2 M) (hv : MemLp v 2 M)
    (hy : Integrable (fun z => inner ℝ (y z) (v z)) M)
    (hEq : y =ᵐ[M] fun z => x z - c z)
    (hWeak : (∫ z, inner ℝ (y z) (v z) ∂M) =
        -(∫ z, inner ℝ (t z) (dv z) ∂M)) :
    (∫ z, inner ℝ (x z) (v z) ∂M) =
      -(∫ z, inner ℝ (t z) (dv z) ∂M) + ∫ z, inner ℝ (c z) (v z) ∂M := by
  have hIntX := integrable_inner_fields hx hv
  have hCEq : (fun z => inner ℝ (c z) (v z)) =ᵐ[M]
      fun z => inner ℝ (x z) (v z) - inner ℝ (y z) (v z) := by
    filter_upwards [hEq] with z hz
    rw [hz, inner_sub_left, sub_sub_cancel]
  have hIntC : Integrable (fun z => inner ℝ (c z) (v z)) M :=
    (hIntX.sub hy).congr hCEq.symm
  have hSum : (fun z => inner ℝ (x z) (v z)) =ᵐ[M] fun z =>
      inner ℝ (y z) (v z) + inner ℝ (c z) (v z) := by
    filter_upwards [hEq] with z hz
    rw [hz, inner_sub_left, sub_add_cancel]
  rw [integral_congr_ae hSum, integral_add hy hIntC, hWeak]


section SameRank
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] {Y : M → Type*}
  [∀ q, NormedAddCommGroup (Y q)] [∀ q, InnerProductSpace ℝ (Y q)]
  [TopologicalSpace (TotalSpace RegularEnd Y)] [FiberBundle RegularEnd Y]

private theorem tensor_rank_transport_coefficients
    {k j r : ℕ} (h : k = j)
    (b : Module.Basis (Fin r) ℝ RegularEnd)
    (T : CovariantSobolev.Tensor (n := 4) (V := Y) k)
    (a : M) (w : Word j) (l : Fin r) (z : RegularZ) :
    CovariantWeakSobolev.tensorCoefficient RegularEnd b
      (cast (congrArg (CovariantSobolev.Tensor (n := 4) (V := Y)) h) T) a w l z =
    CovariantWeakSobolev.tensorCoefficient RegularEnd b T a (fun i => w (Fin.cast h i)) l z := by
  cases h
  rfl

private theorem tensor_rank_transport_weak
    {k j r : ℕ} (h : k = j) (g : SmoothMetric (n := 4) M)
    (D : CovariantDerivative (𝓡 4) RegularEnd Y)
    (b : Module.Basis (Fin r) ℝ RegularEnd)
    (T : CovariantSobolev.Tensor (n := 4) (V := Y) k)
    (dT : CovariantSobolev.Tensor (n := 4) (V := Y) (k + 1))
    (hW : CovariantWeakSobolev.WeakCovariantDerivative RegularEnd g D b T dT) :
    CovariantWeakSobolev.WeakCovariantDerivative RegularEnd g D b
      (cast (congrArg (CovariantSobolev.Tensor (n := 4) (V := Y)) h) T)
      (cast (congrArg (CovariantSobolev.Tensor (n := 4) (V := Y))
        (congrArg Nat.succ h)) dT) := by
  cases h
  exact hW

end SameRank

private theorem shift_column_lift {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {v : RegularZ → F} (hv : ContDiff ℝ ∞ v) (x : RegularZ) (i : Fin 4) :
    fderiv ℝ (fun z => L (v z)) x (unitDirection i) =
      L (fderiv ℝ v x (unitDirection i)) := by
  have hw := (L.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun d : RegularZ →L[ℝ] G => d (unitDirection i)) hw

private theorem compact_support_linear_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (v : RegularZ → F) :
    tsupport (fun z => L (v z)) ⊆ tsupport v := by
  apply closure_mono
  intro z hz
  contrapose! hz
  simp only [Function.mem_support, not_not] at hz ⊢
  rw [hz,map_zero]

private theorem transport_regular_weak_by_isometry
    (enc : RegularEnd ≃ₗᵢ[ℝ] RegularA) {B : Set RegularZ} (ρ : RegularZ → ℝ)
    (M : Measure RegularZ) (a : RegularZ → RegularEnd)
    (da : Fin 4 → RegularZ → RegularEnd)
    (hWeak : ∀ i (v : RegularZ → RegularEnd), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ B →
      let dv := fun z => fderiv ℝ v z (unitDirection i) +
        (fderiv ℝ ρ z (unitDirection i) / ρ z) • v z;
      Integrable (fun z => inner ℝ (da i z) (v z)) M ∧
      Integrable (fun z => inner ℝ (a z) (dv z)) M ∧
      (∫ z, inner ℝ (da i z) (v z) ∂M) =
        -(∫ z, inner ℝ (a z) (dv z) ∂M)) :
    ∀ i (v : RegularZ → RegularA), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ B →
      let dv := fun z => fderiv ℝ v z (unitDirection i) +
        (fderiv ℝ ρ z (unitDirection i) / ρ z) • v z;
      Integrable (fun z => inner ℝ (enc (da i z)) (v z)) M ∧
      (∫ z, inner ℝ (enc (da i z)) (v z) ∂M) =
        -(∫ z, inner ℝ (enc (a z)) (dv z) ∂M) := by
  intro i v hv hvK hvB dv
  let L := enc.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let vE : RegularZ → RegularEnd := fun z => L (v z)
  have hSupp : tsupport vE ⊆ tsupport v := compact_support_linear_comp L v
  have hvEC : ContDiff ℝ ∞ vE := L.contDiff.comp hv
  have hvEK : HasCompactSupport vE := hvK.of_isClosed_subset (isClosed_tsupport _) hSupp
  obtain ⟨hL,_,hEq⟩ := hWeak i vE hvEC hvEK (hSupp.trans hvB)
  have hLeft (z : RegularZ) : inner ℝ (enc (da i z)) (v z) = inner ℝ (da i z) (vE z) := by
    rw [← enc.inner_map_map (da i z) (vE z)]
    simp [vE, L]
  have hRight (z : RegularZ) : inner ℝ (enc (a z)) (dv z) =
      inner ℝ (a z) (fderiv ℝ vE z (unitDirection i) +
        (fderiv ℝ ρ z (unitDirection i) / ρ z) • vE z) := by
    rw [show fderiv ℝ vE z (unitDirection i) = L (fderiv ℝ v z (unitDirection i)) from
      shift_column_lift L hv z i]
    change inner ℝ (enc (a z)) (dv z) =
      inner ℝ (a z) (L (fderiv ℝ v z (unitDirection i)) +
        (fderiv ℝ ρ z (unitDirection i) / ρ z) • L (v z))
    rw [← map_smul,← map_add,← enc.inner_map_map (a z)]
    simp [dv,L]
  exact ⟨hL.congr (Eventually.of_forall fun z => (hLeft z).symm), by
    simpa only [hLeft,hRight] using hEq⟩


set_option linter.style.haveILetI false in
set_option maxHeartbeats 3000000 in
theorem the_same_original_maximal_weak_gauge_has_normalized_cores_on_its_actual_regular_charts :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro Z A W w₀ b bdim d δ δword op twoDet SU metric D hGeom a coord nativeDomain U ρ
  let χa := extChartAt (𝓡 4) a
  let x₀ : Z := χa a
  have hCoordDiff : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
  have hNativeOpen : IsOpen nativeDomain := EndTensorChartWeakGreen.chartDomain_isOpen E H a
  have hU : IsOpen U := hNativeOpen.preimage hCoordDiff.continuous
  have hmapU : MapsTo coord U nativeDomain := fun _ hx => hx
  have hSelf : a ∈ χa.source := mem_extChartAt_source a
  have hSelfTarget : x₀ ∈ χa.target := χa.map_source hSelf
  have hSelfEnd : x₀ ∈ nativeDomain := by
    refine ⟨hSelfTarget,?_⟩
    change χa.symm (χa a) ∈ (trivializationAt X Y a).baseSet
    rw [χa.left_inv hSelf]
    exact mem_baseSet_trivializationAt _ _ _
  have hAdjOpen : IsOpen (AdjointTensorChartReadout.chartDomain E S.adjoint a) := by
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    change IsOpen (χa.target ∩ χa.symm ⁻¹' (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
    exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) a)
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet
  have hSelfAdj : x₀ ∈ AdjointTensorChartReadout.chartDomain E S.adjoint a := by
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    refine ⟨hSelfTarget,?_⟩
    change χa.symm (χa a) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
    rw [χa.left_inv hSelf]
    exact mem_baseSet_trivializationAt _ _ _
  have hρSmooth : ContDiffOn ℝ ∞ ρ U :=
    (AdjointCoordinateDensity.density_contDiffOn metric a).comp hCoordDiff.contDiffOn
      (fun z hz => (hmapU hz).1)
  have hρPos : ∀ z ∈ U, 0 < ρ z := fun z hz =>
    AdjointCoordinateDensity.density_pos metric a (coord z) (hmapU hz).1
  constructor
  · have hCommon : IsOpen (U ∩ coord ⁻¹' AdjointTensorChartReadout.chartDomain E S.adjoint a) :=
      hU.inter (hAdjOpen.preimage hCoordDiff.continuous)
    have hx : coord (0 : Z) = x₀ := add_zero x₀
    have hMem : (0 : Z) ∈ U ∩ coord ⁻¹' AdjointTensorChartReadout.chartDomain E S.adjoint a := by
      change coord 0 ∈ nativeDomain ∧ coord 0 ∈ AdjointTensorChartReadout.chartDomain E S.adjoint a
      rw [hx]
      exact ⟨hSelfEnd,hSelfAdj⟩
    obtain ⟨s,hs,hsU⟩ := Metric.mem_nhds_iff.mp (hCommon.mem_nhds hMem)
    let r₀ := min (s / 2) (Real.pi / 2)
    have hr : 0 < r₀ := lt_min (half_pos hs) (half_pos Real.pi_pos)
    have hrπ : r₀ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hrs : r₀ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
    exact ⟨r₀,hr,hrπ,(Metric.closedBall_subset_ball hrs).trans hsU⟩
  let enc : X ≃ₗᵢ[ℝ] A := (stdOrthonormalBasis ℝ X).repr
  let coeff (i : Fin 4) (o j : Fin bdim) (z : Z) :=
    CovariantWeakSobolev.connectionCoefficient X D.val b a i o j (coord z)
  let F := inChartConnection b coeff
  have hCoeff (i : Fin 4) (o j : Fin bdim) : ContDiffOn ℝ ∞ (coeff i o j) U :=
    (EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn E H
      S.reference.val.val D a b i o j).comp hCoordDiff.contDiffOn hmapU
  have hF (i : Fin 4) : ContDiffOn ℝ ∞ (F i) U :=
    inChartConnection_smooth b coeff U hCoeff i
  have hFval (i : Fin 4) (z : Z) (x : X) :
      F i z x = ∑ out : Fin bdim, (∑ j : Fin bdim, coeff i out j z * b.repr x j) • b out :=
    inChartConnection_value b coeff i z x
  refine ⟨enc,F,hF,hFval,?_⟩
  intro decode C Γ correction radius radius₀ hRadius hπ hClosed h₀ hLess B Q phys m uGauge jets T hm hT rank_eq f
  let shell := Metric.closedBall (0 : Z) radius
  have hB : IsOpen B := Metric.isOpen_ball
  have hShell : IsCompact shell := isCompact_closedBall _ _
  have hBSub : B ⊆ shell := Metric.ball_subset_closedBall
  have hBU : B ⊆ U := hBSub.trans hClosed
  have hClose : closure B ⊆ shell := closure_minimal hBSub Metric.isClosed_closedBall
  have hK : IsCompact (closure B) := hShell.of_isClosed_subset isClosed_closure hClose
  have hQU : Q ⊆ B := Metric.closedBall_subset_ball hLess
  let ρbar : Z → ℝ := fun z => if z ∈ U then ρ z else 1
  have hρbar_eq : Set.EqOn ρbar ρ U := fun z hz => ite_eq_left hz
  have hρbar_diff : ContDiffOn ℝ ∞ ρbar U := hρSmooth.congr hρbar_eq
  have hρbar_pos : ∀ z ∈ U, 0 < ρbar z := by
    intro z hz
    rw [hρbar_eq hz]
    exact hρPos z hz
  have hρbar_meas : Measurable ρbar :=
    hρSmooth.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  let mass := ((volume : Measure Z).restrict B).withDensity (fun z => ENNReal.ofReal (ρbar z))
  have hMass : phys = mass := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
    exact congrArg ENNReal.ofReal (hρbar_eq (hBU hz)).symm
  rw [hMass]
  obtain ⟨upper,hUpper,hMassUpper⟩ := bounded_density B ρbar hB hK
    (hρbar_diff.continuousOn.mono (hClose.trans hClosed))
  haveI : IsFiniteMeasure (volume.restrict B : Measure Z) :=
    isFiniteMeasure_restrict.mpr (measure_lt_top_of_subset hBSub (hShell.measure_lt_top (μ := (volume : Measure Z))).ne).ne
  haveI : IsFiniteMeasure mass := by
    refine ⟨(hMassUpper univ).trans_lt ?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hUpper.lt_top (measure_lt_top (volume.restrict B) univ)
  have hInB : ∀ᵐ z ∂mass, z ∈ B :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hB.measurableSet)
  have hC (i : Fin 4) : ContDiffOn ℝ ∞ (C i) U := constant_conjugation_smooth enc (hF i)
  have hΓ : ContDiffOn ℝ ∞ Γ U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro l
    exact (EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H metric a l i j).comp
      hCoordDiff.contDiffOn hmapU
  let ea := (Homeomorph.addLeft x₀).toOpenPartialHomeomorph
  let e := ea.restrOpen U hU
  have hESource : e.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    simp [ea]
  have hE : (e : Z → Z) = coord := rfl
  have hEDiff : ContDiffOn ℝ ∞ (fun z : Z => e z) e.source := by
    rw [hE]
    exact hCoordDiff.contDiffOn
  have hESymm : ContDiffOn ℝ ∞ (fun z : Z => e.symm z) e.target := by
    change ContDiffOn ℝ ∞ (fun z : Z => -x₀ + z) e.target
    exact (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun z : Z => -x₀ + z)).contDiffOn
  have hEClosed : closure B ⊆ e.source := by
    rw [hESource]
    exact hClose.trans hClosed
  have hEImage : (e : Z → Z) '' closure B ⊆ nativeDomain := by
    rw [hE]
    exact image_subset_iff.mpr (hClose.trans hClosed)
  let tensorAt (k : ℕ) (hk : k ≤ m) : CovariantSobolev.Tensor (n := 4) (V := Y) k :=
    cast (congrArg (CovariantSobolev.Tensor (n := 4) (V := Y)) (rank_eq k))
      (T ⟨k,Nat.lt_succ_of_le hk⟩)
  have hWeak (k : ℕ) (hk : k < m) :
      CovariantWeakSobolev.WeakCovariantDerivative X metric D.val b (tensorAt k hk.le)
        (tensorAt (k+1) (Nat.succ_le_of_lt hk)) := by
    let j : Fin m := ⟨k,hk⟩
    have hW := hT.2.1 j
    exact tensor_rank_transport_weak (rank_eq k) metric D.val b (T j.castSucc) (T j.succ) hW
  let readCoeff (k : ℕ) (hk : k ≤ m) (w : W k) (l : Fin bdim) (x : Z) :=
    CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk) a w l (coord x)
  have hRead (k : ℕ) (hk : k ≤ m) (w : W k) (x : Z) :
    f k hk w x = enc (∑ l : Fin bdim, readCoeff k hk w l x • b l) := by
    apply congrArg enc
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (fun s : ℝ => s • b l)
    exact (tensor_rank_transport_coefficients (rank_eq k) b
      (T ⟨k,Nat.lt_succ_of_le hk⟩) a w l (coord x)).symm
  have hLoc (k : ℕ) (hk : k ≤ m) (w : W k) (l : Fin bdim) :
      CovariantWeakSobolev.LocallyL2 nativeDomain
        (CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk) a w l) := by
    by_cases hlt : k < m
    · exact (hWeak k hlt).1 a w l
    · have he : k = m := le_antisymm hk (Nat.le_of_not_gt hlt)
      subst k
      have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hm
      cases m with
      | zero => exact (Nat.lt_irrefl _ hmpos).elim
      | succ k => exact (hWeak k (Nat.lt_succ_self k)).2.1 a w l
  have hMem (k : ℕ) (hk : k ≤ m) (w : W k) : MemLp (f k hk w) 2 mass := by
    have hScal (l : Fin bdim) : MemLp (readCoeff k hk w l) 2 (volume.restrict B) :=
      translated_coefficient_memLp hShell hBSub x₀ (image_subset_iff.mpr hClosed) _
        (hLoc k hk w l)
    have hM : MemLp (fun x => enc (∑ l : Fin bdim, readCoeff k hk w l x • b l)) 2
        (volume.restrict B) := reconstruct_weighted_slot b enc hScal
    exact (hM.of_measure_le_smul hUpper hMassUpper).ae_eq (Eventually.of_forall fun x => (hRead k hk w x).symm)
  let Tlp (k : ℕ) (w : W k) : Lp A 2 mass :=
    if hk : k ≤ m then (hMem k hk w).toLp (f k hk w) else 0
  have hStored (k : ℕ) (hk : k ≤ m) (w : W k) :
      (fun x => Tlp k w x) =ᵐ[mass] f k hk w := by
    simp only [Tlp,dite_eq_left hk]
    exact (hMem k hk w).coeFn_toLp


  have hTests (k : ℕ) (hk : k < m) (i : Fin 4) (w : W k) (v : Z → A)
      (hv : ContDiff ℝ ∞ v) (hvK : HasCompactSupport v) (hvB : tsupport v ⊆ B) :
      let δphys := fun z => δ v i z + (fderiv ℝ ρbar z (d i) / ρbar z) • v z;
      (∫ z, inner ℝ (Tlp (k+1) (Fin.cons i w) z) (v z) ∂mass) =
        -(∫ z, inner ℝ (Tlp k w z) (δphys z) ∂mass) +
          ∫ z, inner ℝ (correction k i w (fun a => Tlp k a z) z) (v z) ∂mass := by
    intro δphys
    let ar : Z → RegularArray bdim k := fun y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.tensorCoefficient X b (tensorAt k hk.le) a γ.1 γ.2 y
    let dar : Fin 4 → Z → RegularArray bdim k := fun i y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient X metric D.val b (tensorAt k hk.le)
        (tensorAt (k+1) (Nat.succ_le_of_lt hk)) a i γ.1 γ.2 y
    let uE : Z → X := fun z => slotRead b w (ar (coord z))
    let duE : Fin 4 → Z → X := fun j z => slotRead b w (dar j (coord z))
    have hh := OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests.the_original_weak_covariant_tensors_have_their_actual_density_chart_identity
      S k a (tensorAt k hk.le) (tensorAt (k+1) (Nat.succ_le_of_lt hk)) (hWeak k hk)
      e B hB hK hEClosed hEImage hEDiff hESymm (fun _ => slotRead b w) contDiffOn_const
      ρbar (hESource.symm ▸ hρbar_diff) (hESource.symm ▸ hρbar_pos)
    have hRaw := hh.2.2.2.2.2.2.2
    have hCoordDerivative (z : Z) :
        fderiv ℝ (fun x : Z => coord x) z = ContinuousLinearMap.id ℝ Z :=
      translation_fderiv x₀ z
    have hTest : ∀ j (v : Z → X), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
        let dv := fun z => fderiv ℝ v z (d j) + (fderiv ℝ ρbar z (d j) / ρbar z) • v z;
        Integrable (fun z => inner ℝ (duE j z) (v z)) mass ∧
        Integrable (fun z => inner ℝ (uE z) (dv z)) mass ∧
        (∫ z, inner ℝ (duE j z) (v z) ∂mass) =
          -(∫ z, inner ℝ (uE z) (dv z) ∂mass) := by
      intro j v hs hK hSupp dv
      let fromChart (z : Z) : X := slotRead b w (∑ l : Fin 4,
        ((fderiv ℝ (fun x : Z => coord x) z) (unitDirection j)).ofLp l • dar l (coord z))
      have hFromChart : fromChart = duE j := by
        funext z
        change slotRead b w (∑ l : Fin 4,
          ((fderiv ℝ (fun x : Z => coord x) z) (unitDirection j)).ofLp l • dar l (coord z)) =
          slotRead b w (dar j (coord z))
        rw [hCoordDerivative z,ContinuousLinearMap.id_apply]
        exact congrArg (slotRead b w) (translated_unit_select j (fun l => dar l (coord z)))
      have hn := hRaw j v hs hK hSupp
      have hn' : Integrable (fun z => inner ℝ (fromChart z) (v z)) mass ∧
          Integrable (fun z => inner ℝ (uE z) (dv z)) mass ∧
          (∫ z, inner ℝ (fromChart z) (v z) ∂mass) =
            -(∫ z, inner ℝ (uE z) (dv z) ∂mass) := by
        simpa only [fromChart,uE,ar,dar,hE,fderiv_const_apply,zero_apply,zero_add] using hn
      rw [hFromChart] at hn'
      exact hn'
    have hUvalue (z : Z) : enc (uE z) = f k hk.le w z := by
      rw [hRead k hk.le w z]
      apply congrArg enc
      exact slotRead_value b w _
    have hCvalue (z : Z) :
        C i z (f k hk.le w z) =
          enc (∑ out : Fin bdim, (∑ j : Fin bdim,
            coeff i out j z * readCoeff k hk.le w j z) • b out) := by
      rw [hRead k hk.le w z]
      change enc (F i z (enc.symm (enc (∑ j : Fin bdim, readCoeff k hk.le w j z • b j)))) = _
      rw [enc.symm_apply_apply,hFval]
      have hrepr (j : Fin bdim) :
          b.repr (∑ l : Fin bdim, readCoeff k hk.le w l z • b l) j = readCoeff k hk.le w j z :=
        congrFun (b.repr_sum_self (fun l : Fin bdim => readCoeff k hk.le w l z)) j
      simp only [hrepr]
    have hDvalue (z : Z) : enc (duE i z) = f (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) z -
        correction k i w (fun a => f k hk.le a z) z := by
      conv_lhs => rw [show duE i z = slotRead b w (dar i (coord z)) from rfl, slotRead_value]
      change enc (∑ out : Fin bdim, CovariantWeakSobolev.weakPartialCoefficient X metric D.val b
        (tensorAt k hk.le) (tensorAt (k+1) (Nat.succ_le_of_lt hk)) a i w out (coord z) • b out) = _
      change _ = f (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) z -
        (C i z (f k hk.le w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • f k hk.le (Function.update w l j) z)
      rw [hCvalue]
      simp only [hRead]
      exact same_coefficient_correction b enc (fun out j => coeff i out j z)
        (fun a j => Γ z i a j) w (fun a j => readCoeff k hk.le a j z)
        (fun out => readCoeff (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w) out z)
    obtain ⟨hIntY,hIbp⟩ := transport_regular_weak_by_isometry enc ρbar mass uE duE hTest
      i v hv hvK hvB
    have hAePrev : ∀ᵐ z ∂mass, ∀ a : W k, Tlp k a z = f k hk.le a z :=
      ae_all_iff.mpr (fun a => hStored k hk.le a)
    have hAeDiff : (fun z => enc (duE i z)) =ᵐ[mass] fun z =>
        Tlp (k+1) (Fin.cons i w) z - correction k i w (fun a => Tlp k a z) z := by
      filter_upwards [hAePrev,hStored (k+1) (Nat.succ_le_of_lt hk) (Fin.cons i w)] with z hp hn
      rw [hDvalue z,hn]
      have hpf : (fun a => Tlp k a z) = fun a => f k hk.le a z := funext hp
      rw [hpf]
    have hSameWeak : (∫ z, inner ℝ (enc (duE i z)) (v z) ∂mass) =
        -(∫ z, inner ℝ (Tlp k w z) (δphys z) ∂mass) := by
      apply hIbp.trans
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hStored k hk.le w] with z hz
      rw [hUvalue z, hz]
    have hvLp : MemLp v 2 mass := hv.continuous.memLp_of_hasCompactSupport hvK
    exact restore_weak_covariant_integral (Lp.memLp (Tlp (k+1) (Fin.cons i w)))
      hvLp hIntY hAeDiff hSameWeak
  have hGaugeRank : tensorAt 0 (Nat.zero_le m) = ASDWeightedGauge.gaugeTensor E uGauge := by
    change T 0 = ASDWeightedGauge.gaugeTensor E uGauge
    exact hT.1
  have hSUread (z : Z) (hz : z ∈ U) : SU (decode (f 0 (Nat.zero_le m) w₀ z)) := by
    let q := χa.symm (coord z)
    let tr := trivializationAt X Y a
    have hq : q ∈ tr.baseSet := (hmapU hz).2
    let y : Y q := (uGauge.map q).toContinuousLinearMap
    let eqv := tr.continuousLinearEquivAt ℝ q hq
    have hv : f 0 (Nat.zero_le m) w₀ z = enc (eqv y) := by
      rw [hRead 0 (Nat.zero_le m) w₀ z]
      apply congrArg enc
      change (∑ j : Fin bdim, CovariantWeakSobolev.tensorCoefficient X b
        (tensorAt 0 (Nat.zero_le m)) a w₀ j (coord z) • b j) = eqv y
      rw [hGaugeRank]
      exact b.sum_repr (eqv y)
    let eF := H.unitaryFrame a q hq
    have hOp (v : V) : op (eqv y) v = eF (uGauge.map q (eF.symm v)) := by
      have hs := H.frame_conjugation a q hq y
      exact congrArg (fun L : V →L[ℂ] V => L v) hs
    have hSUframe := actual_su_in_unitary_frame eF (E.bundle.determinant q.val)
      (E.bundle.determinant_nonzero q.val) (uGauge.map q)
      (uGauge.hermitian q) (uGauge.determinant q)
    have hDec : decode (f 0 (Nat.zero_le m) w₀ z) = eqv y := by
      rw [hv]
      exact enc.symm_apply_apply _
    rw [hDec]
    refine ⟨?_,?_⟩
    · intro v w
      rw [hOp v,hOp w]
      exact hSUframe.1 v w
    · intro v w
      rw [hOp v,hOp w]
      exact hSUframe.2 v w
  have hGaugeSU : ∀ᵐ z ∂mass.restrict Q, SU (decode (Tlp 0 w₀ z)) := by
    filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : Z) radius₀).measurableSet,
      ae_restrict_of_ae (s := Q) (hStored 0 (Nat.zero_le m) w₀)] with z hz hq
    rw [hq]
    exact hSUread z (hBU (hQU hz))
  obtain ⟨split⟩ := real_four_split
  let Gr : Subgroup ((Z ≃ₗᵢ[ℝ] Z) × (A ≃ₗᵢ[ℝ] A)) := ⊥
  have hGr (g : Gr) : g.val = 1 := Subgroup.mem_bot.mp g.property
  letI : Subsingleton Gr := ⟨fun a b => Subtype.ext ((hGr a).trans (hGr b).symm)⟩
  letI : Fintype Gr := Fintype.ofSubsingleton 1
  have hGr1 (g : Gr) (z : Z) : g.val.1 z = z := by rw [hGr]; rfl
  have hGrInv (g : Gr) (z : Z) : g.val.1.symm z = z := by rw [hGr]; rfl
  have hGr2 (g : Gr) (a : A) : g.val.2 a = a := by rw [hGr]; rfl
  let deck : Gr → V ≃ₗᵢ[ℂ] V := fun _ => LinearIsometryEquiv.refl ℂ V
  have hDeckSU (g : Gr) : SU ((ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
      (deck g).toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hId (v : V) :
      op ((ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
        (deck g).toContinuousLinearEquiv.toContinuousLinearMap) v = v := by
      change (ASDAdjoint.FrobeniusEnd.operatorEquiv V)
        ((ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
          (deck g).toContinuousLinearEquiv.toContinuousLinearMap) v = v
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    exact ⟨fun v w => by rw [hId,hId],fun v w => by rw [hId,hId]⟩
  have hDeck (g : Gr) (x : A) : decode (g.val.2 x) =
      (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
        ((deck g).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((op (decode x)).comp (deck g).symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
    rw [hGr2]
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv V).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  obtain ⟨Dcov,hD0,hDnext,P,R,χ,hR,hFormula,Kc,raw,normalized,u,n₀,hKc,hKcB,
    hRaw,hNormEq,hNorm,hu,huLim,_,hUactual,hUSU,hNormSU,hNormLim,ordinary,rawOrd,
    actual,normNative,hOrd,hActual⟩ :=
    OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore.the_original_end_weak_jets_have_one_strong_normalized_local_gauge_core
      Gr radius hRadius (closedBall_in_regular_box radius hπ) split Q
      (isCompact_closedBall (0 : Z) radius₀) hQU (fun g z hz => by rw [hGr1]; exact hz)
      ρbar hρbar_meas (hρbar_diff.mono hBU) (hρbar_diff.continuousOn.mono hClosed)
      (fun z hz => hρbar_pos z (hClosed hz)) (fun g z hz => by rw [hGr1])
      U hU hClosed C Γ hC hΓ m Tlp
      (fun g => Eventually.of_forall fun z => by
        change g.val.2 (Tlp 0 w₀ (g.val.1.symm z)) = Tlp 0 w₀ z
        rw [hGrInv,hGr2])
      (fun k hk i w v hv => hTests k hk i w v hv.1 hv.2.1 (hv.2.2.trans sdiff_subset))
      hm ⟨radius₀,h₀,hLess,rfl⟩ decode deck hDeckSU hDeck hGaugeSU
  refine ⟨Dcov,hD0,hDnext,P,R,χ,hR,hFormula,Kc,raw,normalized,u,n₀,hKc,hKcB,
    fun n => ⟨(hRaw n).1,(hRaw n).2.1,(hRaw n).2.2.1⟩,
    hNormEq,fun n => ⟨(hNorm n).1,(hNorm n).2.1,(hNorm n).2.2.1⟩,
    hu,huLim,hUactual.trans (ae_restrict_of_ae (s := Q) (hStored 0 (Nat.zero_le m) w₀)),
    hUSU,hNormSU,hNormLim,ordinary,rawOrd,actual,normNative,hOrd,?_⟩
  intro k hk w
  obtain ⟨hs,hReadNorm,hLim⟩ := hActual k hk w
  exact ⟨hs.trans (ae_restrict_of_ae (s := Q) (hStored k hk w)),hReadNorm,hLim⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
