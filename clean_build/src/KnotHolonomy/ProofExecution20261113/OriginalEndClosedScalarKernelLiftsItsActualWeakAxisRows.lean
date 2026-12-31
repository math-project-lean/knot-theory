import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelLiftsItsActualWeakAxisRows

set_option linter.unusedVariables false in
def ExpectedWholeB2403 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) =>
      (![v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ x : X, (∀ᵐ q ∂μ, (∀ i : Fin 3, curl (jet x q) i = 0) ∧ div (jet x q) = 0) →
      ∀ (c : Circle) (R₁ : ℝ), 0 < R₁ → R₁ ≤ innerRadius K →
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R₁
        let O := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisCoordinateRegion K (R₁ / 2) c
        let ν := (volume : Measure L).restrict O
        let Φ₁ := fun z : L => tubeMap K (tubeSourceCover n (A.symm z))
        IsOpen O → IsCompact (closure O) → closure O ⊆ W →
        ∃ (off : ∀ z ∈ O, (A.symm z).2 ≠ 0 → Φ₁ z ∉ range K) (u : Lp L 2 ν),
          (∀ᵐ z ∂ν, ∀ (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0),
            let q : P := ⟨Φ₁ z,off z hz hnz⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,L) (𝓡 3) Φ₁ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
            ∀ i : Fin 3, u z i =
              ∑ j : Fin 3, value x q j * g.tensor q (J (basis i)) (e q j)) ∧
          ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            (∀ i j : Fin 3,
              (∫ z, (u z j * fderiv ℝ φ z (basis i) -
                      u z i * fderiv ℝ φ z (basis j)) ∂ν) = 0) ∧
            (∫ z, ∑ i : Fin 3, u z i * fderiv ℝ φ z (basis i) ∂ν) = 0

open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
  (the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates)
open OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy
  (the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy)
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open private physicalDerivative from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
open private coordinates covectorJet flatJet l2_norm_cover from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
open private spatialRows spatialRows_apply coefficient_fderiv from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Rows := WithLp 2 (E3 × ℝ)
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K

private theorem norm_restrict_le {A B : Type*} [MeasurableSpace A] [NormedAddCommGroup B]
    {μ : Measure A} {f : A → B} (hf : MemLp f 2 μ) (S : Set A) :
    ‖(hf.restrict S).toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem memLp_comp_linear {A B C : Type*} [MeasurableSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} (L : B →L[ℝ] C) {f : A → B} (hf : MemLp f 2 μ) :
    MemLp (L ∘ f) 2 μ ∧
    ∀ hg : MemLp (L ∘ f) 2 μ, hg.toLp (L ∘ f) = L.compLpL 2 μ (hf.toLp f) := by
  have hEq : L.compLpL 2 μ (hf.toLp f) =ᵐ[μ] L ∘ f := by
    filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp] with x h1 h2
    simpa only [Function.comp_apply, h2] using h1
  refine ⟨(memLp_congr_ae hEq).mp (Lp.memLp (L.compLpL 2 μ (hf.toLp f))), ?_⟩
  intro hg
  exact Lp.ext (hg.coeFn_toLp.trans hEq.symm)

private theorem transfer_ae {K : Representative} {ν : Measure E3} {μ : Measure (P3 K)}
    {Φ : E3 → S3} {Q : Set (P3 K)} {n : ℕ}
    (hΦ : AEMeasurable Φ ν)
    (hMap : Measure.map Φ ν = (n : ℝ≥0∞) •
      Measure.map (Subtype.val : P3 K → S3) (μ.restrict Q))
    {p : P3 K → Prop} (hp : ∀ᵐ q ∂μ, p q) :
    ∀ᵐ z ∂ν, ∀ hz : Φ z ∉ range K, p ⟨Φ z,hz⟩ := by
  let inc : P3 K → S3 := Subtype.val
  have hEmb : MeasurableEmbedding inc :=
    MeasurableEmbedding.subtype_coe (KnotHolonomy.Family.KnotComplement.complement_isOpen K).measurableSet
  apply ae_of_ae_map hΦ (p := fun y => ∀ hy : y ∉ range K, p ⟨y,hy⟩)
  rw [hMap]
  apply Measure.ae_smul_measure _ _
  apply hEmb.ae_map_iff.mpr
  filter_upwards [ae_restrict_of_ae hp] with q hq
  intro _
  exact hq

private theorem covector_coordinate_expansion (K : Representative) {n : ℝ} (hn : n ≠ 0)
    (q : P3 K) (a : TangentSpace (𝓡 3) q →L[ℝ] ℝ) (v : TangentSpace (𝓡 3) q) :
    a v = ∑ j : Fin 3, a (patchedConeFrame K n 1 q j) *
      (BoundaryConeMetric.metric K n hn).tensor q v (patchedConeFrame K n 1 q j) := by
  calc
    _ = a (∑ j : Fin 3,
        ((BoundaryConeMetric.metric K n hn).tensor q v (patchedConeFrame K n 1 q j)) •
          patchedConeFrame K n 1 q j) := by
      apply congrArg a
      calc
        _ = ∑ j : Fin 3, patchedConeCoframe K n 1 q j v • patchedConeFrame K n 1 q j :=
          (patchedConeFrame_expansion K hn 1 q v).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          rw [patchedConeCoframe, patchedConeFlat_apply]
          exact patchedConeInner_symmetric K n q _ _
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem l2_distance_bound {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {ν : Measure E3} {U : Set A} {f g : E3 → E3} {x y : A → E3}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    {n : ℝ} (hn : 0 ≤ n)
    (hInt : (∫ z, ‖f z - g z‖ ^ 2 ∂ν) = n * (∫ q in U, ‖x q - y q‖ ^ 2 ∂μ)) :
    dist (hf.toLp f) (hg.toLp g) ≤ Real.sqrt n * dist (hx.toLp x) (hy.toLp y) := by
  rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub hf hg, ← MemLp.toLp_sub hx hy]
  rw [l2_norm_cover (hf.sub hg) ((hx.sub hy).restrict U) hn hInt]
  exact mul_le_mul_of_nonneg_left (norm_restrict_le (hx.sub hy) U) (Real.sqrt_nonneg _)

private theorem seq_of_l2_distance {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompleteSpace B] {f : ℕ → A} {g : ℕ → B} {x : A} {D : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hD : 0 < D)
    (h : ∀ j k, dist (g j) (g k) ≤ D * dist (f j) (f k)) :
    ∃ y, Tendsto g atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε / D) (div_pos hε hD)
  refine ⟨k, fun j hj l hl => (h j l).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hD).mp (hk j hj l hl)

private theorem flatJet_agrees {O : Set E3} (hO : IsOpen O)
    {f : E3 → E3} (hf : ContDiff ℝ ∞ f) {α : E3 → E3 →L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α O) (h : EqOn f (coordinates α) O)
    {z : E3} (hz : z ∈ O) : flatJet f z = covectorJet α z := by
  apply PiLp.ext
  intro ij
  let ev : E3 →L[ℝ] ℝ := EuclideanSpace.proj ij.2
  have hfro := (ev.hasFDerivAt.comp z ((hf.differentiable (by simp) z).hasFDerivAt)).fderiv
  have heq : (fun x => f x ij.2) =ᶠ[𝓝 z] fun x => α x (b3 ij.2) := by
    filter_upwards [hO.mem_nhds hz] with x hx
    exact congrArg (fun w : E3 => w ij.2) (h hx)
  have hαDiff := ((hα z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ f z (b3 ij.1) ij.2 = fderiv ℝ α z (b3 ij.1) (b3 ij.2)
  calc
    _ = fderiv ℝ (fun x => f x ij.2) z (b3 ij.1) :=
      (DFunLike.congr_fun hfro _).symm
    _ = _ := by
      rw [heq.fderiv_eq, coefficient_fderiv hαDiff]

private theorem integral_pairing {μ : Measure E3} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (L : A →L[ℝ] ℝ)
    {f : E3 → A} {g : E3 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => L (f z) * g z) μ ∧
      (∫ z, L (f z) * g z ∂μ) = ⟪L.compLpL 2 μ (hf.toLp f), hg.toLp g⟫_ℝ := by
  have hPair : (fun z => ⟪(L.compLpL 2 μ (hf.toLp f)) z, (hg.toLp g) z⟫_ℝ)
      =ᵐ[μ] fun z => L (f z) * g z := by
    filter_upwards [L.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp, hg.coeFn_toLp] with z hL h₁ h₂
    rw [hL, h₁, h₂, Real.inner_apply]
  exact ⟨(L2.integrable_inner _ _).congr hPair, (integral_congr_ae hPair).symm.trans (L2.inner_def _ _).symm⟩

private theorem pairing_limit {μ : Measure E3} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (L : A →L[ℝ] ℝ)
    {f : ℕ → E3 → A} {u : E3 → A} {g : E3 → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 (hu.toLp u))) :
    Tendsto (fun k => ∫ z, L (f k z) * g z ∂μ) atTop (𝓝 (∫ z, L (u z) * g z ∂μ)) := by
  simp only [fun k => (integral_pairing L (hf k) hg).2, (integral_pairing L hu hg).2]
  have hL := ((L.compLpL (p := (2 : ℝ≥0∞)) (μ := μ)).continuous.tendsto (hu.toLp u)).comp h
  exact hL.inner tendsto_const_nhds

private def curlProj (i : Fin 3) : Rows →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.fst ℝ E3 ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).toContinuousLinearMap)

private def traceProj : Rows →L[ℝ] ℝ :=
  -((ContinuousLinearMap.snd ℝ E3 ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).toContinuousLinearMap)

private theorem trace_proj_rows (v : J3) : traceProj (spatialRows v) = ∑ i : Fin 3, v (i,i) := by
  rw [spatialRows_apply]
  change -(-(∑ i : Fin 3, v (i,i))) = _
  exact neg_neg _

private def skewProj (i j : Fin 3) : Rows →L[ℝ] ℝ :=
  (![![0, curlProj 2, -curlProj 1], ![-curlProj 2, 0, curlProj 0],
      ![curlProj 1, -curlProj 0, 0]] : Fin 3 → Fin 3 → Rows →L[ℝ] ℝ) i j

private theorem skew_proj_rows (i j : Fin 3) (v : J3) :
    skewProj i j (spatialRows v) = v (i,j) - v (j,i) := by
  rw [spatialRows_apply]
  fin_cases i <;> fin_cases j <;>
    simp [skewProj, curlProj]

private theorem scalar_plateau_ibp {O : Set E3} {f φ : E3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (v : E3) :
    (∫ z in O, f z * fderiv ℝ φ z v ∂(volume : Measure E3)) =
      -(∫ z in O, fderiv ℝ f z v * φ z ∂(volume : Measure E3)) := by
  have hdφ : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφC : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    hφC.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hφO h)), _root_.zero_apply, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hφO h)), mul_zero])]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E3)) (f := φ) (g := f) (v := v)
    ((hdφ.mul hf.continuous).integrable_of_hasCompactSupport hdφC.mul_right)
    ((hφ.continuous.mul hdf).integrable_of_hasCompactSupport hφC.mul_right)
    ((hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hφC.mul_right)
    (fun z _ => hφ.differentiable (by simp) z) (fun z _ => hf.differentiable (by simp) z)
  simpa only [neg_neg, mul_comm] using congrArg Neg.neg h.symm

private theorem weak_rows_of_smooth_limit {O : Set E3} {w : ℕ → E3 → E3}
    (hw : ∀ k, ContDiff ℝ ∞ (w k))
    {u : Lp E3 2 ((volume : Measure E3).restrict O)}
    (hv : ∀ k, MemLp (w k) 2 ((volume : Measure E3).restrict O))
    (hτ : ∀ k, MemLp (spatialRows ∘ flatJet (w k)) 2 ((volume : Measure E3).restrict O))
    (hU : Tendsto (fun k => (hv k).toLp (w k)) atTop (𝓝 u))
    (hRows : Tendsto (fun k => (hτ k).toLp (spatialRows ∘ flatJet (w k))) atTop (𝓝 0)) :
    ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∀ i j : Fin 3,
        (∫ z in O, (u z j * fderiv ℝ φ z (b3 i) - u z i * fderiv ℝ φ z (b3 j))
          ∂(volume : Measure E3)) = 0) ∧
      (∫ z in O, ∑ i : Fin 3, u z i * fderiv ℝ φ z (b3 i) ∂(volume : Measure E3)) = 0 := by
  intro φ hφ hφC hφO
  let ν := (volume : Measure E3).restrict O
  let d (i : Fin 3) (z : E3) := fderiv ℝ φ z (b3 i)
  let τ (k : ℕ) := spatialRows ∘ flatJet (w k)
  have hφLp : MemLp φ 2 ν := hφ.continuous.memLp_of_hasCompactSupport hφC
  have hd (i : Fin 3) : MemLp (d i) 2 ν := by
    have hdc : Continuous (d i) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hdc.memLp_of_hasCompactSupport
      (hφC.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (b3 i)))
  have hu := Lp.memLp u
  have hUL : Tendsto (fun k => (hv k).toLp (w k)) atTop (𝓝 (hu.toLp u)) := by
    rwa [Lp.toLp_coeFn]
  have hpLim (i j : Fin 3) :
      Tendsto (fun k => ∫ z, (w k z j) * d i z ∂ν) atTop (𝓝 (∫ z, u z j * d i z ∂ν)) :=
    pairing_limit (EuclideanSpace.proj j) hv hu (hd i) hUL
  have hZero : MemLp (fun _ : E3 => (0 : Rows)) 2 ν := MemLp.zero
  have hZeroLp : hZero.toLp (fun _ => 0) = 0 := MemLp.toLp_zero hZero
  have hRowLimit (L : Rows →L[ℝ] ℝ) :
      Tendsto (fun k => ∫ z, L (τ k z) * φ z ∂ν) atTop (𝓝 0) := by
    have hz : Tendsto (fun k => (hτ k).toLp (τ k)) atTop (𝓝 (hZero.toLp (fun _ => 0))) := by
      rwa [hZeroLp]
    have h := pairing_limit L hτ hZero hφLp hz
    change Tendsto (fun k => ∫ z, L (τ k z) * φ z ∂ν) atTop
      (𝓝 (∫ z, L 0 * φ z ∂ν)) at h
    simpa only [map_zero, zero_mul, integral_zero] using h
  have hIBP (k : ℕ) (i j : Fin 3) :
      (∫ z, w k z j * d i z ∂ν) = -(∫ z, flatJet (w k) z (i,j) * φ z ∂ν) := by
    let ev : E3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfj : ContDiff ℝ ∞ (fun z => w k z j) := ev.contDiff.comp (hw k)
    have hDiff (z : E3) : fderiv ℝ (fun z => w k z j) z (b3 i) = flatJet (w k) z (i,j) :=
      DFunLike.congr_fun (ev.hasFDerivAt.comp z (((hw k).differentiable (by simp) z).hasFDerivAt)).fderiv _
    simpa only [hDiff] using scalar_plateau_ibp hfj hφ hφC hφO (b3 i)
  have hIntMul (f : E3 → ℝ) (hf : Continuous f) : Integrable (fun z => f z * φ z) ν :=
    (hf.mul hφ.continuous).integrable_of_hasCompactSupport hφC.mul_left
  have hIntDer (k : ℕ) (i j : Fin 3) :
      Integrable (fun z => flatJet (w k) z (i,j) * φ z) ν := by
    apply hIntMul
    exact (PiLp.continuous_apply 2 _ j).comp
      (((hw k).continuous_fderiv (by simp)).clm_apply continuous_const)
  constructor
  · intro i j
    have hLim := (hpLim i j).sub (hpLim j i)
    have hIBPSeq : (fun k => (∫ z, w k z j * d i z ∂ν) - ∫ z, w k z i * d j z ∂ν) =
        fun k => -(∫ z, skewProj i j (τ k z) * φ z ∂ν) := by
      funext k
      rw [hIBP k i j, hIBP k j i]
      simp only [τ, comp_apply, skew_proj_rows, sub_mul]
      rw [integral_sub (hIntDer k i j) (hIntDer k j i)]
      ring
    have hLimZero : Tendsto (fun k =>
        (∫ z, w k z j * d i z ∂ν) - ∫ z, w k z i * d j z ∂ν) atTop (𝓝 0) := by
      rw [hIBPSeq]
      simpa only [neg_zero] using (hRowLimit (skewProj i j)).neg
    have hI : Integrable (fun z => u z j * d i z) ν := (integral_pairing (EuclideanSpace.proj j) hu (hd i)).1
    have hJ : Integrable (fun z => u z i * d j z) ν := (integral_pairing (EuclideanSpace.proj i) hu (hd j)).1
    change (∫ z, u z j * d i z - u z i * d j z ∂ν) = 0
    rw [integral_sub hI hJ]
    exact tendsto_nhds_unique hLim hLimZero
  · have hLim := tendsto_finsetSum Finset.univ (fun i _ => hpLim i i)
    have hIBPSeq : (fun k => ∑ i : Fin 3, ∫ z, w k z i * d i z ∂ν) =
        fun k => -(∫ z, traceProj (τ k z) * φ z ∂ν) := by
      funext k
      simp only [τ, comp_apply, trace_proj_rows, Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => hIntDer k i i)]
      simp only [hIBP, Finset.sum_neg_distrib]
    have hLimZero : Tendsto (fun k => ∑ i : Fin 3, ∫ z, w k z i * d i z ∂ν) atTop (𝓝 0) := by
      rw [hIBPSeq]
      simpa only [neg_zero] using (hRowLimit traceProj).neg
    have hI (i : Fin 3) : Integrable (fun z => u z i * d i z) ν :=
      (integral_pairing (EuclideanSpace.proj i) hu (hd i)).1
    change (∫ z, ∑ i : Fin 3, u z i * d i z ∂ν) = 0
    rw [integral_finsetSum _ (fun i _ => hI i)]
    exact tendsto_nhds_unique hLim hLimZero

set_option maxHeartbeats 14000000 in
theorem the_original_end_closed_scalar_kernel_lifts_its_actual_weak_axis_rows :
    ExpectedWholeB2403 := by
  classical
  intro K n hnPos hn P μ g e Dref L V H H₁ WGraph E F T Φ R liftOnAxis readZero readJet Core
    graph X value jet curl div basis x hKernel c R₁ hR hInner A W O ν Φ₁ hO hOC hOW
  let νW := (volume : Measure L).restrict W
  let Up := W ∩ {z : L | (A.symm z).2 ≠ 0}
  let Q := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisPlateauRegion K R₁ c
  let U := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisRegion K (R₁ / 2) c
  have hOW' : O ⊆ W := subset_closure.trans hOW
  have hνW : ν ≤ νW := Measure.restrict_mono hOW' le_rfl
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  obtain ⟨_, hOpenUp, hAvoid, _, _, hΦMeas, hOffAxis, hMap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hnPos hn c R₁ hR hInner
  let off (z : L) (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0) : Φ₁ z ∉ range K :=
    hAvoid z ⟨hOW' hz,hnz⟩
  have hUpAeW : ∀ᵐ z ∂νW, z ∈ Up := by
    change ∀ᵐ z ∂((volume : Measure L).restrict W), z ∈ Up
    rw [hOffAxis]
    exact ae_restrict_mem hOpenUp.measurableSet
  have hUpAe : ∀ᵐ z ∂ν, z ∈ Up := ae_mono hνW hUpAeW
  have hOae : ∀ᵐ z ∂ν, z ∈ O := ae_restrict_mem hO.measurableSet
  obtain ⟨_, _, _, _, _, hDense, _⟩ :=
    the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnPos hn
  obtain ⟨a, ha⟩ := hDense x
  obtain ⟨S, _, w, hS, _, _, hw, hDistSq⟩ :=
    the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates K n hnPos hn
      c R₁ hR hInner hO hOC hOW
  have hwSmooth (k : ℕ) := (hw (a k)).1
  have hValues (k : ℕ) (z : L) (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0)
      (hp : Φ₁ z ∉ range K) (i : Fin 3) :
      w (a k) z i = (a k).val ⟨Φ₁ z,hp⟩ (physicalDerivative K n c z hp (basis i)) :=
    (hw (a k)).2.2.1 z hz hnz hp i
  choose hwv hwf hwBound using fun k : ℕ => (hw (a k)).2.2.2
  let hWV (k : ℕ) := (hwv k).restrict O
  let hWJ (k : ℕ) : MemLp (flatJet (w (a k))) 2 ν := (hwf k).restrict O
  let wLp (k : ℕ) := (hWV k).toLp (w (a k))
  let valLp (k : ℕ) := (a k).property.2.2.1.toLp (readZero (a k).val)
  let jetLp (k : ℕ) := (a k).property.2.2.2.toLp (readJet (a k).val)
  have hVal : Tendsto valLp atTop (𝓝 (value x)) :=
    (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).continuous).continuousAt.tendsto.comp ha
  have hJet : Tendsto jetLp atTop (𝓝 (jet x)) :=
    (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).continuous).continuousAt.tendsto.comp ha
  have hDist (k l : ℕ) : dist (wLp k) (wLp l) ≤ Real.sqrt (n : ℝ) * dist (valLp k) (valLp l) :=
    l2_distance_bound (hWV k) (hWV l) (a k).property.2.2.1 (a l).property.2.2.1
      hnReal.le (hDistSq (a k) (a l))
  obtain ⟨u, hu⟩ := seq_of_l2_distance hVal (Real.sqrt_pos.2 hnReal) hDist
  refine ⟨off, u, ?_, ?_⟩
  · obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hVal).exists_seq_tendsto_ae
    obtain ⟨t, ht, htae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hu.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
    have hValRead : ∀ᵐ q ∂μ, ∀ k, valLp k q = readZero (a k).val q :=
      ae_all_iff.mpr (fun k => (a k).property.2.2.1.coeFn_toLp)
    have hPhysVal : ∀ᵐ q ∂μ,
        Tendsto (fun k => readZero (a (s (t k))).val q) atTop (𝓝 (value x q)) := by
      filter_upwards [hsae, hValRead] with q hq hRead
      have h := hq.comp ht.tendsto_atTop
      change Tendsto (fun k => valLp (s (t k)) q) atTop (𝓝 (value x q)) at h
      simpa only [hRead] using h
    have hVia : ∀ᵐ z ∂ν, ∀ hp : Φ₁ z ∉ range K,
        Tendsto (fun k => readZero (a (s (t k))).val ⟨Φ₁ z,hp⟩) atTop (𝓝 (value x ⟨Φ₁ z,hp⟩)) :=
      ae_mono hνW (transfer_ae hΦMeas hMap hPhysVal)
    have hwRead : ∀ᵐ z ∂ν, ∀ k, wLp k z = w (a k) z :=
      ae_all_iff.mpr (fun k => (hWV k).coeFn_toLp)
    filter_upwards [htae, hVia, hwRead] with z hzLim hzVia hzRead
    intro hz hnz q J i
    let hp := off z hz hnz
    let eval (r : L) := ∑ j : Fin 3, r j * g.tensor q (J (basis i)) (e q j)
    have hEval : Continuous eval := continuous_finsetSum _ (fun j _ =>
      (PiLp.continuous_apply 2 _ j).mul continuous_const)
    have hPhysicalLim := (hEval.tendsto (value x q)).comp (hzVia hp)
    have hCoordLim : Tendsto (fun k => wLp (s (t k)) z i) atTop (𝓝 (u z i)) :=
      ((PiLp.continuous_apply 2 _ i).tendsto (u z)).comp hzLim
    have hSeq (k : ℕ) : (wLp (s (t k)) z) i = eval (readZero (a (s (t k))).val q) := by
      rw [hzRead, hValues (s (t k)) z hz hnz hp i]
      exact covector_coordinate_expansion K hn q ((a (s (t k))).val q) (J (basis i))
    have hCoordLim' : Tendsto (fun k => eval (readZero (a (s (t k))).val q)) atTop (𝓝 (u z i)) := by
      rw [show (fun k => eval (readZero (a (s (t k))).val q)) =
        (fun k => wLp (s (t k)) z i) from (funext hSeq).symm]
      exact hCoordLim
    exact tendsto_nhds_unique hCoordLim' hPhysicalLim
  · let PL := spatialRows.compLpL (μ := μ) (p := (2 : ℝ≥0∞))
    have hKer : PL (jet x) = 0 := by
      apply Lp.ext
      filter_upwards [spatialRows.coeFn_compLpL (jet x), hKernel, Lp.coeFn_zero (E := Rows) (p := (2 : ℝ≥0∞)) (μ := μ)]
        with q hRow hq hZero
      change (spatialRows.compLpL 2 μ (jet x)) q = (0 : Lp Rows 2 μ) q
      rw [hRow, hZero, spatialRows_apply]
      have hc : (WithLp.toLp 2 (curl (jet x q)) : L) = 0 := by
        apply PiLp.ext
        exact hq.1
      change WithLp.toLp 2 ((WithLp.toLp 2 (curl (jet x q)) : L), div (jet x q)) = 0
      rw [hc, hq.2]
      rfl
    have hRowPhysical : Tendsto (fun k => PL (jetLp k)) atTop (𝓝 0) := by
      rw [← hKer]
      exact (PL.continuous.tendsto (jet x)).comp hJet
    let τ (k : ℕ) := spatialRows ∘ flatJet (w (a k))
    let hτ (k : ℕ) : MemLp (τ k) 2 ν := (memLp_comp_linear spatialRows (hWJ k)).1
    have hτBound (k : ℕ) : ‖(hτ k).toLp (τ k)‖ ≤ Real.sqrt (n : ℝ) * ‖PL (jetLp k)‖ := by
      obtain ⟨α, hα, hNative, _, _, _, _, hRows, _, _, hRowsInt, _⟩ :=
        the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy K n hnPos hn (a k).val
          (a k).property.1 (a k).property.2.1 (a k).property.2.2.1 (a k).property.2.2.2
          c R₁ hR hInner
      have hValEq : EqOn (w (a k)) (coordinates α) O := by
        refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure L)) ?_ hO
          (hwSmooth k).continuous.continuousOn ?_
        · filter_upwards [hOae, hUpAe] with z hz hUp
          obtain ⟨hp, hpValue, _⟩ := hNative z hUp
          apply PiLp.ext
          intro i
          exact (hValues k z hz hUp.2 hp i).trans ((hpValue (basis i)).symm)
        · have hCoord : ContDiffOn ℝ ∞ (coordinates α) O := by
            apply contDiffOn_piLp'
            intro i
            exact (hα.mono hOW').clm_apply contDiffOn_const
          exact hCoord.continuousOn
      let G := spatialRows ∘ covectorJet α
      let B := spatialRows ∘ readJet (a k).val
      have hG : MemLp G 2 νW := by
        change MemLp (fun z : L => spatialRows (covectorJet α z)) 2 νW
        simp_rw [spatialRows_apply]
        exact hRows
      have hB : MemLp B 2 μ := (memLp_comp_linear spatialRows (a k).property.2.2.2).1
      have hInt : (∫ z, ‖G z‖ ^ 2 ∂νW) = (n : ℝ) * (∫ q in Q, ‖B q‖ ^ 2 ∂μ) := by
        dsimp only [G, B, comp_apply]
        simp_rw [spatialRows_apply]
        exact hRowsInt
      have hMatch : τ k =ᵐ[ν] G := by
        filter_upwards [hOae] with z hz
        exact congrArg spatialRows (flatJet_agrees hO (hwSmooth k) (hα.mono hOW') hValEq hz)
      have hGν : MemLp G 2 ν := hG.mono_measure hνW
      calc
        ‖(hτ k).toLp (τ k)‖ = ‖hGν.toLp G‖ := congrArg norm (MemLp.toLp_congr _ _ hMatch)
        _ ≤ ‖hG.toLp G‖ := by
          rw [Lp.norm_toLp, Lp.norm_toLp]
          exact ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_measure G hνW)
        _ = Real.sqrt (n : ℝ) * ‖(hB.restrict Q).toLp B‖ :=
          l2_norm_cover hG (hB.restrict Q) hnReal.le hInt
        _ ≤ Real.sqrt (n : ℝ) * ‖PL (jetLp k)‖ := by
          rw [← (memLp_comp_linear spatialRows (a k).property.2.2.2).2 hB]
          exact mul_le_mul_of_nonneg_left (norm_restrict_le hB Q) (Real.sqrt_nonneg _)
    have hτLimit : Tendsto (fun k => (hτ k).toLp (τ k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) hτBound
      simpa only [norm_zero, mul_zero] using hRowPhysical.norm.const_mul (Real.sqrt (n : ℝ))
    exact weak_rows_of_smooth_limit hwSmooth hWV hτ hu hτLimit

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelLiftsItsActualWeakAxisRows
