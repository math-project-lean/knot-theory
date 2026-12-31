import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesControlTheirValueAndJetByScalarCurlDivEnergy

private theorem squared_norm_of_read
    {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} {f : P → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [hq, real_inner_self_eq_norm_sq]

private theorem squared_norm_of_graph
    {P E J : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {μ : Measure P} {f : P → E} {j : P → J}
    (hf : MemLp f 2 μ) (hj : MemLp j 2 μ) :
    ‖(WithLp.toLp 2 (hf.toLp f, hj.toLp j) :
        WithLp 2 (Lp E 2 μ × Lp J 2 μ))‖ ^ 2 =
      (∫ q, ‖f q‖ ^ 2 ∂μ) + (∫ q, ‖j q‖ ^ 2 ∂μ) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (squared_norm_of_read hf) (squared_norm_of_read hj)

private theorem graph_estimates_as_integrals
    {P E J : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {μ : Measure P} {f : P → E} {j : P → J}
    (hf : MemLp f 2 μ) (hj : MemLp j 2 μ)
    {D δ t energy : ℝ}
    (hEnergy : t ^ 2 = energy)
    (hGraph : ‖(WithLp.toLp 2 (hf.toLp f, hj.toLp j) :
        WithLp 2 (Lp E 2 μ × Lp J 2 μ))‖ ≤ D * t)
    (hGap : δ * ‖hf.toLp f‖ ^ 2 ≤ energy) :
    δ * (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ energy ∧
    (∫ q, ‖f q‖ ^ 2 ∂μ) + (∫ q, ‖j q‖ ^ 2 ∂μ) ≤ D ^ 2 * energy := by
  constructor
  · rw [← squared_norm_of_read hf]
    exact hGap
  · calc
      _ = ‖(WithLp.toLp 2 (hf.toLp f, hj.toLp j) :
            WithLp 2 (Lp E 2 μ × Lp J 2 μ))‖ ^ 2 :=
        (squared_norm_of_graph hf hj).symm
      _ ≤ (D * t) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hGraph)).2 hGraph
      _ = D ^ 2 * energy := by rw [mul_pow, hEnergy]

private theorem projected_rows_are_square_integrable
    {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} (r : P → E) (d : P → ℝ)
    (z : WithLp 2 (Lp E 2 μ × Lp ℝ 2 μ))
    (h : ∀ᵐ q ∂μ, (WithLp.ofLp z).1 q = r q ∧ (WithLp.ofLp z).2 q = d q) :
    MemLp r 2 μ ∧ MemLp d 2 μ := by
  have hr : (WithLp.ofLp z).1 =ᵐ[μ] r := by
    filter_upwards [h] with q hq
    exact hq.1
  have hd : (WithLp.ofLp z).2 =ᵐ[μ] d := by
    filter_upwards [h] with q hq
    exact hq.2
  exact ⟨(memLp_congr_ae hr).mp (Lp.memLp _), (memLp_congr_ae hd).mp (Lp.memLp _)⟩

private theorem coordinate_read
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {f : P → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 μ) (i : ι) :
    MemLp (fun q => f q i) 2 μ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp_memLp' hf

private theorem coordinate_integrals
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {f : P → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 μ) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) = ∑ i, ∫ q, f q i ^ 2 ∂μ := by
  have hInt (i : ι) : Integrable (fun q => f q i ^ 2) μ :=
    (coordinate_read hf i).integrable_sq
  calc
    _ = ∫ q, ∑ i, f q i ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => EuclideanSpace.real_norm_sq_eq (f q))
    _ = _ := integral_finsetSum _ (fun i _ => hInt i)

private theorem coordinate_integral_le
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {f : P → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 μ) (i : ι) :
    (∫ q, f q i ^ 2 ∂μ) ≤ ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [coordinate_integrals hf]
  exact Finset.single_le_sum
    (f := fun k => ∫ q, f q k ^ 2 ∂μ)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)

private theorem split_energy
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {r : P → EuclideanSpace ℝ ι} {d : P → ℝ}
    (hr : MemLp r 2 μ) (hd : MemLp d 2 μ) :
    Integrable (fun q => ‖r q‖ ^ 2 + d q ^ 2) μ ∧
    (∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ) =
      (∑ i, ∫ q, r q i ^ 2 ∂μ) + (∫ q, d q ^ 2 ∂μ) ∧
    (∀ i, (∫ q, r q i ^ 2 ∂μ) ≤ ∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ) := by
  have hR : Integrable (fun q => ‖r q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  have hD : Integrable (fun q => d q ^ 2) μ := hd.integrable_sq
  have hSplit :
      (∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ) =
        (∫ q, ‖r q‖ ^ 2 ∂μ) + (∫ q, d q ^ 2 ∂μ) :=
    integral_add hR hD
  refine ⟨hR.add hD, ?_, ?_⟩
  · rw [hSplit, coordinate_integrals hr]
  · intro i
    rw [hSplit]
    exact (coordinate_integral_le hr i).trans
      (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

private theorem component_bounds
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ]
    {μ : Measure P} {f : P → EuclideanSpace ℝ ι}
    {j : P → EuclideanSpace ℝ κ}
    (hf : MemLp f 2 μ) (hj : MemLp j 2 μ)
    {δ D energy : ℝ} (hδ : 0 < δ)
    (hGap : δ * (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ energy)
    (hFull : (∫ q, ‖f q‖ ^ 2 ∂μ) + (∫ q, ‖j q‖ ^ 2 ∂μ) ≤ D ^ 2 * energy) :
    (∀ i, δ * (∫ q, f q i ^ 2 ∂μ) ≤ energy) ∧
    (∀ k, (∫ q, j q k ^ 2 ∂μ) ≤ D ^ 2 * energy) := by
  constructor
  · intro i
    exact (mul_le_mul_of_nonneg_left (coordinate_integral_le hf i) hδ.le).trans hGap
  · intro k
    have hPos : 0 ≤ ∫ q, ‖f q‖ ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    exact (coordinate_integral_le hj k).trans
      ((le_add_of_nonneg_left hPos).trans hFull)

private theorem scalar_norm_of_representative
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (u : Lp ℝ 2 μ) (f : P → ℝ)
    (hu : ∀ᵐ q ∂μ, u q = f q) :
    (∫ q, f q ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with q hq
  rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem sum_of_representative_norms
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {f : P → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 μ)
    (U : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = f q i) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 := by
  calc
    _ = ∑ i, ∫ q, f q i ^ 2 ∂μ := coordinate_integrals hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact scalar_norm_of_representative (U i) (fun q => f q i) (hU i)

private theorem transfer_gap_to_scalar_norms
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    {μ : Measure P} {f r : P → EuclideanSpace ℝ ι} {d : P → ℝ}
    (hf : MemLp f 2 μ) (hr : MemLp r 2 μ) (hd : MemLp d 2 μ)
    {D δ jetEnergy : ℝ}
    (hGap : δ * (∫ q, ‖f q‖ ^ 2 ∂μ) ≤
      ∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ)
    (hFull : (∫ q, ‖f q‖ ^ 2 ∂μ) + jetEnergy ≤
      D ^ 2 * (∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ))
    (U R : ι → Lp ℝ 2 μ)
    (hU : ∀ i, ∀ᵐ q ∂μ, U i q = f q i)
    (hR : ∀ i, ∀ᵐ q ∂μ, R i q = r q i) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 ∧
    (∫ q, ‖r q‖ ^ 2 ∂μ) = ∑ i, ‖R i‖ ^ 2 ∧
    (∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ) =
      (∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ) ∧
    δ * (∑ i, ‖U i‖ ^ 2) ≤
      (∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ) ∧
    (∑ i, ‖U i‖ ^ 2) + jetEnergy ≤
      D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ)) := by
  have hValue := sum_of_representative_norms hf U hU
  have hCurl := sum_of_representative_norms hr R hR
  have hCurlInt : Integrable (fun q => ‖r q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  have hRows :
      (∫ q, ‖r q‖ ^ 2 + d q ^ 2 ∂μ) =
        (∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ) := by
    calc
      _ = (∫ q, ‖r q‖ ^ 2 ∂μ) + (∫ q, d q ^ 2 ∂μ) :=
        integral_add hCurlInt hd.integrable_sq
      _ = _ := by rw [hCurl]
  refine ⟨hValue, hCurl, hRows, ?_, ?_⟩
  · rw [← hValue, ← hRows]
    exact hGap
  · rw [← hValue, ← hRows]
    exact hFull

private theorem scalar_graph_estimate
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ]
    {μ : Measure P} {j : P → EuclideanSpace ℝ κ} {d : P → ℝ}
    (hj : MemLp j 2 μ)
    {D δ : ℝ} (U R : ι → Lp ℝ 2 μ)
    (hValue : δ * (∑ i, ‖U i‖ ^ 2) ≤
      (∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ))
    (hGraph : (∑ i, ‖U i‖ ^ 2) + (∫ q, ‖j q‖ ^ 2 ∂μ) ≤
      D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, d q ^ 2 ∂μ)))
    (J : κ → Lp ℝ 2 μ) (W : Lp ℝ 2 μ)
    (hJ : ∀ k, ∀ᵐ q ∂μ, J k q = j q k)
    (hW : ∀ᵐ q ∂μ, W q = d q) :
    (∫ q, ‖j q‖ ^ 2 ∂μ) = (∑ k, ‖J k‖ ^ 2) ∧
    (∫ q, d q ^ 2 ∂μ) = ‖W‖ ^ 2 ∧
    δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
    (∑ i, ‖U i‖ ^ 2) + (∑ k, ‖J k‖ ^ 2) ≤
      D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) := by
  have hJet := sum_of_representative_norms hj J hJ
  have hDiv := scalar_norm_of_representative W d hW
  refine ⟨hJet, hDiv, ?_, ?_⟩
  · rw [← hDiv]
    exact hValue
  · rw [← hJet, ← hDiv]
    exact hGraph

theorem physical_slices_control_their_value_and_jet_by_scalar_curl_div_energy :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let rot := fun (a : F) (q : P) =>
      let j := readJet a q
      (WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L)
    let div := fun (a : F) (q : P) => -(∑ i : Fin 3, readJet a q (i,i))
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        MemLp (rot a) 2 μ ∧ MemLp (div a) 2 μ ∧
        (∀ i : Fin 3, MemLp (fun q => readZero a q i) 2 μ) ∧
        (∀ i : Fin 3, MemLp (fun q => rot a q i) 2 μ) ∧
        (∀ ij : Fin 3 × Fin 3, MemLp (fun q => readJet a q ij) 2 μ) ∧
        δ * (∫ q, ‖readZero a q‖ ^ 2 ∂μ) ≤
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        Integrable (fun q => ‖rot a q‖ ^ 2 + div a q ^ 2) μ ∧
        (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
          (∑ i : Fin 3, ∫ q, rot a q i ^ 2 ∂μ) + (∫ q, div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i : Fin 3, ∫ q, readZero a q i ^ 2 ∂μ ∧
        (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = ∑ ij : Fin 3 × Fin 3, ∫ q, readJet a q ij ^ 2 ∂μ ∧
        (∀ i : Fin 3, δ * (∫ q, readZero a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∀ ij : Fin 3 × Fin 3, (∫ q, readJet a q ij ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ)) ∧
        (∀ i : Fin 3, (∫ q, rot a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        ∀ U R : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 ∂μ) = ∑ i, ‖R i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          (∑ i, ‖U i‖ ^ 2) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ)) ∧
          ∀ (J : Fin 3 × Fin 3 → Lp ℝ 2 μ) (W : Lp ℝ 2 μ),
            (∀ ij, ∀ᵐ q ∂μ, J ij q = readJet a q ij) →
            (∀ᵐ q ∂μ, W q = div a q) →
            (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = (∑ ij, ‖J ij‖ ^ 2) ∧
            (∫ q, div a q ^ 2 ∂μ) = ‖W‖ ^ 2 ∧
            δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
            (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖J ij‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) := by
  intro K n hnPos hn P μ g e Dref L V F T readZero readJet rot div
  obtain ⟨Q, D, δ, hD, hδ, _, _, _, _, hSlice⟩ :=
    OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap.the_same_bounded_physical_slices_have_their_actual_closed_graph_gap
      K n hnPos hn
  refine ⟨D, δ, hD, hδ, ?_⟩
  intro a ha h₀ h₁ hBound
  obtain ⟨x, _, _, _, _, hRows, hEnergy, hNorm, hGap⟩ :=
    hSlice a ha h₀ h₁ hBound
  have hRead : ∀ᵐ q ∂μ,
      (WithLp.ofLp (Q x)).1 q = rot a q ∧
      (WithLp.ofLp (Q x)).2 q = div a q := hRows
  obtain ⟨hRot, hDiv⟩ :=
    projected_rows_are_square_integrable (rot a) (div a) (Q x) hRead
  let energy := ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ
  have hE : ‖Q x‖ ^ 2 = energy := hEnergy
  have hG : δ * ‖h₀.toLp (readZero a)‖ ^ 2 ≤ energy := hGap
  have hN :
      ‖(WithLp.toLp 2 (h₀.toLp (readZero a), h₁.toLp (readJet a)) :
        WithLp 2 (Lp L 2 μ × Lp V 2 μ))‖ ≤ D * ‖Q x‖ := hNorm
  obtain ⟨hValue, hGraph⟩ :=
    graph_estimates_as_integrals h₀ h₁ hE hN hG
  obtain ⟨hInt, hSplit, hRotI⟩ := split_energy hRot hDiv
  obtain ⟨hValueI, hJetI⟩ :=
    component_bounds h₀ h₁ hδ hValue hGraph
  refine ⟨hRot, hDiv, coordinate_read h₀, coordinate_read hRot,
    coordinate_read h₁, hValue, hGraph, hInt, hSplit,
    coordinate_integrals h₀, coordinate_integrals h₁,
    hValueI, hJetI, hRotI, ?_⟩
  intro U R hU hR
  obtain ⟨hUeq, hReq, hBoth, hScalarGap, hScalarGraph⟩ :=
    transfer_gap_to_scalar_norms h₀ hRot hDiv hValue hGraph U R hU hR
  refine ⟨hUeq, hReq, hBoth, hScalarGap, hScalarGraph, ?_⟩
  exact scalar_graph_estimate (d := div a) h₁ U R hScalarGap hScalarGraph

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let rot := fun (a : F) (q : P) =>
      let j := readJet a q
      (WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L)
    let div := fun (a : F) (q : P) => -(∑ i : Fin 3, readJet a q (i,i))
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        MemLp (readZero a) 2 μ → MemLp (readJet a) 2 μ →
        (∃ A : ℝ, ∀ q : P, ‖readZero a q‖ ≤ A) →
        MemLp (rot a) 2 μ ∧ MemLp (div a) 2 μ ∧
        (∀ i : Fin 3, MemLp (fun q => readZero a q i) 2 μ) ∧
        (∀ i : Fin 3, MemLp (fun q => rot a q i) 2 μ) ∧
        (∀ ij : Fin 3 × Fin 3, MemLp (fun q => readJet a q ij) 2 μ) ∧
        δ * (∫ q, ‖readZero a q‖ ^ 2 ∂μ) ≤
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        Integrable (fun q => ‖rot a q‖ ^ 2 + div a q ^ 2) μ ∧
        (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
          (∑ i : Fin 3, ∫ q, rot a q i ^ 2 ∂μ) + (∫ q, div a q ^ 2 ∂μ) ∧
        (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i : Fin 3, ∫ q, readZero a q i ^ 2 ∂μ ∧
        (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = ∑ ij : Fin 3 × Fin 3, ∫ q, readJet a q ij ^ 2 ∂μ ∧
        (∀ i : Fin 3, δ * (∫ q, readZero a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        (∀ ij : Fin 3 × Fin 3, (∫ q, readJet a q ij ^ 2 ∂μ) ≤
          D ^ 2 * (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ)) ∧
        (∀ i : Fin 3, (∫ q, rot a q i ^ 2 ∂μ) ≤
          ∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) ∧
        ∀ U R : Fin 3 → Lp ℝ 2 μ,
          (∀ i, ∀ᵐ q ∂μ, U i q = readZero a q i) →
          (∀ i, ∀ᵐ q ∂μ, R i q = rot a q i) →
          (∫ q, ‖readZero a q‖ ^ 2 ∂μ) = ∑ i, ‖U i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 ∂μ) = ∑ i, ‖R i‖ ^ 2 ∧
          (∫ q, ‖rot a q‖ ^ 2 + div a q ^ 2 ∂μ) =
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤
            (∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ) ∧
          (∑ i, ‖U i‖ ^ 2) + (∫ q, ‖readJet a q‖ ^ 2 ∂μ) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + (∫ q, div a q ^ 2 ∂μ)) ∧
          ∀ (J : Fin 3 × Fin 3 → Lp ℝ 2 μ) (W : Lp ℝ 2 μ),
            (∀ ij, ∀ᵐ q ∂μ, J ij q = readJet a q ij) →
            (∀ᵐ q ∂μ, W q = div a q) →
            (∫ q, ‖readJet a q‖ ^ 2 ∂μ) = (∑ ij, ‖J ij‖ ^ 2) ∧
            (∫ q, div a q ^ 2 ∂μ) = ‖W‖ ^ 2 ∧
            δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
            (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖J ij‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) := physical_slices_control_their_value_and_jet_by_scalar_curl_div_energy

end KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalSlicesControlTheirValueAndJetByScalarCurlDivEnergy
