import KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle

open KnotHolonomy.ProofExecution20261113.OriginalFourSpareOrdersGiveTheSameGlobalPointwiseBoundAndTail
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
open private metricFrame_identities from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalFourSpareSlotsAlreadyControlTheActualCenterTangents

universe u

/- Multiplying back by the actual weight does not increase a slot.
We use this only on the regular complement, where the inverse is defined. -/
private theorem restore_weight_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1)
    (y : F) (B : ℝ) (hy : ‖w⁻¹ • y‖ ≤ B) :
    ‖y‖ ≤ B := by
  have hid : w • (w⁻¹ • y) = y := by
    rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  calc
    ‖y‖ = ‖w • (w⁻¹ • y)‖ := congrArg norm hid.symm
    _ = w * ‖w⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hw.le]
    _ ≤ ‖w⁻¹ • y‖ := mul_le_of_le_one_left (norm_nonneg _) hw'
    _ ≤ B := hy

/- Work with a single chart norm on the cover. The norm here is the
operator norm of the curried bilinear form, not a norm on base tangents. -/
private theorem diagonal_upper_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X →L[ℝ] ℝ)
    (D : ℝ) (hD : ‖T‖ ≤ D) (v : X) :
    T v v ≤ D * ‖v‖ ^ 2 := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have h₁ : ‖T v‖ ≤ D * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD hv)
  have h₂ : ‖T v v‖ ≤ ‖T v‖ * ‖v‖ := (T v).le_opNorm v
  calc
    T v v ≤ ‖T v v‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ‖T v‖ * ‖v‖ := h₂
    _ ≤ D * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right h₁ hv
    _ = D * ‖v‖ ^ 2 := by rw [sq, mul_assoc]

private theorem eventual_norm_upper_bound
    {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    (f : X → Y) (hf : Continuous f) (x : X) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ D := by
  refine ⟨‖f x‖ + 1, le_add_of_nonneg_left (norm_nonneg (f x)), ?_⟩
  have hlt : ‖f x‖ < ‖f x‖ + 1 := lt_add_one _
  have hev : ∀ᶠ z in 𝓝 x, ‖f z‖ < ‖f x‖ + 1 :=
    hf.norm.continuousAt.eventually (gt_mem_nhds hlt)
  exact hev.mono (fun _ hz => hz.le)

private theorem local_cover_diagonal_upper_bound
    (gc : SmoothMetric (n := 4) (Model 4)) (x : Model 4) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ z in 𝓝 x, ∀ v : Model 4,
      originalCoverMetricLinear gc z v v ≤ D * ‖v‖ ^ 2 := by
  let T := originalCoverMetricLinear gc
  have hcT : Continuous T := (original_cover_metric_linear_smooth gc).continuous
  obtain ⟨D, hD, hev⟩ := eventual_norm_upper_bound
    (Y := Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) T hcT x
  refine ⟨D, hD, ?_⟩
  filter_upwards [hev] with z hz
  exact diagonal_upper_bound (T z) D hz

/- Parseval gives an individual estimate without any choice of a new
orthonormal frame. The same D works for lengths because D is at least 1. -/
private theorem parseval_coordinate_bound
    (c : Fin 4 → ℝ) (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hdiag : (∑ j : Fin 4, c j * c j) ≤ D * r ^ 2) :
    ∀ i : Fin 4, |c i| ≤ D * r := by
  intro i
  have h₀ : 0 ≤ D := zero_le_one.trans hD
  have h₁ : D ≤ D ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right h₀ hD
  have h₂ : c i * c i ≤ ∑ j : Fin 4, c j * c j :=
    Finset.single_le_sum (f := fun j => c j * c j)
      (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ i)
  have hs : |c i| ^ 2 ≤ (D * r) ^ 2 := by
    calc
      |c i| ^ 2 = c i * c i := by rw [sq_abs, sq]
      _ ≤ D * r ^ 2 := h₂.trans hdiag
      _ ≤ D ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = (D * r) ^ 2 := (mul_pow _ _ _).symm
  exact le_of_sq_le_sq hs (mul_nonneg h₀ hr)

/- Four coefficients suffice. This estimate takes place in one fixed
target fibre. No trivialization across distinct base points is involved. -/
private theorem four_term_sum_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Fin 4 → F) (c : Fin 4 → ℝ)
    (B D r : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hy : ∀ i, ‖y i‖ ≤ B) (hc : ∀ i, |c i| ≤ D * r) :
    ‖∑ i : Fin 4, c i • y i‖ ≤ (4 * B * D) * r := by
  have hterm (i : Fin 4) : ‖c i • y i‖ ≤ D * r * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc i) (hy i) (norm_nonneg _) (mul_nonneg hD hr)
  calc
    ‖∑ i : Fin 4, c i • y i‖ ≤ ∑ i : Fin 4, ‖c i • y i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, D * r * B :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = 4 * (D * r * B) := by simp
    _ = (4 * B * D) * r := by ring

private theorem reconstructed_one_form_bound
    {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : X [×1]→L[ℝ] F)
    (e : Fin 4 → X) (c : Fin 4 → ℝ)
    (w : X) (hw : w = ∑ i : Fin 4, c i • e i)
    (B D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hb : ∀ i, ‖a ![e i]‖ ≤ B)
    (hdiag : (∑ j : Fin 4, c j * c j) ≤ D * r ^ 2) :
    ‖a ![w]‖ ≤ (4 * B * D) * r := by
  let A := continuousMultilinearCurryFin1 ℝ X F a
  have hval (v : X) : A v = a ![v] := by
    change a (Fin.snoc 0 v) = _
    congr 1
    funext i
    fin_cases i
    rfl
  have hsum : a ![w] = ∑ i : Fin 4, c i • A (e i) := by
    rw [← hval, hw, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_smul A (c i) (e i)
  have hslot (i : Fin 4) : ‖A (e i)‖ ≤ B := by
    rw [hval]
    exact hb i
  rw [hsum]
  exact four_term_sum_bound (fun i => A (e i)) c B D r (zero_le_one.trans hD) hr
    hslot (parseval_coordinate_bound c D r hD hr hdiag)

/- The metric only enters through its native frame identities. This step
is independent of the chart and can be applied at every regular point. -/
private theorem metric_one_form_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothMetric (n := 4) M) (q : M)
    (a : (TangentSpace (𝓡 4) q) [×1]→L[ℝ] F)
    (B : ℝ) (hb : ∀ i : Fin 4, ‖a ![CovariantSobolev.metricFrame g q i]‖ ≤ B)
    (w : TangentSpace (𝓡 4) q)
    (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hquad : g.tensor q w w ≤ D * r ^ 2) :
    ‖a ![w]‖ ≤ (4 * B * D) * r := by
  let e := CovariantSobolev.metricFrame g q
  let c := fun i : Fin 4 => g.tensor q w (e i)
  obtain ⟨hreconstruct, hparseval⟩ := metricFrame_identities g q
  have hw : w = ∑ i : Fin 4, c i • e i := hreconstruct w
  have hdiag : (∑ i : Fin 4, c i * c i) ≤ D * r ^ 2 := by
    calc
      (∑ i : Fin 4, c i * c i) = g.tensor q w w := (hparseval w w).symm
      _ ≤ D * r ^ 2 := hquad
  let _ : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  let _ : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact reconstructed_one_form_bound a e c w hw B D r hD hr hb hdiag

theorem four_spare_slots_already_control_the_actual_center_tangents :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa : ASDAdjoint.CovariantTensor E 1),
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • aa q;
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ hGeom hAdj hTan hWeight aa Z hZ row hrows
  obtain ⟨B, hB, hZslot⟩ :=
    (four_spare_orders_give_the_same_global_pointwise_bound_and_tail
      S hGeom hAdj hTan Z hZ hrows).2.2
  have hslot (q : P) (i : Fin 4) :
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B := by
    obtain ⟨hw, hu⟩ := hWeight.1.2.1 q
    apply restore_weight_bound (S.weight q) hw hu
    exact hZslot q i
  refine ⟨⟨B, hB, hslot⟩, ?_⟩
  intro s C x
  obtain ⟨_, gc, _, hMetric, _⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  obtain ⟨R, hR, hdiag⟩ := local_cover_diagonal_upper_bound gc x
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  refine ⟨4 * B * R, mul_nonneg (mul_nonneg (by norm_num) hB) hR₀, ?_⟩
  filter_upwards [hdiag] with z hz
  intro hoff v
  let p : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z, hoff⟩
  let q : P := ASDAdjoint.coverPoint ν C.chart p
  let w := ASDAdjoint.coverTangent ν C.chart p v
  have hread : originalCoverMetricLinear gc p.val v v = g.tensor q w w := by
    rw [original_cover_metric_linear_value]
    exact hMetric p v v
  have hquad : g.tensor q w w ≤ R * ‖v‖ ^ 2 := by
    rw [← hread]
    exact hz v
  exact metric_one_form_bound g q (aa q) B (hslot q) w R ‖v‖ hR (norm_nonneg v) hquad

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  S.EndWeightConditions (fun _ => True) →
  ∀ (aa : ASDAdjoint.CovariantTensor E 1),
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • aa q;
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z →
    let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) Z j q;
    (∀ l : ℕ, 1 ≤ l → ∃ z : ASDDomains.Sobolev E J S.atlas g μ A D 1 l,
      ∀ i : Fin (l + 1), ⇑(z.val i) =ᵐ[μ] row i.val) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (q : P) (i : Fin 4),
      ‖aa q ![CovariantSobolev.metricFrame g q i]‖ ≤ B) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x : Model 4, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖ := four_spare_slots_already_control_the_actual_center_tangents.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourSpareSlotsAlreadyControlTheActualCenterTangents
