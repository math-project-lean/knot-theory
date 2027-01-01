import HeatFredholm
import MixedCompact

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

private theorem compact_of_varying_control
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : X →L[ℝ] Z, IsCompactOperator K ∧
      ∀ x, ‖F x‖ ≤ 2 * ‖K x‖ + ε * ‖x‖) :
    IsCompactOperator F := by
  classical
  let U : Set X := Metric.ball 0 1
  have hTotal : TotallyBounded (F '' U) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := div_pos hε (by norm_num)
    obtain ⟨K, hK, hControl⟩ := h (ε / 4) hδ
    obtain ⟨S, hS, hKU⟩ := hK.image_ball_subset_compact (f := K.toLinearMap) 1
    have hBoundedK : TotallyBounded (K '' U) := hS.totallyBounded.subset hKU
    obtain ⟨t, ht, hFinite, hCover⟩ :=
      Metric.finite_approx_of_totallyBounded hBoundedK (ε / 4) hδ
    have hLift (y : t) : ∃ x ∈ U, K x = (y : Z) := ht y.property
    choose rep hRepMem hRep using hLift
    let centres : t → Y := fun y => F (rep y)
    letI : Finite t := hFinite.to_subtype
    refine ⟨range centres, finite_range centres, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover ⟨x, hx, rfl⟩)
    let z : t := ⟨y, hy⟩
    refine mem_iUnion₂.mpr ⟨centres z, mem_range_self z, ?_⟩
    have hNear : dist (K x) (K (rep z)) < ε / 4 := by
      rw [hRep z]
      exact hxy
    have hUnit : dist x (rep z) < 2 := by
      calc
        _ ≤ dist x (0 : X) + dist (0 : X) (rep z) := dist_triangle _ _ _
        _ = dist x (0 : X) + dist (rep z) (0 : X) := by rw [dist_comm (0 : X) (rep z)]
        _ < 1 + 1 := add_lt_add hx (hRepMem z)
        _ = 2 := by norm_num
    have hDistance : dist (F x) (F (rep z)) ≤
        2 * dist (K x) (K (rep z)) + (ε / 4) * dist x (rep z) := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, ← F.map_sub, ← K.map_sub]
      exact hControl (x - rep z)
    change dist (F x) (F (rep z)) < ε
    calc
      _ ≤ 2 * dist (K x) (K (rep z)) + (ε / 4) * dist x (rep z) := hDistance
      _ < 2 * (ε / 4) + (ε / 4) * 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hNear (by norm_num))
          (mul_lt_mul_of_pos_left hUnit hδ)
      _ = ε := by ring
  refine ⟨closure (F '' U), hTotal.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  exact mem_of_superset (Metric.ball_mem_nhds (0 : X) zero_lt_one)
    (fun x hx => subset_closure ⟨x, hx, rfl⟩)

variable {ι H K W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T M : ℝ}

private theorem enlarge_heat_bounds
    {A : Approximation H} {e : HilbertBasis ι ℝ H}
    (h : Bounds A e T M) {M' : ℝ} (hM : M ≤ M') : Bounds A e T M' := by
  refine ⟨h.nonneg.trans hM, h.symmetric, ?_, ?_, ?_⟩
  · exact fun s hs => (h.norm s hs).trans hM
  · exact fun s hs => (h.size s hs).mono (div_le_div_of_nonneg_right hM hs.1.le)
  · exact fun s hs => (h.residual s hs).mono (mul_le_mul_of_nonneg_right hM hs.1.le)

theorem heat_control_at_small_time
    {A : Approximation H} {e : HilbertBasis ι ℝ H}
    (hA : Bounds A e T M) (hT : 0 < T) (η : ℝ) (hη : 0 < η) :
    ∃ t ∈ Ioo 0 T, ∀ (x : H) (a : ℝ), 0 ≤ a →
      (∀ s ∈ Ioc 0 t, |⟪A.L s x, x⟫_ℝ| ≤ M / Real.sqrt s * ‖x‖ * a) →
      ‖x‖ ≤ 2 * ‖A.U t x‖ + η * a := by
  let M' := max M (M / η)
  have hM : M ≤ M' * η := (div_le_iff₀ hη).mp (le_max_right M (M / η))
  have hA' : Bounds A e T M' := enlarge_heat_bounds hA (le_max_left M (M / η))
  obtain ⟨t, ht, h1, hSmall⟩ := choose_time
    (T := T / 2) (div_pos hT (by norm_num)) hA'.nonneg
  have htT : t < T := ht.2.trans_lt (by linarith only [hT])
  refine ⟨t, ⟨ht.1, htT⟩, fun x a ha hL => ?_⟩
  refine heat_control hA' ⟨ht.1, htT.le⟩ h1 hSmall x (η * a) (mul_nonneg hη.le ha) ?_
  intro s hs
  calc
    |⟪A.L s x, x⟫_ℝ| ≤ M / Real.sqrt s * ‖x‖ * a := hL s hs
    _ ≤ (M' * η) / Real.sqrt s * ‖x‖ * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hM (Real.sqrt_nonneg s)) (norm_nonneg _)) ha
    _ = M' / Real.sqrt s * ‖x‖ * (η * a) := by ring

theorem heat_compact_embedding
    (J : W →L[ℝ] H) (D : W →L[ℝ] K)
    {A : Approximation H} {B : Approximation K} {e : HilbertBasis ι ℝ H}
    (P : GreenPair A B) (hA : Bounds A e T M)
    (hSource : ∀ s ∈ Ioc 0 T, ‖P.X s‖ ≤ M / Real.sqrt s) (hT : 0 < T)
    (hsrc : ∀ s ∈ Ioc 0 T, ∀ x w, ⟪A.L s x, J w⟫_ℝ = ⟪P.X s x, D w⟫_ℝ) :
    IsCompactOperator J := by
  apply compact_of_varying_control (Z := H) J
  intro ε hε
  let η := ε / (‖D‖ + 1)
  have hDenom : 0 < ‖D‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hη : 0 < η := div_pos hε hDenom
  have hScale : η * ‖D‖ ≤ ε := by
    calc
      _ ≤ η * (‖D‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε := div_mul_cancel₀ _ hDenom.ne'
  obtain ⟨t, ht, hControl⟩ := heat_control_at_small_time hA hT η hη
  refine ⟨(A.U t).comp J, (hA.size t ⟨ht.1, ht.2.le⟩).compact.comp_clm J, ?_⟩
  intro w
  have hw : ‖J w‖ ≤ 2 * ‖A.U t (J w)‖ + η * ‖D w‖ := by
    refine hControl (J w) ‖D w‖ (norm_nonneg _) ?_
    intro s hs
    have hi : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2.le⟩
    rw [hsrc s hi]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((P.X s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hSource s hi) (norm_nonneg _)))
      (norm_nonneg _))
  have hTail : η * ‖D w‖ ≤ ε * ‖w‖ := by
    calc
      _ ≤ η * (‖D‖ * ‖w‖) := mul_le_mul_of_nonneg_left (D.le_opNorm w) hη.le
      _ = (η * ‖D‖) * ‖w‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
  exact hw.trans (add_le_add le_rfl hTail)

#print axioms heat_control_at_small_time
#print axioms heat_compact_embedding

end Knot036.ShortIndex
end
