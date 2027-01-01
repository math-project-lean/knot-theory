import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Closure
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! P038: compact cutoffs for every original native chart, with deck saturation.
The finite bump proof reuses the exact original regular proof and generalizes its
Euclidean dimension; original inputs are never modified. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open Function Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets NativeCompactTestStages NativeMollifiers
namespace P038.Cutoffs
variable {d : ℕ}
local notation "X" => NativeE d

def finiteBumps {K : Set X} (t : Finset K) (ε : ℝ) (hε : 0 < ε) (x : X) : ℝ :=
  1 - ∏ j ∈ t, (1 - rawBump d ε hε (x - (j : X)))

theorem finiteBumps_smooth {K : Set X} (t : Finset K) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (finiteBumps t ε hε) := by
  classical
  have hf (j : K) : ContDiff ℝ ∞ (fun x : X => 1 - rawBump d ε hε (x - (j : X))) :=
    contDiff_const.sub ((rawBump d ε hε).contDiff.comp (contDiff_id.sub contDiff_const))
  have hb : ∀ t : Finset K, ContDiff ℝ ∞ (fun x : X => ∏ j ∈ t, (1 - rawBump d ε hε (x - (j : X)))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (1 : ℝ)))
    | @insert k t hk ih =>
      simpa only [Finset.prod_insert hk] using (hf k).mul ih
  exact contDiff_const.sub (hb t)

theorem finiteBumps_range {K : Set X} (t : Finset K) (ε : ℝ) (hε : 0 < ε) (x : X) :
    0 ≤ finiteBumps t ε hε x ∧ finiteBumps t ε hε x ≤ 1 := by
  classical
  let f (j : K) : ℝ := 1 - rawBump d ε hε (x - (j : X))
  have h (j : K) : 0 ≤ f j ∧ f j ≤ 1 := by
    have h₀ : 0 ≤ rawBump d ε hε (x-(j:X)) := (rawBump d ε hε).nonneg
    have h₁ : rawBump d ε hε (x-(j:X)) ≤ 1 := (rawBump d ε hε).le_one
    exact ⟨sub_nonneg.mpr h₁,sub_le_self 1 h₀⟩
  have ht : 0 ≤ ∏ j ∈ t, f j := Finset.prod_nonneg fun j _ => (h j).1
  have hle : ∀ a : Finset K, (∏ j ∈ a, f j) ≤ 1 := by
    intro a
    induction a using Finset.induction_on with
    | empty => simp
    | @insert j a hj ih =>
      rw [Finset.prod_insert hj]
      have ha : 0 ≤ ∏ k ∈ a, f k := Finset.prod_nonneg fun k _ => (h k).1
      calc
        f j * (∏ k ∈ a, f k) ≤ (1 : ℝ) * 1 := mul_le_mul (h j).2 ih ha zero_le_one
        _ = 1 := one_mul 1
  have ht' := hle t
  change 0 ≤ 1 - ∏ j ∈ t, f j ∧ 1 - ∏ j ∈ t, f j ≤ 1
  exact ⟨sub_nonneg.mpr ht',sub_le_self 1 ht⟩

theorem finiteBumps_support {K : Set X} (hK : IsCompact K)
    (t : Finset K) (ε : ℝ) (hε : 0 < ε) :
    tsupport (finiteBumps t ε hε) ⊆ inflatedSupport d K ε := by
  apply closure_minimal _ (inflatedSupport_compact d K hK ε).isClosed
  intro x hx
  by_contra hnot
  apply hx
  have hzero (j : K) : rawBump d ε hε (x-(j:X)) = 0 := by
    apply (rawBump d ε hε).zero_of_le_dist
    simpa only [rawBump,dist_zero_right] using inflatedSupport_margin d K ε x hnot (j : X) j.property
  unfold finiteBumps
  simp only [hzero,sub_zero,Finset.prod_const_one,sub_self]

theorem finiteBumps_plateau {K : Set X} {t : Finset K} (ε : ℝ) (hε : 0 < ε)
    {x : X} (j : K) (hj : j ∈ t) (h : dist x (j:X) < ε / 2) :
    finiteBumps t ε hε x = 1 := by
  classical
  have hball : x - (j:X) ∈ Metric.closedBall (0 : X) (rawBump d ε hε).rIn := by
    change dist (x - (j:X)) 0 ≤ ε / 2
    rw [dist_zero_right]
    simpa only [dist_eq_norm] using le_of_lt h
  have hok : rawBump d ε hε (x - (j:X)) = 1 :=
    (rawBump d ε hε).one_of_mem_closedBall hball
  have hp : (∏ i ∈ t, (1 - rawBump d ε hε (x - (i : X)))) = 0 :=
    Finset.prod_eq_zero hj (by rw [hok,sub_self])
  unfold finiteBumps
  rw [hp,sub_zero]

theorem originalBumpPair {D K : Set X} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ ε : ℝ, 0 < ε ∧
      let Qχ := inflatedSupport d K ε
      let Qη := inflatedSupport d K (4 * ε)
      IsCompact Qχ ∧ IsCompact Qη ∧ Qχ ⊆ Qη ∧ Qη ⊆ D ∧
      ∃ (χ₀ η : X → ℝ) (Nχ Nη : Set X),
        ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧ tsupport χ₀ ⊆ Qχ ∧ tsupport η ⊆ Qη ∧
        (∀ x, 0 ≤ χ₀ x ∧ χ₀ x ≤ 1 ∧ 0 ≤ η x ∧ η x ≤ 1) ∧
        IsOpen Nχ ∧ IsOpen Nη ∧ K ⊆ Nχ ∧ Qχ ⊆ Nη ∧
        (∀ x ∈ Nχ, χ₀ x = 1) ∧ ∀ x ∈ Nη, η x = 1 := by
  classical
  obtain ⟨δ,hδ,hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  let ε : ℝ := δ / 8
  have hp : 0 < ε := by dsimp [ε]; positivity
  have h4 : 0 < 4 * ε := by positivity
  let Q (r : ℝ) := inflatedSupport d K r
  have hm : Q ε ⊆ Q (4*ε) := by
    rintro x ⟨⟨z,v⟩,⟨hz,hv⟩,rfl⟩
    refine ⟨(z,v),⟨hz,?_⟩,rfl⟩
    exact Metric.closedBall_subset_closedBall (by linarith) hv
  have hQD : Q (4*ε) ⊆ D := by
    rintro x ⟨⟨z,v⟩,⟨hz,hv⟩,rfl⟩
    apply hδD
    have hb : dist v 0 ≤ 4 * ε := hv
    have hdist : dist (z+v) z ≤ δ := by
      rw [dist_eq_norm,add_sub_cancel_left]
      rw [dist_zero_right] at hb
      dsimp [ε] at hb
      linarith
    exact Metric.mem_cthickening_of_dist_le (z+v) z δ K hz hdist
  let O (r : ℝ) (j : K) := Metric.ball (j : X) r
  have hC : K ⊆ ⋃ j : K, O (ε/2) j := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos hp)⟩
  obtain ⟨t,hT⟩ := hK.elim_finite_subcover (O (ε/2)) (fun _ => Metric.isOpen_ball) hC
  let N (r : ℝ) : Set X := ⋃ j ∈ t, O r j
  have ho (r : ℝ) : IsOpen (N r) := isOpen_iUnion fun j => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hBig : Q ε ⊆ N (2*ε) := by
    rintro x ⟨⟨z,v⟩,⟨hz,hv⟩,rfl⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hT hz)
    obtain ⟨hj,hzj⟩ := Set.mem_iUnion.mp hj
    have hb : dist v 0 ≤ ε := hv
    have ht : dist (z+v) (j:X) ≤ dist (z+v) z + dist z (j:X) := dist_triangle _ _ _
    have hzz : dist (z+v) z = dist v 0 := by rw [dist_eq_norm,dist_zero_right,add_sub_cancel_left]
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,?_⟩⟩
    change dist (z+v) (j:X) < 2*ε
    change dist z (j:X) < ε/2 at hzj
    linarith
  refine ⟨ε,hp,inflatedSupport_compact d K hK ε,inflatedSupport_compact d K hK (4*ε),hm,hQD,
    finiteBumps t ε hp,finiteBumps t (4*ε) h4,N (ε/2),N (2*ε),
    finiteBumps_smooth t ε hp,finiteBumps_smooth t (4*ε) h4,
    finiteBumps_support hK t ε hp,finiteBumps_support hK t (4*ε) h4,?_,
    ho _,ho _,hT,hBig,?_,?_⟩
  · intro x
    exact ⟨(finiteBumps_range t ε hp x).1,(finiteBumps_range t ε hp x).2,
      finiteBumps_range t (4*ε) h4 x⟩
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hj,hxj⟩ := Set.mem_iUnion.mp hj
    exact finiteBumps_plateau ε hp j hj hxj
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hj,hxj⟩ := Set.mem_iUnion.mp hj
    apply finiteBumps_plateau (4*ε) h4 j hj
    change dist x (j:X) < 2*ε at hxj
    linarith


end P038.Cutoffs
