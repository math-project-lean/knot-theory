import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
M708 closed actual controlled grid-rounding dependency.
Source-only before Root model gate and actual registration. No Lean/import/probe
execution has been performed for this draft.

The one public package derives a finite actual singular-generator carrier and a
positive clearance from the given actual 3-chain. Its controlled subcomplex and
rounding map are fixed by their literal predicate/value equations. It does NOT
assert that this chain already lifts to the controlled subcomplex, an affine to
cubical comparison, or the original compact-complement H3-vanishing target.
-/

noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial Topology

namespace M708ControlledGridRoundingSource

private abbrev GridE3 : Type := EuclideanSpace ℝ (Fin 3)

private def roundIndex (δ : ℝ) (x : GridE3) : Fin 3 → ℤ :=
  fun i => Int.floor (x i / δ)

private def gridPoint (δ : ℝ) (k : Fin 3 → ℤ) : GridE3 :=
  WithLp.toLp 2 (fun i : Fin 3 => δ * (k i : ℝ))

private lemma scalar_floor_round_abs_le (δ a : ℝ) (hδ : 0 < δ) :
    |δ * (Int.floor (a / δ) : ℝ) - a| ≤ δ := by
  have hlow : (Int.floor (a / δ) : ℝ) * δ ≤ a :=
    (le_div_iff₀ hδ).mp (Int.floor_le (a / δ))
  have hupp : a < ((Int.floor (a / δ) : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a / δ))
  apply abs_le.mpr
  constructor <;> nlinarith [hlow, hupp]

private lemma grid_round_coord_abs_le (δ : ℝ) (hδ : 0 < δ) (x : GridE3)
    (i : Fin 3) : |(gridPoint δ (roundIndex δ x) - x) i| ≤ δ := by
  change |δ * (Int.floor (x i / δ) : ℝ) - x i| ≤ δ
  exact scalar_floor_round_abs_le δ (x i) hδ

private lemma grid_round_norm_le_three_mul (δ : ℝ) (hδ : 0 < δ) (x : GridE3) :
    ‖gridPoint δ (roundIndex δ x) - x‖ ≤ 3 * δ := by
  let e : GridE3 := gridPoint δ (roundIndex δ x) - x
  have hcoord_sq : ∀ i : Fin 3, (e i) ^ 2 ≤ δ ^ 2 := by
    intro i
    have habs : |e i| ≤ δ := grid_round_coord_abs_le δ hδ x i
    have hsq := (sq_le_sq₀ (abs_nonneg (e i)) hδ.le).2 habs
    simpa only [sq_abs] using hsq
  have hnorm_sq : ‖e‖ ^ 2 ≤ 3 * δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ i : Fin 3, (e i) ^ 2) ≤ ∑ i : Fin 3, δ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hcoord_sq i)
      _ = 3 * δ ^ 2 := by simp [nsmul_eq_mul]
  change ‖e‖ ≤ 3 * δ
  apply (sq_le_sq₀ (norm_nonneg e) (by positivity : 0 ≤ 3 * δ)).mp
  nlinarith [sq_nonneg δ]


private lemma roundIndex_image_closedBall_finite (δ : ℝ) (hδ : 0 < δ)
    (c : GridE3) (r : ℝ) :
    Set.Finite (roundIndex δ '' Metric.closedBall c r) := by
  classical
  let M : ℝ := ‖c‖ + |r|
  let L : ℤ := Int.floor (-M / δ)
  let H : ℤ := Int.floor (M / δ)
  have hbounded : ∀ x ∈ Metric.closedBall c r, ∀ i : Fin 3,
      roundIndex δ x i ∈ Set.Icc L H := by
    intro x hx i
    have hdist : ‖x - c‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hnorm : ‖x‖ ≤ M := by
      calc
        ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r + ‖c‖ := by linarith
        _ ≤ M := by
          dsimp [M]
          linarith [le_abs_self r]
    have hcoord : |x i| ≤ ‖x‖ := by
      apply (sq_le_sq₀ (abs_nonneg (x i)) (norm_nonneg x)).mp
      rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hcoordM : |x i| ≤ M := hcoord.trans hnorm
    change Int.floor (-M / δ) ≤ Int.floor (x i / δ) ∧
      Int.floor (x i / δ) ≤ Int.floor (M / δ)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hcoordM).1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hcoordM).2 hδ.le)⟩
  let J : Set ℤ := Set.Icc L H
  letI : Fintype J := Set.fintypeOfMemBounds
    (show L ∈ lowerBounds (Set.Icc L H) from by
      intro z hz
      exact hz.1)
    (show H ∈ upperBounds (Set.Icc L H) from by
      intro z hz
      exact hz.2)
  have hfinite : Set.Finite (Set.range (fun k : Fin 3 → J => fun i => (k i : ℤ))) := by
    simpa only [Set.image_univ] using
      (Set.Finite.image (fun k : Fin 3 → J => fun i => (k i : ℤ))
        (Set.finite_univ : Set.Finite (Set.univ : Set (Fin 3 → J))))
  apply hfinite.subset
  rintro k ⟨x, hx, rfl⟩
  exact ⟨fun i => ⟨roundIndex δ x i, hbounded x hx i⟩, rfl⟩

private abbrev X3 : Type u := ULift.{u} GridE3
private abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev actualC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}

/-- One DATA choice, used literally in every affine expression below. -/
private def affineVertices {I : Type*} (v : I → GridE3) (w : StdSimplex ℝ I) : GridE3 :=
  letI : ConvexSpace ℝ GridE3 := ConvexSpace.ofModule
  StdSimplex.affineMapMk (R := ℝ) v w

private lemma affineVertices_continuous {I : Type*} (v : I → GridE3) :
    Continuous (affineVertices v) := by
  letI : ConvexSpace ℝ GridE3 := ConvexSpace.ofModule
  exact StdSimplex.continuous_of_affineMap (StdSimplex.affineMapMk (R := ℝ) v)

private lemma affineVertices_sum {I : Type*} [Fintype I]
    (v : I → GridE3) (w : StdSimplex ℝ I) :
    affineVertices v w = ∑ i : I, w.weights i • v i := by
  letI : ConvexSpace ℝ GridE3 := ConvexSpace.ofModule
  exact StdSimplex.affineMapMk_apply_eq_sum_of_fintype v w

private lemma affineVertices_map {I J : Type*}
    (v : J → GridE3) (f : I → J) (w : StdSimplex ℝ I) :
    affineVertices v (StdSimplex.map (R := ℝ) f w) =
      affineVertices (fun i => v (f i)) w := by
  letI : ConvexSpace ℝ GridE3 := ConvexSpace.ofModule
  simp only [affineVertices, StdSimplex.affineMapMk_apply, Convexity.iConvexComb_map]

/-- This bound uses the actual finite nonnegative weights, not a metric on Delta. -/
private lemma weighted_closedBall_bound {I : Type*} [Fintype I]
    (w : StdSimplex ℝ I) (v : I → GridE3) (c : GridE3) (R : ℝ)
    (hv : ∀ i, ‖v i - c‖ ≤ R) : ‖affineVertices v w - c‖ ≤ R := by
  have hc : (∑ i : I, w.weights i • c) = c := by
    rw [← Finset.sum_smul, w.total_of_fintype, one_smul]
  have hsub : (∑ i : I, w.weights i • (v i - c)) =
      (∑ i : I, w.weights i • v i) - c := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hc]
  rw [affineVertices_sum, ← hsub]
  calc
    ‖∑ i : I, w.weights i • (v i - c)‖ ≤
        ∑ i : I, ‖w.weights i • (v i - c)‖ := norm_sum_le _ _
    _ = ∑ i : I, w.weights i * ‖v i - c‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w.weights_nonneg i)]
    _ ≤ ∑ i : I, w.weights i * R :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i) (w.weights_nonneg i))
    _ = R := by rw [← Finset.sum_mul, w.total_of_fintype, one_mul]

/-- The literal global floor-grid vertex map; no continuity assertion is made. -/
private def roundedVertex (δ : ℝ) (x : GridE3) : GridE3 :=
  gridPoint δ (roundIndex δ x)

private def roundedPhysical (n : ℕ) (δ : ℝ) (s : C(Delta n, GridE3)) :
    C(Delta n, GridE3) where
  toFun w := affineVertices (fun i => roundedVertex δ (s (StdSimplex.single i))) w
  continuous_toFun := affineVertices_continuous _

private lemma roundedPhysical_lattice_vertices
    (n : ℕ) (δ : ℝ) (s : C(Delta n, GridE3)) (i : Fin (n + 1)) :
    roundedPhysical n δ s (StdSimplex.single i) =
      gridPoint δ (roundIndex δ (s (StdSimplex.single i))) := by
  letI : ConvexSpace ℝ GridE3 := ConvexSpace.ofModule
  simp only [roundedPhysical, ContinuousMap.coe_mk, affineVertices,
    StdSimplex.affineMapMk_apply, Convexity.iConvexComb_single, roundedVertex]

private lemma roundedPhysical_bound
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (s : C(Delta n, GridE3))
    (c : GridE3) (r : ℝ) (hs : ∀ w, ‖s w - c‖ ≤ r) (w : Delta n) :
    ‖roundedPhysical n δ s w - c‖ ≤ r + 3 * δ := by
  apply weighted_closedBall_bound
  intro i
  calc
    ‖roundedVertex δ (s (StdSimplex.single i)) - c‖ =
        ‖(roundedVertex δ (s (StdSimplex.single i)) - s (StdSimplex.single i)) +
          (s (StdSimplex.single i) - c)‖ := by congr 1; abel
    _ ≤ ‖roundedVertex δ (s (StdSimplex.single i)) - s (StdSimplex.single i)‖ +
        ‖s (StdSimplex.single i) - c‖ := norm_add_le _ _
    _ ≤ 3 * δ + r := add_le_add
      (grid_round_norm_le_three_mul δ hδ (s (StdSimplex.single i)))
      (hs (StdSimplex.single i))
    _ = r + 3 * δ := add_comm _ _

private def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(Delta m, Delta n) :=
  ⟨StdSimplex.map (R := ℝ) f, StdSimplex.continuous_map ℝ f⟩

/-- Any function of the vertex indices works, so this covers faces AND degeneracies. -/
private lemma roundedPhysical_map {m n : ℕ}
    (δ : ℝ) (s : C(Delta n, GridE3)) (f : Fin (m + 1) → Fin (n + 1)) :
    roundedPhysical m δ (s.comp (simplexMap f)) =
      (roundedPhysical n δ s).comp (simplexMap f) := by
  apply ContinuousMap.ext
  intro w
  change affineVertices
      (fun i => roundedVertex δ (s (StdSimplex.map (R := ℝ) f (StdSimplex.single i)))) w =
    affineVertices (fun i => roundedVertex δ (s (StdSimplex.single i)))
      (StdSimplex.map (R := ℝ) f w)
  rw [affineVertices_map]
  congr 1
  funext i
  rw [StdSimplex.map_single]

private def segment (t : unitInterval) (a b : GridE3) : GridE3 :=
  (1 - (t : ℝ)) • a + (t : ℝ) • b

private lemma segment_closedBall_bound (t : unitInterval) (a b c : GridE3) (R : ℝ)
    (ha : ‖a - c‖ ≤ R) (hb : ‖b - c‖ ≤ R) :
    ‖segment t a b - c‖ ≤ R := by
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hc : (1 - (t : ℝ)) • c + (t : ℝ) • c = c := by
    rw [← add_smul]
    simp
  have hs : segment t a b - c =
      (1 - (t : ℝ)) • (a - c) + (t : ℝ) • (b - c) := by
    dsimp only [segment]
    calc
      (1 - (t : ℝ)) • a + (t : ℝ) • b - c =
          (1 - (t : ℝ)) • a + (t : ℝ) • b -
            ((1 - (t : ℝ)) • c + (t : ℝ) • c) := by rw [hc]
      _ = _ := by simp only [smul_sub]; abel
  rw [hs]
  calc
    ‖(1 - (t : ℝ)) • (a - c) + (t : ℝ) • (b - c)‖ ≤
        ‖(1 - (t : ℝ)) • (a - c)‖ + ‖(t : ℝ) • (b - c)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖a - c‖ + (t : ℝ) * ‖b - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht', abs_of_nonneg ht]
    _ ≤ (1 - (t : ℝ)) * R + (t : ℝ) * R :=
      add_le_add (mul_le_mul_of_nonneg_left ha ht') (mul_le_mul_of_nonneg_left hb ht)
    _ = R := by ring

private def physicalSimplex (n : ℕ) (O : Set X3.{u}) (s : C(Delta n, ↥O)) :
    C(Delta n, GridE3) where
  toFun w := (s w).val.down
  continuous_toFun :=
    (Homeomorph.ulift : X3.{u} ≃ₜ GridE3).continuous_toFun.comp
      (continuous_subtype_val.comp s.continuous)

private def physicalOpen (O : Set X3.{u}) : Set GridE3 :=
  (fun y : GridE3 => (ULift.up y : X3.{u})) ⁻¹' O

/-- The actual physical open set is open, with no extra topology assumption. -/
private theorem isOpen_physicalOpen
    (O : Set X3.{u}) (hO : IsOpen O) : IsOpen (physicalOpen O) := by
  change IsOpen ((Homeomorph.ulift : X3.{u} ≃ₜ GridE3).symm ⁻¹' O)
  exact hO.preimage (Homeomorph.ulift : X3.{u} ≃ₜ GridE3).symm.continuous_toFun

/-- Actual compact-to-open uniform closed-ball clearance in Euclidean GridE3. -/
private theorem compact_set_uniform_closedBall_clearance
    (S U : Set GridE3) (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ S, Metric.closedBall c ε ⊆ U := by
  obtain ⟨ε, hε, hthick⟩ := hS.exists_cthickening_subset_open hU hSU
  refine ⟨ε, hε, ?_⟩
  intro c hc
  have hsingleton : ({c} : Set GridE3) ⊆ S := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact hc
  exact (Metric.closedBall_subset_cthickening_singleton c ε).trans
    ((Metric.cthickening_subset_of_subset ε hsingleton).trans hthick)

/-- The same clearance for an actual compact subset of physical O. -/
private theorem compact_physical_uniform_closedBall_clearance
    (O : Set X3.{u}) (hO : IsOpen O)
    (S : Set GridE3) (hS : IsCompact S) (hSO : S ⊆ physicalOpen O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ S,
      Metric.closedBall c ε ⊆ physicalOpen O := by
  exact compact_set_uniform_closedBall_clearance S (physicalOpen O) hS
    (isOpen_physicalOpen O hO) hSO


/-- The actual finite union of physical simplex images. -/
private def finitePhysicalCarrier
    (n m : ℕ) (O : Set X3.{u}) (s : Fin m → C(Delta n, ↥O)) : Set GridE3 :=
  ⋃ j : Fin m, Set.range (physicalSimplex n O (s j))

/-- Compactness comes from the actual StdSimplex compact instance. -/
private theorem finitePhysicalCarrier_isCompact
    (n m : ℕ) (O : Set X3.{u}) (s : Fin m → C(Delta n, ↥O)) :
    IsCompact (finitePhysicalCarrier n m O s) := by
  change IsCompact (⋃ j : Fin m, Set.range (physicalSimplex n O (s j)))
  exact isCompact_iUnion (fun j => isCompact_range (physicalSimplex n O (s j)).continuous)

/-- Subset membership is supplied by the actual subtype-valued simplices. -/
private theorem finitePhysicalCarrier_subset_physicalOpen
    (n m : ℕ) (O : Set X3.{u}) (s : Fin m → C(Delta n, ↥O)) :
    finitePhysicalCarrier n m O s ⊆ physicalOpen O := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
  rcases hj with ⟨w, rfl⟩
  change (ULift.up ((s j w).val.down) : X3.{u}) ∈ O
  exact (s j w).property

/-- A genuinely supplied common positive clearance for every image point
of the given actual finite simplex family. Empty families are allowed. -/
private theorem finite_simplex_family_uniform_clearance
    (n m : ℕ) (O : Set X3.{u}) (hO : IsOpen O)
    (s : Fin m → C(Delta n, ↥O)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (j : Fin m) (w : Delta n),
      Metric.closedBall (s j w).val.down ε ⊆ physicalOpen O := by
  obtain ⟨ε, hε, hballs⟩ := compact_physical_uniform_closedBall_clearance O hO
    (finitePhysicalCarrier n m O s) (finitePhysicalCarrier_isCompact n m O s)
    (finitePhysicalCarrier_subset_physicalOpen n m O s)
  refine ⟨ε, hε, ?_⟩
  intro j w
  exact hballs (s j w).val.down (Set.mem_iUnion.mpr ⟨j, ⟨w, rfl⟩⟩)

/-- An ordinary carrier condition, discharged below from clearance and diameter. -/
private abbrev CarrierMargin (O : Set X3.{u}) (c : GridE3) (R : ℝ) : Prop :=
  Metric.closedBall c R ⊆ (fun y : GridE3 => (ULift.up y : X3.{u})) ⁻¹' O

private def roundedSimplexMap
    (n : ℕ) (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (s : C(Delta n, ↥O)) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ)) : C(Delta n, ↥O) where
  toFun w := ⟨ULift.up (roundedPhysical n δ (physicalSimplex n O s) w), by
    apply hcarrier
    change dist (roundedPhysical n δ (physicalSimplex n O s) w) c ≤ r + 3 * δ
    rw [dist_eq_norm]
    exact roundedPhysical_bound n δ hδ (physicalSimplex n O s) c r hs w⟩
  continuous_toFun := Continuous.subtype_mk
    ((Homeomorph.ulift : X3.{u} ≃ₜ GridE3).symm.continuous_toFun.comp
      (roundedPhysical n δ (physicalSimplex n O s)).continuous) _

private def roundingHomotopy
    (n : ℕ) (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (s : C(Delta n, ↥O)) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ)) :
    ContinuousMap.Homotopy s (roundedSimplexMap n O δ hδ s c r hs hcarrier) where
  toFun p := ⟨ULift.up
    (segment p.1 ((s p.2).val.down)
      (roundedPhysical n δ (physicalSimplex n O s) p.2)), by
    apply hcarrier
    change dist (segment p.1 ((s p.2).val.down)
      (roundedPhysical n δ (physicalSimplex n O s) p.2)) c ≤ r + 3 * δ
    rw [dist_eq_norm]
    apply segment_closedBall_bound
    · have := hs p.2
      linarith [hδ]
    · exact roundedPhysical_bound n δ hδ (physicalSimplex n O s) c r hs p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (Homeomorph.ulift : X3.{u} ≃ₜ GridE3).symm.continuous_toFun.comp
    have hphys : Continuous (fun p : unitInterval × Delta n => (s p.2).val.down) :=
      (physicalSimplex n O s).continuous.comp continuous_snd
    have haff : Continuous (fun p : unitInterval × Delta n =>
        roundedPhysical n δ (physicalSimplex n O s) p.2) :=
      (roundedPhysical n δ (physicalSimplex n O s)).continuous.comp continuous_snd
    dsimp only [segment]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hphys).add
      ((continuous_subtype_val.comp continuous_fst).smul haff)
  map_zero_left w := by
    apply Subtype.ext
    apply ULift.ext
    simp only [segment, Set.Icc.coe_zero, sub_zero, zero_smul, one_smul, add_zero]
  map_one_left w := by
    apply Subtype.ext
    apply ULift.ext
    change segment (1 : unitInterval) ((s w).val.down)
      (roundedPhysical n δ (physicalSimplex n O s) w) =
        roundedPhysical n δ (physicalSimplex n O s) w
    simp only [segment, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

/-- The homotopy itself is vertex-map coherent, not only its affine endpoint. -/
private lemma roundingHomotopy_map {m n : ℕ}
    (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) (s : C(Delta n, ↥O))
    (f : Fin (m + 1) → Fin (n + 1)) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ))
    (t : unitInterval) (w : Delta m) :
    roundingHomotopy m O δ hδ (s.comp (simplexMap f)) c r
        (fun z => hs (simplexMap f z)) hcarrier (t, w) =
      roundingHomotopy n O δ hδ s c r hs hcarrier (t, simplexMap f w) := by
  apply Subtype.ext
  apply ULift.ext
  change segment t ((s (simplexMap f w)).val.down)
      (roundedPhysical m δ ((physicalSimplex n O s).comp (simplexMap f)) w) =
    segment t ((s (simplexMap f w)).val.down)
      (roundedPhysical n δ (physicalSimplex n O s) (simplexMap f w))
  exact congrArg
    (fun a : C(Delta m, GridE3) => segment t ((s (simplexMap f w)).val.down) (a w))
    (roundedPhysical_map δ (physicalSimplex n O s) f)

/-- This is the actual capitalStdSimplex generator of the pinned singular SSet. -/
private def roundedSingular
    (n : ℕ) (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (s : C(Delta n, ↥O)) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ)) :
    (TopCat.toSSet.obj (TopCat.of ↥O)).obj (Opposite.op ⦋n⦌) :=
  (TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)).symm
    (roundedSimplexMap n O δ hδ s c r hs hcarrier)

/-- Face and degeneracy compatibility is an equality in the ACTUAL singular SSet. -/
private lemma roundedSingular_naturality {m n : ℕ}
    (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) (s : C(Delta n, ↥O))
    (f : ⦋m⦌ ⟶ ⦋n⦌) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ)) :
    (TopCat.toSSet.obj (TopCat.of ↥O)).map f.op
        (roundedSingular n O δ hδ s c r hs hcarrier) =
      roundedSingular m O δ hδ (s.comp (simplexMap f)) c r
        (fun z => hs (simplexMap f z)) hcarrier := by
  unfold roundedSingular
  rw [TopCat.toSSetObjEquiv_symm_naturality]
  apply congrArg ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋m⦌)).symm)
  apply ContinuousMap.ext
  intro w
  apply Subtype.ext
  apply ULift.ext
  change roundedPhysical n δ (physicalSimplex n O s) (simplexMap f w) =
    roundedPhysical m δ ((physicalSimplex n O s).comp (simplexMap f)) w
  exact congrArg (fun a : C(Delta m, GridE3) => a w)
    (roundedPhysical_map δ (physicalSimplex n O s) f).symm

private def downDelta (n : ℕ) : C(ULift.{u} (Delta n), Delta n) :=
  ⟨ULift.down, (Homeomorph.ulift : ULift.{u} (Delta n) ≃ₜ Delta n).continuous_toFun⟩

private def liftedSimplexMap (n : ℕ) (O : Set X3.{u}) (s : C(Delta n, ↥O)) :
    TopCat.of (ULift.{u} (Delta n)) ⟶ TopCat.of ↥O :=
  TopCat.ofHom (s.comp (downDelta n))

/--
The first actual chain bridge. Its source is C(ULift Delta n), not C(O).
No global singular-cycle replacement is inferred from this type.
-/
private def actualSimplexRoundingChainHomotopy
    (n : ℕ) (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (s : C(Delta n, ↥O)) (c : GridE3) (r : ℝ)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ r)
    (hcarrier : CarrierMargin O c (r + 3 * δ)) :
    _root_.Homotopy
      (actualC.{u}.map (liftedSimplexMap n O s))
      (actualC.{u}.map (liftedSimplexMap n O
        (roundedSimplexMap n O δ hδ s c r hs hcarrier))) := by
  let hTop : TopCat.Homotopy (liftedSimplexMap n O s)
      (liftedSimplexMap n O (roundedSimplexMap n O δ hδ s c r hs hcarrier)) :=
    (roundingHomotopy n O δ hδ s c r hs hcarrier).compContinuousMap (downDelta n)
  exact hTop.singularChainComplexFunctorObjMap RQ.{u}


/-- Actual carrier data of ONE simplex. No such data is an original-target premise. -/
private structure SimplexCarrier (O : Set X3.{u}) (δ : ℝ) (n : ℕ)
    (s : C(Delta n, ↥O)) where
  center : GridE3
  radius : ℝ
  bound : ∀ w, ‖(s w).val.down - center‖ ≤ radius
  margin : CarrierMargin O center (radius + 3 * δ)

/--
A genuine subcomplex, closed under every simplex operator. It is generally a
proper subcomplex: fixed positive delta does NOT define an endomorphism of C(O).
-/
private def carrierSmall (O : Set X3.{u}) (δ : ℝ) :
    (TopCat.toSSet.obj (TopCat.of ↥O)).Subcomplex where
  obj k := Set.ofPred (fun σ => Nonempty (SimplexCarrier O δ k.unop.len
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) σ)))
  map {k l} f := by
    intro σ hσ
    rcases hσ with ⟨a⟩
    refine ⟨⟨a.center, a.radius, ?_, a.margin⟩⟩
    intro w
    change ‖(((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) σ)
      (StdSimplex.map (R := ℝ) f.unop w)).val.down - a.center‖ ≤ a.radius
    exact a.bound _

private def chosenCarrier (O : Set X3.{u}) (δ : ℝ) (k : SimplexCategoryᵒᵖ)
    (σ : ↥((carrierSmall O δ).obj k)) :
    SimplexCarrier O δ k.unop.len ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) σ.val) :=
  Classical.choice σ.property

/-- No choice of center or radius enters the value, only its proof of landing. -/
private def smallRoundedSSetMap (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) :
    (carrierSmall O δ).toSSet ⟶ TopCat.toSSet.obj (TopCat.of ↥O) where
  app k := ↾fun σ =>
    let a := chosenCarrier O δ k σ
    roundedSingular k.unop.len O δ hδ
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) σ.val)
      a.center a.radius a.bound a.margin
  naturality {k l} f := by
    apply CategoryTheory.ConcreteCategory.ext_apply
    intro simplex
    apply (TopCat.toSSetObjEquiv (TopCat.of ↥O) l).injective
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    apply ULift.ext
    change roundedPhysical l.unop.len δ
        ((physicalSimplex k.unop.len O
          ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)).comp
            (simplexMap f.unop)) w =
      roundedPhysical k.unop.len δ
        (physicalSimplex k.unop.len O
          ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val))
            (simplexMap f.unop w)
    exact congrArg (fun a : C(Delta l.unop.len, GridE3) => a w)
      (roundedPhysical_map δ
        (physicalSimplex k.unop.len O
          ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)) f.unop)

private def swapSimplexTime (n : ℕ) :
    C(Delta n × unitInterval, unitInterval × Delta n) :=
  ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩

/-- The entire actual path, as a singular simplex in the compact-open path space. -/
private def simplexPaths
    (n : ℕ) (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (s : C(Delta n, ↥O)) (a : SimplexCarrier O δ n s) :
    C(Delta n, C(unitInterval, ↥O)) :=
  ((roundingHomotopy n O δ hδ s a.center a.radius a.bound a.margin).toContinuousMap.comp
    (swapSimplexTime n)).curry

/--
This actual natural transformation GLOBALIZES the coherent simplex paths on the
controlled subcomplex. No simplicial homotopy or approximation provider is assumed.
-/
private def smallPathSSetMap (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) :
    (carrierSmall O δ).toSSet ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, ↥O)) where
  app k := ↾fun σ => (TopCat.toSSetObjEquiv (TopCat.of C(unitInterval, ↥O)) k).symm
    (simplexPaths k.unop.len O δ hδ
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) σ.val) (chosenCarrier O δ k σ))
  naturality {k l} f := by
    apply CategoryTheory.ConcreteCategory.ext_apply
    intro simplex
    apply (TopCat.toSSetObjEquiv (TopCat.of C(unitInterval, ↥O)) l).injective
    apply ContinuousMap.ext
    intro w
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply ULift.ext
    change segment t
        (((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
          (simplexMap f.unop w)).val.down
        (roundedPhysical l.unop.len δ
          ((physicalSimplex k.unop.len O
            ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)).comp
              (simplexMap f.unop)) w) =
      segment t
        (((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
          (simplexMap f.unop w)).val.down
        (roundedPhysical k.unop.len δ
          (physicalSimplex k.unop.len O
            ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val))
              (simplexMap f.unop w))
    exact congrArg (fun a : C(Delta l.unop.len, GridE3) =>
      segment t (((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
        (simplexMap f.unop w)).val.down (a w))
      (roundedPhysical_map δ
        (physicalSimplex k.unop.len O
          ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)) f.unop)

private def pathEvaluation (O : Set X3.{u}) (t : unitInterval) :
    TopCat.of C(unitInterval, ↥O) ⟶ TopCat.of ↥O :=
  TopCat.ofHom ⟨fun p => p t, continuous_eval_const t⟩

private def pathEvaluationHomotopy (O : Set X3.{u}) :
    TopCat.Homotopy (pathEvaluation O 0) (pathEvaluation O 1) where
  toFun p := p.2 p.1
  continuous_toFun := continuous_eval.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left _ := rfl
  map_one_left _ := rfl

private lemma smallPathSSetMap_zero (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) :
    smallPathSSetMap O δ hδ ≫ TopCat.toSSet.map (pathEvaluation O 0) =
      (carrierSmall O δ).ι := by
  apply CategoryTheory.NatTrans.ext
  funext k
  apply CategoryTheory.ConcreteCategory.ext_apply
  intro simplex
  apply (TopCat.toSSetObjEquiv (TopCat.of ↥O) k).injective
  apply ContinuousMap.ext
  intro w
  let a := chosenCarrier O δ k simplex
  change roundingHomotopy k.unop.len O δ hδ
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
    a.center a.radius a.bound a.margin (0, w) =
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val) w
  exact ContinuousMap.Homotopy.map_zero_left _ w

private lemma smallPathSSetMap_one (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) :
    smallPathSSetMap O δ hδ ≫ TopCat.toSSet.map (pathEvaluation O 1) =
      smallRoundedSSetMap O δ hδ := by
  apply CategoryTheory.NatTrans.ext
  funext k
  apply CategoryTheory.ConcreteCategory.ext_apply
  intro simplex
  apply (TopCat.toSSetObjEquiv (TopCat.of ↥O) k).injective
  apply ContinuousMap.ext
  intro w
  let a := chosenCarrier O δ k simplex
  change roundingHomotopy k.unop.len O δ hδ
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
    a.center a.radius a.bound a.margin (1, w) =
      roundedSimplexMap k.unop.len O δ hδ
        ((TopCat.toSSetObjEquiv (TopCat.of ↥O) k) simplex.val)
        a.center a.radius a.bound a.margin w
  exact ContinuousMap.Homotopy.map_one_left _ w

/--
The genuine GLOBAL chain bridge on the controlled subcomplex: actual inclusion
and actual rounding are chain homotopic. Coefficients are the original ULift Q.
-/
private def actualControlledRoundingChainHomotopy
    (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ) :
    _root_.Homotopy
      (SSet.chainComplexMap (carrierSmall O δ).ι RQ.{u})
      (SSet.chainComplexMap (smallRoundedSSetMap O δ hδ) RQ.{u}) := by
  let D : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
  let P := ((pathEvaluationHomotopy O).singularChainComplexFunctorObjMap RQ.{u}).compLeft
    (SSet.chainComplexMap (smallPathSSetMap O δ hδ) RQ.{u})
  have hz : SSet.chainComplexMap (smallPathSSetMap O δ hδ) RQ.{u} ≫
      actualC.{u}.map (pathEvaluation O 0) =
        SSet.chainComplexMap (carrierSmall O δ).ι RQ.{u} := by
    change D.map _ ≫ D.map _ = D.map _
    rw [← Functor.map_comp, smallPathSSetMap_zero]
  have ho : SSet.chainComplexMap (smallPathSSetMap O δ hδ) RQ.{u} ≫
      actualC.{u}.map (pathEvaluation O 1) =
        SSet.chainComplexMap (smallRoundedSSetMap O δ hδ) RQ.{u} := by
    change D.map _ ≫ D.map _ = D.map _
    rw [← Functor.map_comp, smallPathSSetMap_one]
  exact (_root_.Homotopy.ofEq hz.symm).trans (P.trans (_root_.Homotopy.ofEq ho))


private abbrev controlledChainComplex (O : Set X3.{u}) (δ : ℝ) :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  SSet.chainComplex (carrierSmall O δ).toSSet RQ.{u}

/-- The homotopy yields an ACTUAL singular 4-chain bounding cycle minus rounding. -/
private lemma actual_controlled_cycle_rounding_boundary
    (O : Set X3.{u}) (δ : ℝ) (hδ : 0 < δ)
    (z : (controlledChainComplex O δ).X 3)
    (hz : ((controlledChainComplex O δ).d 3 2).hom z = 0) :
    ∃ b : (actualC.{u}.obj (TopCat.of ↥O)).X 4,
      ((actualC.{u}.obj (TopCat.of ↥O)).d 4 3).hom b =
        ((SSet.chainComplexMap (carrierSmall O δ).ι RQ.{u}).f 3).hom z -
        ((SSet.chainComplexMap (smallRoundedSSetMap O δ hδ) RQ.{u}).f 3).hom z := by
  let T : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    SSet.chainComplex (TopCat.toSSet.obj (TopCat.of ↥O)) RQ.{u}
  change ∃ b : T.X 4,
    (T.d 4 3).hom b =
      ((SSet.chainComplexMap (carrierSmall O δ).ι RQ.{u}).f 3).hom z -
      ((SSet.chainComplexMap (smallRoundedSSetMap O δ hδ) RQ.{u}).f 3).hom z
  let H := actualControlledRoundingChainHomotopy O δ hδ
  refine ⟨(H.hom 3 4).hom z, ?_⟩
  have h := congrArg
    (fun f : (controlledChainComplex O δ).X 3 ⟶ T.X 3 => f.hom z) (H.comm 3)
  rw [_root_.Homotopy.dNext_succ_chainComplex H.hom 2,
    _root_.Homotopy.prevD_chainComplex H.hom 3] at h
  change ((SSet.chainComplexMap (carrierSmall O δ).ι RQ.{u}).f 3).hom z =
    (H.hom 2 3).hom (((controlledChainComplex O δ).d 3 2).hom z) +
    (T.d 4 3).hom ((H.hom 3 4).hom z) +
    ((SSet.chainComplexMap (smallRoundedSSetMap O δ hδ) RQ.{u}).f 3).hom z at h
  rw [hz, map_zero, zero_add] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- A small-diameter simplex obtains its carrier internally from a clearance ball. -/
private def carrierOfClearanceAndDiameter
    (n : ℕ) (O : Set X3.{u}) (s : C(Delta n, ↥O))
    (c : GridE3) (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ w, ‖(s w).val.down - c‖ ≤ ε / 2)
    (hball : Metric.closedBall c ε ⊆ physicalOpen O) :
    SimplexCarrier O (ε / 12) n s where
  center := c
  radius := ε / 2
  bound := hs
  margin := by
    intro y hy
    apply hball
    have hy' : dist y c ≤ ε / 2 + 3 * (ε / 12) := by
      simpa only [Metric.mem_closedBall] using hy
    change dist y c ≤ ε
    linarith

/--
Finite actual simplex families have one positive mesh scale. Every small-diameter
subsimplex then lies in the actual controlled subcomplex. No homology, mesh, or
approximation provider is an original-target input. The diameter condition is the
remaining place at which actual sufficiently iterated subdivision is to be used.
-/
private lemma finite_family_controlled_mesh_scale
    (n m : ℕ) (O : Set X3.{u}) (hO : IsOpen O)
    (s : Fin m → C(Delta n, ↥O)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (j : Fin m) (k : ℕ) (t : C(Delta k, Delta n)),
      (∀ w : Delta k,
        ‖(s j (t w)).val.down -
          (s j (t (StdSimplex.single (0 : Fin (k + 1))))).val.down‖ ≤ ε / 2) →
      Nonempty (SimplexCarrier O (ε / 12) k ((s j).comp t)) := by
  obtain ⟨ε, hε, hballs⟩ := finite_simplex_family_uniform_clearance n m O hO s
  refine ⟨ε, hε, ?_⟩
  intro j k t hdiam
  refine ⟨carrierOfClearanceAndDiameter k O ((s j).comp t)
    (s j (t (StdSimplex.single (0 : Fin (k + 1))))).val.down ε hε hdiam ?_⟩
  exact hballs j (t (StdSimplex.single (0 : Fin (k + 1))))

private theorem m701_actual_singular_generators_span_top
    (Y : Type u) [TopologicalSpace Y] (n : ℕ) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let K := TopCat.toSSet.obj (TopCat.of Y)
    let T : ModuleCat.{u} ℚ := (C.obj (TopCat.of Y)).X n
    let gen : K _⦋n⦌ → T := fun σ =>
      (K.ιChainComplex (R := R) σ).hom (ULift.up (1 : ℚ) : ULift.{u} ℚ)
    Submodule.span ℚ (Set.range gen) = ⊤ := by
  classical
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let K := TopCat.toSSet.obj (TopCat.of Y)
  let T : ModuleCat.{u} ℚ := (C.obj (TopCat.of Y)).X n
  let gen : K _⦋n⦌ → T := fun σ =>
    (K.ιChainComplex (R := R) σ).hom (ULift.up (1 : ℚ) : ULift.{u} ℚ)
  let P : Submodule ℚ T := Submodule.span ℚ (Set.range gen)
  change P = ⊤
  let q : T ⟶ ModuleCat.of ℚ (T ⧸ P) := ModuleCat.ofHom P.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext (X := K) (R := R)
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change P.mkQ ((K.ιChainComplex (R := R) σ).hom a) = 0
    have ha : a = a.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ) := by
      apply ULift.ext
      change a.down = a.down * (1 : ℚ)
      exact (mul_one a.down).symm
    have hunit : gen σ ∈ P := Submodule.subset_span ⟨σ,rfl⟩
    have hm : (K.ιChainComplex (R := R) σ).hom a ∈ P := by
      rw [ha, map_smul]
      exact P.smul_mem a.down hunit
    exact (Submodule.Quotient.mk_eq_zero P).mpr hm
  apply top_unique
  intro z _
  have hzq : P.mkQ z = 0 :=
    congrArg (fun f : T ⟶ ModuleCat.of ℚ (T ⧸ P) => f z) hq
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hzq



private abbrev ActualSimplex (n : ℕ) (O : Set X3.{u}) :=
  (TopCat.toSSet.obj (TopCat.of ↥O)).obj (Opposite.op ⦋n⦌)

private def singularGenerator (n : ℕ) (O : Set X3.{u}) (σ : ActualSimplex n O) :
    (actualC.{u}.obj (TopCat.of ↥O)).X n :=
  ((TopCat.toSSet.obj (TopCat.of ↥O)).ιChainComplex (R := RQ.{u}) σ).hom
    (ULift.up (1 : ℚ) : ULift.{u} ℚ)

/-- Every ACTUAL singular chain uses only finitely many ACTUAL simplex generators. -/
private lemma actual_chain_finite_generators
    (n : ℕ) (O : Set X3.{u}) (z : (actualC.{u}.obj (TopCat.of ↥O)).X n) :
    ∃ F : Finset (ActualSimplex n O),
      z ∈ Submodule.span ℚ (singularGenerator n O '' (F : Set (ActualSimplex n O))) := by
  classical
  have htop := m701_actual_singular_generators_span_top ↥O n
  change Submodule.span ℚ (Set.range (singularGenerator n O)) = ⊤ at htop
  have hz : z ∈ Submodule.span ℚ (Set.range (singularGenerator n O)) := by
    rw [htop]
    trivial
  obtain ⟨T, hT, hzT⟩ := Submodule.mem_span_finite_of_mem_span hz
  let a : ↥T → ActualSimplex n O := fun v => Classical.choose (hT v.property)
  have ha (v : ↥T) : singularGenerator n O (a v) = v.val :=
    Classical.choose_spec (hT v.property)
  let F : Finset (ActualSimplex n O) := Finset.univ.image a
  refine ⟨F, Submodule.span_mono ?_ hzT⟩
  intro v hv
  refine ⟨a ⟨v, hv⟩, ?_, ha ⟨v, hv⟩⟩
  exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩

/-- Literal physical carrier of finitely many actual singular generators. -/
private def actualGeneratorCarrier
    (n : ℕ) (O : Set X3.{u}) (F : Finset (ActualSimplex n O)) : Set GridE3 :=
  ⋃ σ : ↥F, Set.range (physicalSimplex n O
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val))

private lemma actualGeneratorCarrier_isCompact
    (n : ℕ) (O : Set X3.{u}) (F : Finset (ActualSimplex n O)) :
    IsCompact (actualGeneratorCarrier n O F) := by
  exact isCompact_iUnion (fun σ : ↥F => isCompact_range
    (physicalSimplex n O
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val)).continuous)

private lemma actualGeneratorCarrier_subset
    (n : ℕ) (O : Set X3.{u}) (F : Finset (ActualSimplex n O)) :
    actualGeneratorCarrier n O F ⊆ physicalOpen O := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨σ, w, rfl⟩
  change (ULift.up
    (((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val) w).val.down :
      X3.{u}) ∈ O
  exact (((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val) w).property

/--
First closed finite-cycle bridge: EVERY actual degree-n chain has one actual
finite compact physical carrier. No freeness/chain-representation input occurs.
-/
private lemma actual_chain_finite_compact_carrier
    (n : ℕ) (O : Set X3.{u}) (z : (actualC.{u}.obj (TopCat.of ↥O)).X n) :
    ∃ F : Finset (ActualSimplex n O),
      z ∈ Submodule.span ℚ (singularGenerator n O '' (F : Set (ActualSimplex n O))) ∧
      IsCompact (actualGeneratorCarrier n O F) ∧
      actualGeneratorCarrier n O F ⊆ physicalOpen O := by
  obtain ⟨F, hF⟩ := actual_chain_finite_generators n O z
  exact ⟨F, hF, actualGeneratorCarrier_isCompact n O F,
    actualGeneratorCarrier_subset n O F⟩

/--
The positive grid scale is chosen AFTER the actual finite chain. In particular,
there is no fixed-positive-mesh endomorphism of the full complement complex.
-/
private lemma actual_chain_uniform_clearance
    (n : ℕ) (O : Set X3.{u}) (hO : IsOpen O)
    (z : (actualC.{u}.obj (TopCat.of ↥O)).X n) :
    ∃ (F : Finset (ActualSimplex n O)) (ε : ℝ), 0 < ε ∧
      z ∈ Submodule.span ℚ (singularGenerator n O '' (F : Set (ActualSimplex n O))) ∧
      ∀ (σ : ↥F) (w : Delta n),
        Metric.closedBall
          (((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val) w).val.down ε ⊆
            physicalOpen O := by
  obtain ⟨F, hF, hcompact, hsubset⟩ := actual_chain_finite_compact_carrier n O z
  obtain ⟨ε, hε, hballs⟩ := compact_physical_uniform_closedBall_clearance O hO
    (actualGeneratorCarrier n O F) hcompact hsubset
  refine ⟨F, ε, hε, hF, ?_⟩
  intro σ w
  apply hballs
  exact Set.mem_iUnion.mpr ⟨σ, ⟨w, rfl⟩⟩

end M708ControlledGridRoundingSource

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualControlledGridRounding

open M708ControlledGridRoundingSource in
/-- Actual finite-chain clearance and controlled-domain literal grid rounding. -/
theorem actual_controlled_grid_rounding :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (O : Set X), IsOpen O →
let Y : TopCat.{u} := TopCat.of ↥O
let Sing := TopCat.toSSet.obj Y
let gen : Sing.obj (Opposite.op ⦋3⦌) → (C.obj Y).X 3 := fun σ =>
  (Sing.ιChainComplex (R := R) σ).hom (ULift.up (1 : ℚ) : ULift.{u} ℚ)
∀ z : (C.obj Y).X 3,
∃ (F : Finset (Sing.obj (Opposite.op ⦋3⦌))) (ε : ℝ), 0 < ε ∧
  z ∈ Submodule.span ℚ (gen '' (F : Set (Sing.obj (Opposite.op ⦋3⦌)))) ∧
  (∀ (σ : ↥F) (w : StdSimplex ℝ (Fin 4)),
    Metric.closedBall ((Y.toSSetObjEquiv (Opposite.op ⦋3⦌) σ.val) w).val.down ε ⊆
      (fun x : E => (ULift.up x : X)) ⁻¹' O) ∧
  ∃ (S : Sing.Subcomplex) (B : S.toSSet ⟶ Sing),
    (∀ (n : ℕ) (σ : Sing.obj (Opposite.op ⦋n⦌)),
      σ ∈ S.obj (Opposite.op ⦋n⦌) ↔
        ∃ (c : E) (r : ℝ),
          (∀ w : StdSimplex ℝ (Fin (n + 1)),
            ‖((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) w).val.down - c‖ ≤ r) ∧
          Metric.closedBall c (r + 3 * (ε / 12)) ⊆
            (fun x : E => (ULift.up x : X)) ⁻¹' O) ∧
    (∀ (n : ℕ) (σ : ↥(S.obj (Opposite.op ⦋n⦌)))
        (w : StdSimplex ℝ (Fin (n + 1))),
      ((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) (B.app (Opposite.op ⦋n⦌) σ)) w).val.down =
        ∑ i : Fin (n + 1), w.weights i •
          WithLp.toLp 2 (fun j : Fin 3 => (ε / 12) *
            (Int.floor
              ((((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ.val)
                (StdSimplex.single i)).val.down j) / (ε / 12)) : ℝ))) ∧
    ∃ P : _root_.Homotopy
      (SSet.chainComplexMap S.ι R) (SSet.chainComplexMap B R),
      ∀ (zS : (SSet.chainComplex S.toSSet R).X 3),
        ((SSet.chainComplex S.toSSet R).d 3 2).hom zS = 0 →
        ∃ b : (C.obj Y).X 4,
          ((C.obj Y).d 4 3).hom b =
            ((SSet.chainComplexMap S.ι R).f 3).hom zS -
            ((SSet.chainComplexMap B R).f 3).hom zS := by
  dsimp only
  intro O hO z
  obtain ⟨F, ε, hε, hspan, hballs⟩ := actual_chain_uniform_clearance 3 O hO z
  let δ : ℝ := ε / 12
  have hδ : 0 < δ := div_pos hε (by norm_num)
  refine ⟨F, ε, hε, hspan, hballs, carrierSmall O δ,
    smallRoundedSSetMap O δ hδ, ?_, ?_, actualControlledRoundingChainHomotopy O δ hδ, ?_⟩
  · intro n σ
    change Nonempty (SimplexCarrier O δ n
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ)) ↔ _
    constructor
    · rintro ⟨a⟩
      exact ⟨a.center, a.radius, a.bound, a.margin⟩
    · rintro ⟨c, r, hb, hm⟩
      exact ⟨⟨c, r, hb, hm⟩⟩
  · intro n σ w
    let a := chosenCarrier O δ (Opposite.op ⦋n⦌) σ
    change ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌))
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)).symm
        (roundedSimplexMap n O δ hδ
          ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val)
          a.center a.radius a.bound a.margin)) w).val.down = _
    rw [Equiv.apply_symm_apply]
    exact affineVertices_sum
      (fun i => roundedVertex δ
        (((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌)) σ.val)
          (StdSimplex.single i)).val.down) w
  · intro zS hzS
    exact actual_controlled_cycle_rounding_boundary O δ hδ zS hzS

end KnotHolonomy.ProofExecution20261021.Task0304ActualControlledGridRounding
