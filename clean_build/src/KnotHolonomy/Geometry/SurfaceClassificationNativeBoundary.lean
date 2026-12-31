import KnotHolonomy.Geometry.SurfaceClassificationHomology
import KnotHolonomy.Geometry.PuncturedTorusCharts

/-!
# Native boundary of the literal classification quotients

This module constructs the local topology of the actual closed-disc quotient.
The original native boundary, literal h maps and all closed corners remain the
same objects as the fixed classification API. No boundary conclusion is a field.
-/

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary

open Set Complex
open scoped Manifold ContDiff
open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceClassificationHomology

/-- The exact Fourier boundary parameter on the existing closed disc. -/
def scaledBoundaryPoint (d x : ℝ) : Complex.ClosedUnitDisc :=
  Complex.ClosedUnitDisc.bdyPtOfReal (x / d)

/-- Literal unpaired h edge, including BOTH raw endpoints. -/
def literalBoundaryPoint (d : ℝ) (i : ℕ) (t : ℝ) : Complex.ClosedUnitDisc :=
  scaledBoundaryPoint d (-(3 * (i : ℝ) + 1 + t))

theorem boundaryPoint_eq_iff_integer (x y : ℝ) :
    Complex.ClosedUnitDisc.bdyPtOfReal x = Complex.ClosedUnitDisc.bdyPtOfReal y ↔
      ∃ k : ℤ, x = y + (k : ℝ) := by
  rw [Subtype.ext_iff]
  change ((Real.fourierChar x : Circle) : ℂ) =
    ((Real.fourierChar y : Circle) : ℂ) ↔ _
  rw [Circle.coe_inj]
  change Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔ _
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    calc
      2 * Real.pi * x = 2 * Real.pi * y + (k : ℝ) * (2 * Real.pi) := hk
      _ = (2 * Real.pi) * (y + (k : ℝ)) := by ring
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩

theorem scaledBoundaryPoint_eq_iff_integer {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    scaledBoundaryPoint d x = scaledBoundaryPoint d y ↔
      ∃ k : ℤ, x = y + (k : ℝ) * d := by
  rw [scaledBoundaryPoint, scaledBoundaryPoint, boundaryPoint_eq_iff_integer]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hh := congrArg (fun z : ℝ => z * d) hk
    field_simp [hd.ne'] at hh
    nlinarith [hh]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp [hd.ne']

@[simp] theorem scaledBoundaryPoint_add_period {d : ℝ} (hd : 0 < d) (x : ℝ) :
    scaledBoundaryPoint d (x + d) = scaledBoundaryPoint d x :=
  (scaledBoundaryPoint_eq_iff_integer hd _ _).mpr ⟨1, by norm_num⟩

/-- A closed period interval cannot identify an interior point with another
coordinate. This includes raw corner endpoints on the other argument. -/
theorem scaledBoundaryPoint_eq_iff_closed_open {d : ℝ} (hd : 0 < d) {x y : ℝ}
    (hx : x ∈ Icc (-d) 0) (hy : y ∈ Ioo (-d) 0) :
    scaledBoundaryPoint d x = scaledBoundaryPoint d y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (scaledBoundaryPoint_eq_iff_integer hd x y).mp h
    have hkl : (-1 : ℝ) < (k : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hd).mp
      nlinarith [hx.1, hy.2]
    have hku : (k : ℝ) < 1 := by
      apply (mul_lt_mul_iff_left₀ hd).mp
      nlinarith [hx.2, hy.1]
    have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
    have hku' : k < (1 : ℤ) := by exact_mod_cast hku
    have hk0 : k = 0 := by omega
    simpa [hk0] using hk
  · intro h
    rw [h]

theorem literalBoundaryPoint_coordinate_mem {n : ℕ} {d : ℝ}
    (hd : (3 * n : ℝ) ≤ d) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    -(3 * (i.val : ℝ) + 1 + (t : ℝ)) ∈ Ioo (-d) 0 := by
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  constructor <;> linarith [t.1, t.2.1, t.2.2]

/-- All physical h points are distinct before taking the endpoint quotient.
In particular different boundary indices never share a raw corner. -/
theorem literalBoundaryPoint_raw_injective {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (s t : Icc (0 : ℝ) 1)
    (h : literalBoundaryPoint d i.val s = literalBoundaryPoint d j.val t) :
    i = j ∧ s = t := by
  have he : 3 * (i.val : ℝ) + 1 + (s : ℝ) =
      3 * (j.val : ℝ) + 1 + (t : ℝ) := by
    have hi := literalBoundaryPoint_coordinate_mem hdn i s
    have hj := literalBoundaryPoint_coordinate_mem hdn j t
    have hh := (scaledBoundaryPoint_eq_iff_closed_open hd0 ⟨hi.1.le, hi.2.le⟩ hj).mp h
    linarith
  have hij : i.val = j.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      linarith [s.2.1, s.2.2, t.2.1, t.2.2]
    · have hstep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
      linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hij' : i = j := Fin.ext hij
  refine ⟨hij', ?_⟩
  apply Subtype.ext
  rw [hij] at he
  linarith


/-- No paired handle point, including any of its closed endpoints, lies on a
literal h edge. This statement uses the exact physical negative h coordinates. -/
theorem literalBoundaryPoint_ne_handle {n : ℕ} {d l : ℝ}
    (hd0 : 0 < d) (hd : l + (3 * n : ℝ) ≤ d)
    (i : Fin n) (t : Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc 0 l) :
    scaledBoundaryPoint d x ≠ literalBoundaryPoint d i.val t := by
  intro he
  obtain ⟨k, hk⟩ := (scaledBoundaryPoint_eq_iff_integer hd0 _ _).mp he
  have ht := literalBoundaryPoint_coordinate_mem (le_refl (3 * n : ℝ)) i t
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hd0).mp
    nlinarith [ht.2, hx.1]
  have hkone : (k : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hd0).mp
    nlinarith [ht.1, hx.2]
  have h0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have h1 : k < (1 : ℤ) := by exact_mod_cast hkone
  omega

/-- The first c endpoint meets an h edge ONLY at its own left corner. -/
theorem literal_c_source_eq_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (x t : Icc (0 : ℝ) 1) :
    scaledBoundaryPoint d (-(3 * (j.val : ℝ) + (x : ℝ))) =
        literalBoundaryPoint d i.val t ↔
      j = i ∧ (x : ℝ) = 1 ∧ (t : ℝ) = 0 := by
  have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
  have hs : -(3 * (j.val : ℝ) + (x : ℝ)) ∈ Icc (-d) 0 := by
    constructor <;> linarith [x.2.1, x.2.2]
  have ht := literalBoundaryPoint_coordinate_mem hdn i t
  rw [show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + (x : ℝ))) =
      literalBoundaryPoint d i.val t) ↔
      -(3 * (j.val : ℝ) + (x : ℝ)) = -(3 * (i.val : ℝ) + 1 + (t : ℝ)) from
    scaledBoundaryPoint_eq_iff_closed_open hd0 hs ht]
  constructor
  · intro he
    have hji : j.val = i.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hji | hij
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
        linarith [x.2.1, x.2.2, t.2.1, t.2.2]
      · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
        linarith [x.2.1, x.2.2, t.2.1, t.2.2]
    refine ⟨Fin.ext hji, ?_, ?_⟩ <;> rw [hji] at he <;>
      linarith [x.2.1, x.2.2, t.2.1, t.2.2]
  · rintro ⟨rfl, hx, ht'⟩
    rw [hx, ht']
    ring

/-- The second c endpoint meets an h edge ONLY at its own right corner. -/
theorem literal_c_target_eq_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (x t : Icc (0 : ℝ) 1) :
    scaledBoundaryPoint d (-(3 * (j.val : ℝ) + 3 - (x : ℝ))) =
        literalBoundaryPoint d i.val t ↔
      j = i ∧ (x : ℝ) = 1 ∧ (t : ℝ) = 1 := by
  have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
  have hs : -(3 * (j.val : ℝ) + 3 - (x : ℝ)) ∈ Icc (-d) 0 := by
    constructor <;> linarith [x.2.1, x.2.2]
  have ht := literalBoundaryPoint_coordinate_mem hdn i t
  rw [show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + 3 - (x : ℝ))) =
      literalBoundaryPoint d i.val t) ↔
      -(3 * (j.val : ℝ) + 3 - (x : ℝ)) = -(3 * (i.val : ℝ) + 1 + (t : ℝ)) from
    scaledBoundaryPoint_eq_iff_closed_open hd0 hs ht]
  constructor
  · intro he
    have hji : j.val = i.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hji | hij
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
        linarith [x.2.1, x.2.2, t.2.1, t.2.2]
      · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
        linarith [x.2.1, x.2.2, t.2.1, t.2.2]
    refine ⟨Fin.ext hji, ?_, ?_⟩ <;> rw [hji] at he <;>
      linarith [x.2.1, x.2.2, t.2.1, t.2.2]
  · rintro ⟨rfl, hx, ht'⟩
    rw [hx, ht']
    ring

/-- Exact candidate orbit of a physical h point. It contains the two raw h
corners precisely when the original parameter is one of these corners. -/
def literalBoundaryOrbit (d : ℝ) (i : ℕ) (t : ℝ) : Set Complex.ClosedUnitDisc :=
  {z | z = literalBoundaryPoint d i t ∨
    ((t = 0 ∨ t = 1) ∧
      (z = literalBoundaryPoint d i 0 ∨ z = literalBoundaryPoint d i 1))}

@[simp] theorem literalBoundaryPoint_mem_orbit (d : ℝ) (i : ℕ) (t : ℝ) :
    literalBoundaryPoint d i t ∈ literalBoundaryOrbit d i t := Or.inl rfl

private theorem literal_c_source_mem_orbit {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (x t : Icc (0 : ℝ) 1) :
    scaledBoundaryPoint d (-(3 * (j.val : ℝ) + (x : ℝ))) ∈
        literalBoundaryOrbit d i.val t ↔
      j = i ∧ (x : ℝ) = 1 ∧ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
  change (_ = _ ∨ ((_ = 0 ∨ _ = 1) ∧ (_ = _ ∨ _ = _))) ↔ _
  rw [literal_c_source_eq_iff hd0 hdn i j x t,
    show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + (x : ℝ))) =
      literalBoundaryPoint d i.val 0) ↔ (j = i ∧ (x : ℝ) = 1 ∧ (0 : ℝ) = 0) from
      literal_c_source_eq_iff hd0 hdn i j x ⟨0, by norm_num⟩,
    show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + (x : ℝ))) =
      literalBoundaryPoint d i.val 1) ↔ (j = i ∧ (x : ℝ) = 1 ∧ (1 : ℝ) = 0) from
      literal_c_source_eq_iff hd0 hdn i j x ⟨1, by norm_num⟩]
  simp only [and_true, one_ne_zero, and_false, or_false]
  tauto

private theorem literal_c_target_mem_orbit {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (x t : Icc (0 : ℝ) 1) :
    scaledBoundaryPoint d (-(3 * (j.val : ℝ) + 3 - (x : ℝ))) ∈
        literalBoundaryOrbit d i.val t ↔
      j = i ∧ (x : ℝ) = 1 ∧ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
  change (_ = _ ∨ ((_ = 0 ∨ _ = 1) ∧ (_ = _ ∨ _ = _))) ↔ _
  rw [literal_c_target_eq_iff hd0 hdn i j x t,
    show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + 3 - (x : ℝ))) =
      literalBoundaryPoint d i.val 0) ↔ (j = i ∧ (x : ℝ) = 1 ∧ (0 : ℝ) = 1) from
      literal_c_target_eq_iff hd0 hdn i j x ⟨0, by norm_num⟩,
    show (scaledBoundaryPoint d (-(3 * (j.val : ℝ) + 3 - (x : ℝ))) =
      literalBoundaryPoint d i.val 1) ↔ (j = i ∧ (x : ℝ) = 1 ∧ (1 : ℝ) = 1) from
      literal_c_target_eq_iff hd0 hdn i j x ⟨1, by norm_num⟩]
  simp only [and_true, zero_ne_one, and_false, false_or]
  tauto

private theorem handle_not_mem_orbit {n : ℕ} {d l : ℝ}
    (hd0 : 0 < d) (hd : l + (3 * n : ℝ) ≤ d)
    (i : Fin n) (t : Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc 0 l) :
    scaledBoundaryPoint d x ∉ literalBoundaryOrbit d i.val t := by
  rintro (h | ⟨_, h | h⟩)
  · exact literalBoundaryPoint_ne_handle hd0 hd i t hx h
  · exact literalBoundaryPoint_ne_handle hd0 hd i ⟨0, by norm_num⟩ hx h
  · exact literalBoundaryPoint_ne_handle hd0 hd i ⟨1, by norm_num⟩ hx h


/-- Saturation under every literal orientable generator, not merely under the
open c edges. Closed handle/c corner endpoints are all included. -/
theorem orientableBoundaryOrbit_saturated (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) :
    ∀ x y, OrientableRel p n x y →
      (x ∈ literalBoundaryOrbit (4 * p + 3 * n) i.val t ↔
        y ∈ literalBoundaryOrbit (4 * p + 3 * n) i.val t) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 4 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 4 * p + 3 * n := by linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  intro x y h
  cases h with
  | a u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    change scaledBoundaryPoint _ (4 * (j.val : ℝ) + (u : ℝ)) ∈ _ ↔
      scaledBoundaryPoint _ (4 * (j.val : ℝ) + 3 - (u : ℝ)) ∈ _
    have hL := handle_not_mem_orbit hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
      (x := 4 * (j.val : ℝ) + (u : ℝ)) (by constructor <;> linarith [u.2.1, u.2.2])
    have hR := handle_not_mem_orbit hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
      (x := 4 * (j.val : ℝ) + 3 - (u : ℝ))
      (by constructor <;> linarith [u.2.1, u.2.2])
    exact iff_of_false hL hR
  | b u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    change scaledBoundaryPoint _ (4 * (j.val : ℝ) + 1 + (u : ℝ)) ∈ _ ↔
      scaledBoundaryPoint _ (4 * (j.val : ℝ) + 4 - (u : ℝ)) ∈ _
    have hL := handle_not_mem_orbit hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
      (x := 4 * (j.val : ℝ) + 1 + (u : ℝ)) (by constructor <;> linarith [u.2.1, u.2.2])
    have hR := handle_not_mem_orbit hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
      (x := 4 * (j.val : ℝ) + 4 - (u : ℝ))
      (by constructor <;> linarith [u.2.1, u.2.2])
    exact iff_of_false hL hR
  | c u j =>
    change scaledBoundaryPoint _ (-(3 * (j.val : ℝ) + (u : ℝ))) ∈ _ ↔
      scaledBoundaryPoint _ (-(3 * (j.val : ℝ) + 3 - (u : ℝ))) ∈ _
    exact (literal_c_source_mem_orbit hd0 hdn i j u t).trans
      (literal_c_target_mem_orbit hd0 hdn i j u t).symm

/-- Saturation under every literal nonorientable generator. The a generators
are the actual SAME-direction pair, and no orientable relation is substituted. -/
theorem nonOrientableBoundaryOrbit_saturated (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) :
    ∀ x y, NonOrientableRel p n x y →
      (x ∈ literalBoundaryOrbit (2 * p + 3 * n) i.val t ↔
        y ∈ literalBoundaryOrbit (2 * p + 3 * n) i.val t) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 2 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 2 * p + 3 * n := by linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  intro x y h
  cases h with
  | a u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    change scaledBoundaryPoint _ (2 * (j.val : ℝ) + (u : ℝ)) ∈ _ ↔
      scaledBoundaryPoint _ (2 * (j.val : ℝ) + 1 + (u : ℝ)) ∈ _
    have hL := handle_not_mem_orbit hd0 (le_refl (2 * p + 3 * n : ℝ)) i t
      (x := 2 * (j.val : ℝ) + (u : ℝ)) (by constructor <;> linarith [u.2.1, u.2.2])
    have hR := handle_not_mem_orbit hd0 (le_refl (2 * p + 3 * n : ℝ)) i t
      (x := 2 * (j.val : ℝ) + 1 + (u : ℝ))
      (by constructor <;> linarith [u.2.1, u.2.2])
    exact iff_of_false hL hR
  | c u j =>
    change scaledBoundaryPoint _ (-(3 * (j.val : ℝ) + (u : ℝ))) ∈ _ ↔
      scaledBoundaryPoint _ (-(3 * (j.val : ℝ) + 3 - (u : ℝ))) ∈ _
    exact (literal_c_source_mem_orbit hd0 hdn i j u t).trans
      (literal_c_target_mem_orbit hd0 hdn i j u t).symm

/-- The two literal closed h corners are identified by the existing c relation. -/
theorem orientableBoundaryRaw_endpoints (p n : ℕ) (i : Fin n) :
    Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val 0) =
      Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val 1) := by
  simpa [orientableBoundaryParameter, literalBoundaryPoint, scaledBoundaryPoint] using
    orientableBoundaryParameter_endpoints p n i

theorem nonOrientableBoundaryRaw_endpoints (p n : ℕ) (i : Fin n) :
    Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val 0) =
      Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val 1) := by
  simpa [nonOrientableBoundaryParameter, literalBoundaryPoint, scaledBoundaryPoint] using
    nonOrientableBoundaryParameter_endpoints p n i

/-- ALL representatives of a literal orientable h point are computed. No
closure path through a handle or a different h circle is omitted. -/
theorem orientable_quot_eq_boundary_iff (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) (z : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p n) z =
        Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val t) ↔
      z ∈ literalBoundaryOrbit (4 * p + 3 * n) i.val t := by
  constructor
  · intro h
    exact (actualSaturatedEqvGen_mem_iff _ _
      (orientableBoundaryOrbit_saturated p n i t) (Quot.eqvGen_exact h.symm)).mp
      (literalBoundaryPoint_mem_orbit _ _ _)
  · rintro (rfl | ⟨ht, hz⟩)
    · rfl
    · rcases ht with ht | ht <;> rcases hz with rfl | rfl
      · rw [ht]
      · simpa [ht] using (orientableBoundaryRaw_endpoints p n i).symm
      · simpa [ht] using orientableBoundaryRaw_endpoints p n i
      · rw [ht]

/-- ALL representatives of a literal nonorientable h point are computed using
its genuine EqvGen, with the closed c corners retained. -/
theorem nonOrientable_quot_eq_boundary_iff (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) (z : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) z =
        Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val t) ↔
      z ∈ literalBoundaryOrbit (2 * p + 3 * n) i.val t := by
  constructor
  · intro h
    exact (actualSaturatedEqvGen_mem_iff _ _
      (nonOrientableBoundaryOrbit_saturated p n i t) (Quot.eqvGen_exact h.symm)).mp
      (literalBoundaryPoint_mem_orbit _ _ _)
  · rintro (rfl | ⟨ht, hz⟩)
    · rfl
    · rcases ht with ht | ht <;> rcases hz with rfl | rfl
      · rw [ht]
      · simpa [ht] using (nonOrientableBoundaryRaw_endpoints p n i).symm
      · simpa [ht] using nonOrientableBoundaryRaw_endpoints p n i
      · rw [ht]


private theorem literalBoundaryPoint_mem_orbit_Ico_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdn : (3 * n : ℝ) ≤ d)
    (i j : Fin n) (s t : Ico (0 : ℝ) 1) :
    literalBoundaryPoint d j.val t ∈ literalBoundaryOrbit d i.val s ↔
      j = i ∧ (t : ℝ) = (s : ℝ) := by
  constructor
  · rintro (h | ⟨hs, ht⟩)
    · obtain ⟨hji, hts⟩ := literalBoundaryPoint_raw_injective hd0 hdn j i
        ⟨t, t.2.1, t.2.2.le⟩ ⟨s, s.2.1, s.2.2.le⟩ h
      exact ⟨hji, congrArg (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) hts⟩
    · have hs0 : (s : ℝ) = 0 := hs.resolve_right (ne_of_lt s.2.2)
      rcases ht with ht | ht
      · obtain ⟨hji, ht0⟩ := literalBoundaryPoint_raw_injective hd0 hdn j i
          ⟨t, t.2.1, t.2.2.le⟩ ⟨0, by norm_num⟩ ht
        exact ⟨hji, (congrArg Subtype.val ht0).trans hs0.symm⟩
      · obtain ⟨_, ht1⟩ := literalBoundaryPoint_raw_injective hd0 hdn j i
          ⟨t, t.2.1, t.2.2.le⟩ ⟨1, by norm_num⟩ ht
        have he : (t : ℝ) = 1 := congrArg Subtype.val ht1
        exact (ne_of_lt t.2.2 he).elim
  · rintro ⟨rfl, ht⟩
    left
    rw [ht]

/-- Chosen half-open representative of the actual native Circle. The quotient
endpoint 1 is deliberately excluded from the representative interval. -/
def circleParameter (z : Circle) : Ico (0 : ℝ) 1 :=
  ⟨(AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm z) : ℝ),
    by simpa using (AddCircle.equivIco (1 : ℝ) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm z)).property⟩

theorem circleParameter_recovers (z : Circle) :
    AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)
      ((circleParameter z : ℝ) : AddCircle (1 : ℝ)) = z := by
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)
    ((AddCircle.equivIco (1 : ℝ) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).symm z) : ℝ) :
        AddCircle (1 : ℝ)) = z
  rw [AddCircle.coe_equivIco]
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).apply_symm_apply z

theorem orientableBoundaryCircle_at_parameter (p n : ℕ) (i : Fin n) (z : Circle) :
    orientableBoundaryCircle p n i z = Quot.mk (OrientableRel p n)
      (literalBoundaryPoint (4 * p + 3 * n) i.val (circleParameter z)) := by
  have h := circleOfPeriodicParameter_at _ (orientableBoundaryParameter p n i)
    (orientableBoundaryParameter_endpoints p n i) (circleParameter z) (circleParameter z).property
  rw [circleParameter_recovers] at h
  exact h

theorem nonOrientableBoundaryCircle_at_parameter (p n : ℕ) (i : Fin n) (z : Circle) :
    nonOrientableBoundaryCircle p n i z = Quot.mk (NonOrientableRel p n)
      (literalBoundaryPoint (2 * p + 3 * n) i.val (circleParameter z)) := by
  have h := circleOfPeriodicParameter_at _ (nonOrientableBoundaryParameter p n i)
    (nonOrientableBoundaryParameter_endpoints p n i) (circleParameter z) (circleParameter z).property
  rw [circleParameter_recovers] at h
  exact h

/-- Genuine injectivity of the WHOLE native disjoint union of all written
orientable h circles, including their glued corners. -/
theorem orientableBoundaryCircles_injective (p n : ℕ) :
    Function.Injective (fun z : Fin n × Circle => orientableBoundaryCircle p n z.1 z.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 4 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 4 * p + 3 * n := by linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  change orientableBoundaryCircle p n i s = orientableBoundaryCircle p n j t at h
  rw [orientableBoundaryCircle_at_parameter, orientableBoundaryCircle_at_parameter] at h
  have hm := (orientable_quot_eq_boundary_iff p n j
    ⟨circleParameter t, (circleParameter t).2.1, (circleParameter t).2.2.le⟩ _).mp h
  obtain ⟨hij, hst⟩ := (literalBoundaryPoint_mem_orbit_Ico_iff hd0 hdn j i
    (circleParameter t) (circleParameter s)).mp hm
  refine Prod.ext hij ?_
  rw [← circleParameter_recovers s, ← circleParameter_recovers t, hst]

/-- Genuine injectivity of the WHOLE native disjoint union of all written
nonorientable h circles. It uses the literal same-direction handle relation. -/
theorem nonOrientableBoundaryCircles_injective (p n : ℕ) :
    Function.Injective (fun z : Fin n × Circle => nonOrientableBoundaryCircle p n z.1 z.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 2 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 2 * p + 3 * n := by linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  change nonOrientableBoundaryCircle p n i s = nonOrientableBoundaryCircle p n j t at h
  rw [nonOrientableBoundaryCircle_at_parameter, nonOrientableBoundaryCircle_at_parameter] at h
  have hm := (nonOrientable_quot_eq_boundary_iff p n j
    ⟨circleParameter t, (circleParameter t).2.1, (circleParameter t).2.2.le⟩ _).mp h
  obtain ⟨hij, hst⟩ := (literalBoundaryPoint_mem_orbit_Ico_iff hd0 hdn j i
    (circleParameter t) (circleParameter s)).mp hm
  refine Prod.ext hij ?_
  rw [← circleParameter_recovers s, ← circleParameter_recovers t, hst]


/-- Actual continuous map of the entire finite disjoint union of h circles. -/
def orientableBoundaryMap (p n : ℕ) : C(Fin n × Circle, Quot (OrientableRel p n)) :=
  ContinuousMap.uncurry ⟨orientableBoundaryCircle p n, continuous_of_discreteTopology⟩

def nonOrientableBoundaryMap (p n : ℕ) : C(Fin n × Circle, Quot (NonOrientableRel p n)) :=
  ContinuousMap.uncurry ⟨nonOrientableBoundaryCircle p n, continuous_of_discreteTopology⟩

@[simp] theorem orientableBoundaryMap_apply (p n : ℕ) (z : Fin n × Circle) :
    orientableBoundaryMap p n z = orientableBoundaryCircle p n z.1 z.2 := rfl

@[simp] theorem nonOrientableBoundaryMap_apply (p n : ℕ) (z : Fin n × Circle) :
    nonOrientableBoundaryMap p n z = nonOrientableBoundaryCircle p n z.1 z.2 := rfl

theorem orientableBoundaryMap_range (p n : ℕ) :
    range (orientableBoundaryMap p n) = orientableWrittenBoundary p n := by
  ext z
  simp only [orientableWrittenBoundary, mem_range, mem_iUnion, Prod.exists,
    orientableBoundaryMap_apply]

theorem nonOrientableBoundaryMap_range (p n : ℕ) :
    range (nonOrientableBoundaryMap p n) = nonOrientableWrittenBoundary p n := by
  ext z
  simp only [nonOrientableWrittenBoundary, mem_range, mem_iUnion, Prod.exists,
    nonOrientableBoundaryMap_apply]

/-- This is the written-boundary range homeomorphism. Its Hausdorff premise is
a generic topology property, not an intrinsic-boundary equality certificate. -/
def orientableWrittenBoundaryHomeomorph (p n : ℕ) [T2Space (Quot (OrientableRel p n))] :
    (Fin n × Circle) ≃ₜ orientableWrittenBoundary p n :=
  ((orientableBoundaryMap p n).continuous.isClosedEmbedding
    (orientableBoundaryCircles_injective p n)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (orientableBoundaryMap_range p n))

def nonOrientableWrittenBoundaryHomeomorph (p n : ℕ)
    [T2Space (Quot (NonOrientableRel p n))] :
    (Fin n × Circle) ≃ₜ nonOrientableWrittenBoundary p n :=
  ((nonOrientableBoundaryMap p n).continuous.isClosedEmbedding
    (nonOrientableBoundaryCircles_injective p n)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (nonOrientableBoundaryMap_range p n))

@[simp] theorem orientableWrittenBoundaryHomeomorph_apply (p n : ℕ)
    [T2Space (Quot (OrientableRel p n))] (z : Fin n × Circle) :
    (orientableWrittenBoundaryHomeomorph p n z).val =
      orientableBoundaryCircle p n z.1 z.2 := rfl

@[simp] theorem nonOrientableWrittenBoundaryHomeomorph_apply (p n : ℕ)
    [T2Space (Quot (NonOrientableRel p n))] (z : Fin n × Circle) :
    (nonOrientableWrittenBoundaryHomeomorph p n z).val =
      nonOrientableBoundaryCircle p n z.1 z.2 := rfl

/-- The zero-boundary model has no written h points. Intrinsic native emptiness
will follow from the actual local quotient charts, rather than from this name. -/
@[simp] theorem orientableWrittenBoundary_zero (p : ℕ) :
    orientableWrittenBoundary p 0 = ∅ := by simp [orientableWrittenBoundary]

@[simp] theorem nonOrientableWrittenBoundary_zero (p : ℕ) :
    nonOrientableWrittenBoundary p 0 = ∅ := by simp [nonOrientableWrittenBoundary]


/-- Logarithmic collar height on the SAME literal closed complex disc. -/
def rawDiscLogCoordinates (z : Complex.ClosedUnitDisc) : ℝ × Ici (0 : ℝ) :=
  (z.val.arg, ⟨-Real.log ‖z.val‖, by
    have hz : ‖z.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz)⟩)

/-- Actual inverse: no section or inverse certificate is an argument. -/
def rawDiscLogInverse (q : ℝ × Ici (0 : ℝ)) : Complex.ClosedUnitDisc :=
  ⟨Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I), by
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [Complex.norm_exp]
    simpa using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.2.property))⟩

private theorem rawDiscLogInverse_exponent (q : ℝ × Ici (0 : ℝ)) :
    (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I).im = q.1 := by simp

private theorem rawDiscLogCoordinates_exponent (z : Complex.ClosedUnitDisc) :
    -((rawDiscLogCoordinates z).2.val : ℂ) +
      ((rawDiscLogCoordinates z).1 : ℂ) * Complex.I = Complex.log z.val := by
  apply Complex.ext <;> simp [rawDiscLogCoordinates, Complex.log_re, Complex.log_im]

/-- Genuine raw open half-plane chart at every positive-axis disc point.
Rotations of this chart supply every raw edge/corner sheet. Quotient gluing is
proved separately; this chart does not label the entire seam as boundary. -/
def rawDiscLogChart : OpenPartialHomeomorph Complex.ClosedUnitDisc (ℝ × Ici (0 : ℝ)) where
  toFun := rawDiscLogCoordinates
  invFun := rawDiscLogInverse
  source := Subtype.val ⁻¹' Complex.slitPlane
  target := {q | q.1 ∈ Ioo (-Real.pi) Real.pi}
  map_source' := by
    intro z hz
    have hh := Complex.expOpenPartialHomeomorph.symm.map_source hz
    change (Complex.log z.val).im ∈ Ioo (-Real.pi) Real.pi at hh
    simpa [rawDiscLogCoordinates, Complex.log_im] using hh
  map_target' := by
    intro q hq
    change Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I) ∈ Complex.slitPlane
    apply Complex.expOpenPartialHomeomorph.map_source
    change (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I).im ∈ Ioo (-Real.pi) Real.pi
    simpa using hq
  left_inv' := by
    intro z hz
    apply Subtype.ext
    change Complex.exp (-((rawDiscLogCoordinates z).2.val : ℂ) +
      ((rawDiscLogCoordinates z).1 : ℂ) * Complex.I) = z.val
    rw [rawDiscLogCoordinates_exponent]
    exact Complex.exp_log (Complex.slitPlane_ne_zero hz)
  right_inv' := by
    intro q hq
    have hs : (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I) ∈
        Complex.expOpenPartialHomeomorph.source := by
      change (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I).im ∈ Ioo (-Real.pi) Real.pi
      simpa using hq
    have hh := Complex.expOpenPartialHomeomorph.left_inv hs
    change Complex.log (Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)) =
      -(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I at hh
    change rawDiscLogCoordinates (rawDiscLogInverse q) = q
    apply Prod.ext
    · simpa [rawDiscLogCoordinates, rawDiscLogInverse, Complex.log_im] using
        congrArg Complex.im hh
    · apply Subtype.ext
      simpa [rawDiscLogCoordinates, rawDiscLogInverse, Complex.log_re] using
        congrArg (fun z : ℂ => -z.re) hh
  open_source := Complex.isOpen_slitPlane.preimage continuous_subtype_val
  open_target := isOpen_Ioo.preimage continuous_fst
  continuousOn_toFun := by
    have hl : ContinuousOn (fun z : Complex.ClosedUnitDisc => Complex.log z.val)
        (Subtype.val ⁻¹' Complex.slitPlane) :=
      Complex.expOpenPartialHomeomorph.symm.continuousOn.comp
        continuous_subtype_val.continuousOn (by intro z hz; exact hz)
    have him := Complex.continuous_im.comp_continuousOn hl
    have hre := Complex.continuous_re.comp_continuousOn hl
    have hheight : ContinuousOn (fun z : Complex.ClosedUnitDisc => (rawDiscLogCoordinates z).2)
        (Subtype.val ⁻¹' Complex.slitPlane) := by
      intro z hz
      apply tendsto_subtype_rng.mpr
      have hh := hre.neg z hz
      change Filter.Tendsto _ _ _ at hh
      convert hh using 1 <;> first | rfl |
        (ext x; simp [rawDiscLogCoordinates, Function.comp_def, Complex.log_re])
    have harg : ContinuousOn (fun z : Complex.ClosedUnitDisc => (rawDiscLogCoordinates z).1)
        (Subtype.val ⁻¹' Complex.slitPlane) := by
      simpa only [rawDiscLogCoordinates, Function.comp_def, Complex.log_im] using him
    exact harg.prodMk hheight
  continuousOn_invFun := by
    have hi : Continuous rawDiscLogInverse := by
      apply Continuous.subtype_mk
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).neg.add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
    exact hi.continuousOn

/-- Genuine raw chart with the existing native half-plane model, preserving
its first nonnegative coordinate as logarithmic inward height. -/
def rawDiscNativeChart :
    OpenPartialHomeomorph Complex.ClosedUnitDisc SurfaceLocalGeometry.HalfPlane :=
  rawDiscLogChart.transHomeomorph PuncturedTorusCharts.halfSpaceHomeomorph


/-- Rotation of the actual original closed disc, with an explicit native
inverse. It creates no substitute face or new quotient relation. -/
def rawDiscMultiply (u : Circle) (z : Complex.ClosedUnitDisc) : Complex.ClosedUnitDisc :=
  ⟨(u : ℂ) * z.val, by
    have hz : ‖z.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
    exact hz⟩

def rawDiscRotation (u : Circle) : Complex.ClosedUnitDisc ≃ₜ Complex.ClosedUnitDisc where
  toFun := rawDiscMultiply u
  invFun := rawDiscMultiply u⁻¹
  left_inv z := by
    apply Subtype.ext
    change ((u⁻¹ : Circle) : ℂ) * ((u : ℂ) * z.val) = z.val
    rw [← mul_assoc, ← Circle.coe_mul]
    simp
  right_inv z := by
    apply Subtype.ext
    change (u : ℂ) * (((u⁻¹ : Circle) : ℂ) * z.val) = z.val
    rw [← mul_assoc, ← Circle.coe_mul]
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val

/-- Raw native half-plane sheet at any literal edge or corner argument.
Actual quotient charts will glue these sheets along their computed pairings. -/
def rawDiscNativeChartAt (u : Circle) :
    OpenPartialHomeomorph Complex.ClosedUnitDisc SurfaceLocalGeometry.HalfPlane :=
  (rawDiscRotation u⁻¹).toOpenPartialHomeomorph.trans rawDiscNativeChart


/-- Actual affine Fourier boundary parameter, with both interval endpoints. -/
def scaledBoundarySegment (d a b : ℝ) : C(Icc (0 : ℝ) 1, Complex.ClosedUnitDisc) :=
  ⟨fun t => scaledBoundaryPoint d (a + b * (t : ℝ)),
    continuous_actualDiscBoundaryPoints.comp (by fun_prop)⟩

abbrev OrientablePairIndex (p n : ℕ) := (Fin p ⊕ Fin p) ⊕ Fin n
abbrev NonOrientablePairIndex (p n : ℕ) := Fin p ⊕ Fin n

def orientableRawPairLeft (p n : ℕ) :
    OrientablePairIndex p n → C(Icc (0 : ℝ) 1, Complex.ClosedUnitDisc)
  | .inl (.inl i) => scaledBoundarySegment (4 * p + 3 * n) (4 * (i.val : ℝ)) 1
  | .inl (.inr i) => scaledBoundarySegment (4 * p + 3 * n) (4 * (i.val : ℝ) + 1) 1
  | .inr i => scaledBoundarySegment (4 * p + 3 * n) (-(3 * (i.val : ℝ))) (-1)

def orientableRawPairRight (p n : ℕ) :
    OrientablePairIndex p n → C(Icc (0 : ℝ) 1, Complex.ClosedUnitDisc)
  | .inl (.inl i) => scaledBoundarySegment (4 * p + 3 * n) (4 * (i.val : ℝ) + 3) (-1)
  | .inl (.inr i) => scaledBoundarySegment (4 * p + 3 * n) (4 * (i.val : ℝ) + 4) (-1)
  | .inr i => scaledBoundarySegment (4 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3) 1

def nonOrientableRawPairLeft (p n : ℕ) :
    NonOrientablePairIndex p n → C(Icc (0 : ℝ) 1, Complex.ClosedUnitDisc)
  | .inl i => scaledBoundarySegment (2 * p + 3 * n) (2 * (i.val : ℝ)) 1
  | .inr i => scaledBoundarySegment (2 * p + 3 * n) (-(3 * (i.val : ℝ))) (-1)

def nonOrientableRawPairRight (p n : ℕ) :
    NonOrientablePairIndex p n → C(Icc (0 : ℝ) 1, Complex.ClosedUnitDisc)
  | .inl i => scaledBoundarySegment (2 * p + 3 * n) (2 * (i.val : ℝ) + 1) 1
  | .inr i => scaledBoundarySegment (2 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3) 1

/-- The actual compact support of the primitive pairings. h interiors are
excluded, whereas every closed paired corner is retained. -/
def orientablePairedRawSet (p n : ℕ) : Set Complex.ClosedUnitDisc :=
  ⋃ j : OrientablePairIndex p n,
    range (orientableRawPairLeft p n j) ∪ range (orientableRawPairRight p n j)

def nonOrientablePairedRawSet (p n : ℕ) : Set Complex.ClosedUnitDisc :=
  ⋃ j : NonOrientablePairIndex p n,
    range (nonOrientableRawPairLeft p n j) ∪ range (nonOrientableRawPairRight p n j)

theorem orientablePairedRawSet_compact (p n : ℕ) : IsCompact (orientablePairedRawSet p n) :=
  isCompact_iUnion fun j => (isCompact_range (orientableRawPairLeft p n j).continuous).union
    (isCompact_range (orientableRawPairRight p n j).continuous)

theorem nonOrientablePairedRawSet_compact (p n : ℕ) : IsCompact (nonOrientablePairedRawSet p n) :=
  isCompact_iUnion fun j => (isCompact_range (nonOrientableRawPairLeft p n j).continuous).union
    (isCompact_range (nonOrientableRawPairRight p n j).continuous)

theorem orientableRawPair_rel (p n : ℕ) (j : OrientablePairIndex p n)
    (t : Icc (0 : ℝ) 1) :
    OrientableRel p n (orientableRawPairLeft p n j t) (orientableRawPairRight p n j t) := by
  rcases j with (i | i) | i
  · convert OrientableRel.a t i using 1 <;>
      simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
        ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
  · convert OrientableRel.b t i using 1 <;>
      simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
        ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
  · convert OrientableRel.c t i using 1 <;>
      simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
        ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring

theorem nonOrientableRawPair_rel (p n : ℕ) (j : NonOrientablePairIndex p n)
    (t : Icc (0 : ℝ) 1) :
    NonOrientableRel p n (nonOrientableRawPairLeft p n j t)
      (nonOrientableRawPairRight p n j t) := by
  rcases j with i | i
  · convert NonOrientableRel.a t i using 1 <;>
      simp only [nonOrientableRawPairLeft, nonOrientableRawPairRight, scaledBoundarySegment,
        ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
  · convert NonOrientableRel.c t i using 1 <;>
      simp only [nonOrientableRawPairLeft, nonOrientableRawPairRight, scaledBoundarySegment,
        ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring


theorem orientableRel_iff_rawPair (p n : ℕ) (x y : Complex.ClosedUnitDisc) :
    OrientableRel p n x y ↔ ∃ j : OrientablePairIndex p n, ∃ t : Icc (0 : ℝ) 1,
      orientableRawPairLeft p n j t = x ∧ orientableRawPairRight p n j t = y := by
  constructor
  · intro h
    cases h with
    | a t i =>
      refine ⟨.inl (.inl i), t, ?_, ?_⟩ <;>
        simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
          ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
    | b t i =>
      refine ⟨.inl (.inr i), t, ?_, ?_⟩ <;>
        simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
          ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
    | c t i =>
      refine ⟨.inr i, t, ?_, ?_⟩ <;>
        simp only [orientableRawPairLeft, orientableRawPairRight, scaledBoundarySegment,
          ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
  · rintro ⟨j, t, rfl, rfl⟩
    exact orientableRawPair_rel p n j t

theorem nonOrientableRel_iff_rawPair (p n : ℕ) (x y : Complex.ClosedUnitDisc) :
    NonOrientableRel p n x y ↔ ∃ j : NonOrientablePairIndex p n, ∃ t : Icc (0 : ℝ) 1,
      nonOrientableRawPairLeft p n j t = x ∧ nonOrientableRawPairRight p n j t = y := by
  constructor
  · intro h
    cases h with
    | a t i =>
      refine ⟨.inl i, t, ?_, ?_⟩ <;>
        simp only [nonOrientableRawPairLeft, nonOrientableRawPairRight, scaledBoundarySegment,
          ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
    | c t i =>
      refine ⟨.inr i, t, ?_, ?_⟩ <;>
        simp only [nonOrientableRawPairLeft, nonOrientableRawPairRight, scaledBoundarySegment,
          ContinuousMap.coe_mk, scaledBoundaryPoint] <;> congr 1 <;> ring
  · rintro ⟨j, t, rfl, rfl⟩
    exact nonOrientableRawPair_rel p n j t

theorem orientablePairedRawSet_iff (p n : ℕ) (z : Complex.ClosedUnitDisc) :
    z ∈ orientablePairedRawSet p n ↔
      ∃ w, OrientableRel p n z w ∨ OrientableRel p n w z := by
  constructor
  · intro h
    rcases mem_iUnion.mp h with ⟨j, h | h⟩
    · rcases h with ⟨t, rfl⟩
      exact ⟨orientableRawPairRight p n j t, Or.inl (orientableRawPair_rel p n j t)⟩
    · rcases h with ⟨t, rfl⟩
      exact ⟨orientableRawPairLeft p n j t, Or.inr (orientableRawPair_rel p n j t)⟩
  · rintro ⟨w, h | h⟩
    · obtain ⟨j, t, rfl, rfl⟩ := (orientableRel_iff_rawPair p n _ _).mp h
      exact mem_iUnion.mpr ⟨j, Or.inl ⟨t, rfl⟩⟩
    · obtain ⟨j, t, rfl, rfl⟩ := (orientableRel_iff_rawPair p n _ _).mp h
      exact mem_iUnion.mpr ⟨j, Or.inr ⟨t, rfl⟩⟩

theorem nonOrientablePairedRawSet_iff (p n : ℕ) (z : Complex.ClosedUnitDisc) :
    z ∈ nonOrientablePairedRawSet p n ↔
      ∃ w, NonOrientableRel p n z w ∨ NonOrientableRel p n w z := by
  constructor
  · intro h
    rcases mem_iUnion.mp h with ⟨j, h | h⟩
    · rcases h with ⟨t, rfl⟩
      exact ⟨nonOrientableRawPairRight p n j t, Or.inl (nonOrientableRawPair_rel p n j t)⟩
    · rcases h with ⟨t, rfl⟩
      exact ⟨nonOrientableRawPairLeft p n j t, Or.inr (nonOrientableRawPair_rel p n j t)⟩
  · rintro ⟨w, h | h⟩
    · obtain ⟨j, t, rfl, rfl⟩ := (nonOrientableRel_iff_rawPair p n _ _).mp h
      exact mem_iUnion.mpr ⟨j, Or.inl ⟨t, rfl⟩⟩
    · obtain ⟨j, t, rfl, rfl⟩ := (nonOrientableRel_iff_rawPair p n _ _).mp h
      exact mem_iUnion.mpr ⟨j, Or.inr ⟨t, rfl⟩⟩

/-- Genuinely open free part of the actual primitive quotient. Paired corners
are excluded here and must be supplied by separate glued-star charts. -/
def orientableFreeRaw (p n : ℕ) : TopologicalSpace.Opens Complex.ClosedUnitDisc :=
  ⟨(orientablePairedRawSet p n)ᶜ, (orientablePairedRawSet_compact p n).isClosed.isOpen_compl⟩

def nonOrientableFreeRaw (p n : ℕ) : TopologicalSpace.Opens Complex.ClosedUnitDisc :=
  ⟨(nonOrientablePairedRawSet p n)ᶜ, (nonOrientablePairedRawSet_compact p n).isClosed.isOpen_compl⟩

theorem orientableFreeRaw_isOpenEmbedding (p n : ℕ) :
    Topology.IsOpenEmbedding (fun x : orientableFreeRaw p n => Quot.mk (OrientableRel p n) x.val) := by
  apply quotientFreePart_isOpenEmbedding (OrientableRel p n) _ (orientableFreeRaw p n).isOpen
  intro x y h
  constructor
  · exact fun hx => hx ((orientablePairedRawSet_iff p n x).mpr ⟨y, Or.inl h⟩)
  · exact fun hy => hy ((orientablePairedRawSet_iff p n y).mpr ⟨x, Or.inr h⟩)

theorem nonOrientableFreeRaw_isOpenEmbedding (p n : ℕ) :
    Topology.IsOpenEmbedding (fun x : nonOrientableFreeRaw p n => Quot.mk (NonOrientableRel p n) x.val) := by
  apply quotientFreePart_isOpenEmbedding (NonOrientableRel p n) _ (nonOrientableFreeRaw p n).isOpen
  intro x y h
  constructor
  · exact fun hx => hx ((nonOrientablePairedRawSet_iff p n x).mpr ⟨y, Or.inl h⟩)
  · exact fun hy => hy ((nonOrientablePairedRawSet_iff p n y).mpr ⟨x, Or.inr h⟩)


/-- The actual original-disc representative of a Circle value. -/
def rawDiscBoundaryPoint (u : Circle) : Complex.ClosedUnitDisc :=
  ⟨(u : ℂ), by simp⟩

@[simp] theorem rawDiscRotation_inverse_boundary (u : Circle) :
    rawDiscRotation u⁻¹ (rawDiscBoundaryPoint u) = rawDiscBoundaryPoint 1 := by
  apply Subtype.ext
  change ((u⁻¹ : Circle) : ℂ) * (u : ℂ) = (1 : Circle)
  rw [← Circle.coe_mul]
  simp

theorem rawDiscNativeChartAt_mem_source (u : Circle) :
    rawDiscBoundaryPoint u ∈ (rawDiscNativeChartAt u).source := by
  simp only [rawDiscNativeChartAt, rawDiscNativeChart, mfld_simps]
  rw [rawDiscRotation_inverse_boundary]
  change (1 : ℂ) ∈ Complex.slitPlane
  exact Or.inl (by norm_num)

/-- The first native half-plane coordinate of EVERY raw boundary value is
zero. This is a raw-sheet statement and does not yet identify quotient corners. -/
theorem rawDiscNativeChartAt_boundary_normal (u v : Circle) :
    (rawDiscNativeChartAt u (rawDiscBoundaryPoint v)).val 0 = 0 := by
  simp [rawDiscNativeChartAt, rawDiscNativeChart, rawDiscLogChart,
    rawDiscLogCoordinates, rawDiscRotation, rawDiscMultiply, rawDiscBoundaryPoint,
    PuncturedTorusCharts.halfSpaceHomeomorph, PuncturedTorusCharts.planeCoordinates_apply,
    mfld_simps]

theorem orientablePairedRawSet_norm (p n : ℕ) {z : Complex.ClosedUnitDisc}
    (hz : z ∈ orientablePairedRawSet p n) : ‖z.val‖ = 1 := by
  rcases mem_iUnion.mp hz with ⟨j, h | h⟩
  · rcases h with ⟨t, rfl⟩
    rcases j with (i | i) | i <;>
      change ‖((Real.fourierChar _ : Circle) : ℂ)‖ = 1 <;> exact Circle.norm_coe _
  · rcases h with ⟨t, rfl⟩
    rcases j with (i | i) | i <;>
      change ‖((Real.fourierChar _ : Circle) : ℂ)‖ = 1 <;> exact Circle.norm_coe _

theorem nonOrientablePairedRawSet_norm (p n : ℕ) {z : Complex.ClosedUnitDisc}
    (hz : z ∈ nonOrientablePairedRawSet p n) : ‖z.val‖ = 1 := by
  rcases mem_iUnion.mp hz with ⟨j, h | h⟩
  · rcases h with ⟨t, rfl⟩
    rcases j with i | i <;>
      change ‖((Real.fourierChar _ : Circle) : ℂ)‖ = 1 <;> exact Circle.norm_coe _
  · rcases h with ⟨t, rfl⟩
    rcases j with i | i <;>
      change ‖((Real.fourierChar _ : Circle) : ℂ)‖ = 1 <;> exact Circle.norm_coe _

instance orientableFreeRaw_nonempty (p n : ℕ) : Nonempty (orientableFreeRaw p n) := by
  refine ⟨⟨⟨0, by simp⟩, ?_⟩⟩
  intro h
  have hh := orientablePairedRawSet_norm p n h
  simp at hh

instance nonOrientableFreeRaw_nonempty (p n : ℕ) : Nonempty (nonOrientableFreeRaw p n) := by
  refine ⟨⟨⟨0, by simp⟩, ?_⟩⟩
  intro h
  have hh := nonOrientablePairedRawSet_norm p n h
  simp at hh

/-- Actual native quotient chart on the computed open free part. Its source
excludes paired corners; no missing corner chart is assumed by this constructor. -/
def orientableFreeNativeChartAt (p n : ℕ) (u : Circle) :
    OpenPartialHomeomorph (Quot (OrientableRel p n)) SurfaceLocalGeometry.HalfPlane :=
  ((orientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph
    (fun x : orientableFreeRaw p n => Quot.mk (OrientableRel p n) x.val)).symm.trans
      ((rawDiscNativeChartAt u).subtypeRestr (orientableFreeRaw_nonempty p n))

def nonOrientableFreeNativeChartAt (p n : ℕ) (u : Circle) :
    OpenPartialHomeomorph (Quot (NonOrientableRel p n)) SurfaceLocalGeometry.HalfPlane :=
  ((nonOrientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph
    (fun x : nonOrientableFreeRaw p n => Quot.mk (NonOrientableRel p n) x.val)).symm.trans
      ((rawDiscNativeChartAt u).subtypeRestr (nonOrientableFreeRaw_nonempty p n))


theorem orientablePrimitive_at_boundary_endpoint (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) {x y : Complex.ClosedUnitDisc} (hr : OrientableRel p n x y)
    (h : x = literalBoundaryPoint (4 * p + 3 * n) i.val t ∨
      y = literalBoundaryPoint (4 * p + 3 * n) i.val t) :
    (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 4 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 4 * p + 3 * n := by
    linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  cases hr with
  | a u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    rcases h with h | h
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
        (x := 4 * (j.val : ℝ) + (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
        (x := 4 * (j.val : ℝ) + 3 - (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
  | b u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    rcases h with h | h
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
        (x := 4 * (j.val : ℝ) + 1 + (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (4 * p + 3 * n : ℝ)) i t
        (x := 4 * (j.val : ℝ) + 4 - (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
  | c u j =>
    rcases h with h | h
    · exact Or.inl ((literal_c_source_eq_iff hd0 hdn i j u t).mp h).2.2
    · exact Or.inr ((literal_c_target_eq_iff hd0 hdn i j u t).mp h).2.2

theorem nonOrientablePrimitive_at_boundary_endpoint (p n : ℕ) (i : Fin n)
    (t : Icc (0 : ℝ) 1) {x y : Complex.ClosedUnitDisc} (hr : NonOrientableRel p n x y)
    (h : x = literalBoundaryPoint (2 * p + 3 * n) i.val t ∨
      y = literalBoundaryPoint (2 * p + 3 * n) i.val t) :
    (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd0 : (0 : ℝ) < 2 * p + 3 * n := by positivity
  have hdn : (3 * n : ℝ) ≤ 2 * p + 3 * n := by
    linarith [show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p]
  cases hr with
  | a u j =>
    have hj : (j.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    rcases h with h | h
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (2 * p + 3 * n : ℝ)) i t
        (x := 2 * (j.val : ℝ) + (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
    · exact (literalBoundaryPoint_ne_handle hd0 (le_refl (2 * p + 3 * n : ℝ)) i t
        (x := 2 * (j.val : ℝ) + 1 + (u : ℝ))
        (by constructor <;> linarith [u.2.1, u.2.2]) h).elim
  | c u j =>
    rcases h with h | h
    · exact Or.inl ((literal_c_source_eq_iff hd0 hdn i j u t).mp h).2.2
    · exact Or.inr ((literal_c_target_eq_iff hd0 hdn i j u t).mp h).2.2

theorem orientable_open_h_mem_free (p n : ℕ) (i : Fin n) (t : Ioo (0 : ℝ) 1) :
    literalBoundaryPoint (4 * p + 3 * n) i.val t ∈ orientableFreeRaw p n := by
  intro h
  rcases (orientablePairedRawSet_iff p n _).mp h with ⟨w, hr | hr⟩
  · rcases orientablePrimitive_at_boundary_endpoint p n i ⟨t, t.2.1.le, t.2.2.le⟩
      hr (Or.inl rfl) with ht | ht
    · exact t.2.1.ne' ht
    · exact t.2.2.ne ht
  · rcases orientablePrimitive_at_boundary_endpoint p n i ⟨t, t.2.1.le, t.2.2.le⟩
      hr (Or.inr rfl) with ht | ht
    · exact t.2.1.ne' ht
    · exact t.2.2.ne ht

theorem nonOrientable_open_h_mem_free (p n : ℕ) (i : Fin n) (t : Ioo (0 : ℝ) 1) :
    literalBoundaryPoint (2 * p + 3 * n) i.val t ∈ nonOrientableFreeRaw p n := by
  intro h
  rcases (nonOrientablePairedRawSet_iff p n _).mp h with ⟨w, hr | hr⟩
  · rcases nonOrientablePrimitive_at_boundary_endpoint p n i ⟨t, t.2.1.le, t.2.2.le⟩
      hr (Or.inl rfl) with ht | ht
    · exact t.2.1.ne' ht
    · exact t.2.2.ne ht
  · rcases nonOrientablePrimitive_at_boundary_endpoint p n i ⟨t, t.2.1.le, t.2.2.le⟩
      hr (Or.inr rfl) with ht | ht
    · exact t.2.1.ne' ht
    · exact t.2.2.ne ht


/-- Exact source guard and value of the native chart on the actual quotient.
Both clauses are derived from the literal free-part embedding. -/
theorem orientableFreeNativeChartAt_spec (p n : ℕ) (u : Circle)
    (x : orientableFreeRaw p n) (hx : x.val ∈ (rawDiscNativeChartAt u).source) :
    Quot.mk (OrientableRel p n) x.val ∈ (orientableFreeNativeChartAt p n u).source ∧
      orientableFreeNativeChartAt p n u (Quot.mk (OrientableRel p n) x.val) =
        rawDiscNativeChartAt u x.val := by
  let e := (orientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph
    (fun x : orientableFreeRaw p n => Quot.mk (OrientableRel p n) x.val)
  let f := (rawDiscNativeChartAt u).subtypeRestr (orientableFreeRaw_nonempty p n)
  have he : Quot.mk (OrientableRel p n) x.val ∈ e.target := by
    simp only [e, mfld_simps]
  have hei : e.symm (Quot.mk (OrientableRel p n) x.val) = x :=
    (orientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph_left_inv _
  have hf : x ∈ f.source := by
    simpa only [f, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  constructor
  · change Quot.mk (OrientableRel p n) x.val ∈ e.symm.source ∩ e.symm ⁻¹' f.source
    exact ⟨he, by change e.symm (Quot.mk (OrientableRel p n) x.val) ∈ f.source; rw [hei]; exact hf⟩
  · change f (e.symm (Quot.mk (OrientableRel p n) x.val)) = rawDiscNativeChartAt u x.val
    rw [hei]
    rfl

theorem nonOrientableFreeNativeChartAt_spec (p n : ℕ) (u : Circle)
    (x : nonOrientableFreeRaw p n) (hx : x.val ∈ (rawDiscNativeChartAt u).source) :
    Quot.mk (NonOrientableRel p n) x.val ∈ (nonOrientableFreeNativeChartAt p n u).source ∧
      nonOrientableFreeNativeChartAt p n u (Quot.mk (NonOrientableRel p n) x.val) =
        rawDiscNativeChartAt u x.val := by
  let e := (nonOrientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph
    (fun x : nonOrientableFreeRaw p n => Quot.mk (NonOrientableRel p n) x.val)
  let f := (rawDiscNativeChartAt u).subtypeRestr (nonOrientableFreeRaw_nonempty p n)
  have he : Quot.mk (NonOrientableRel p n) x.val ∈ e.target := by
    simp only [e, mfld_simps]
  have hei : e.symm (Quot.mk (NonOrientableRel p n) x.val) = x :=
    (nonOrientableFreeRaw_isOpenEmbedding p n).toOpenPartialHomeomorph_left_inv _
  have hf : x ∈ f.source := by
    simpa only [f, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  constructor
  · change Quot.mk (NonOrientableRel p n) x.val ∈ e.symm.source ∩ e.symm ⁻¹' f.source
    exact ⟨he, by change e.symm (Quot.mk (NonOrientableRel p n) x.val) ∈ f.source; rw [hei]; exact hf⟩
  · change f (e.symm (Quot.mk (NonOrientableRel p n) x.val)) = rawDiscNativeChartAt u x.val
    rw [hei]
    rfl


universe u

/-- On the ORIGINAL native carrier, every open literal orientable h point is
an intrinsic boundary point. The whole homeomorphism e is the classification
map, and the actual quotient chart is constructed above, not an input field. -/
theorem orientable_open_h_isBoundaryPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (OrientableRel p n)) (i : Fin n) (t : Ioo (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint
      (e.symm (Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val t))) := by
  let u : Circle := Real.fourierChar (-(3 * (i.val : ℝ) + 1 + (t : ℝ)) / (4 * p + 3 * n))
  let x : orientableFreeRaw p n :=
    ⟨literalBoundaryPoint (4 * p + 3 * n) i.val t, orientable_open_h_mem_free p n i t⟩
  have hxraw : x.val = rawDiscBoundaryPoint u := rfl
  have hx : x.val ∈ (rawDiscNativeChartAt u).source := by
    rw [hxraw]
    exact rawDiscNativeChartAt_mem_source u
  have hs := orientableFreeNativeChartAt_spec p n u x hx
  let c := e.toOpenPartialHomeomorph.trans (orientableFreeNativeChartAt p n u)
  have hc : e.symm (Quot.mk (OrientableRel p n) x.val) ∈ c.source := by
    simpa only [c, mfld_simps, e.apply_symm_apply] using hs.1
  have hv : c (e.symm (Quot.mk (OrientableRel p n) x.val)) =
      rawDiscNativeChartAt u (rawDiscBoundaryPoint u) := by
    change orientableFreeNativeChartAt p n u (e (e.symm (Quot.mk (OrientableRel p n) x.val))) = _
    rw [e.apply_symm_apply, ← hxraw]
    exact hs.2
  apply (InvarianceOfDomain.isBoundaryPoint_iff_any_chart
    (I := SurfaceLocalGeometry.boundaryModel) hc).mpr
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (c (e.symm (Quot.mk (OrientableRel p n) x.val))).val 0
  rw [hv]
  exact (rawDiscNativeChartAt_boundary_normal u u).symm

/-- Original-carrier statement for the genuine nonorientable relation, with
its same-direction paired a edges unchanged. All universes of S are retained. -/
theorem nonOrientable_open_h_isBoundaryPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin n) (t : Ioo (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint
      (e.symm (Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val t))) := by
  let u : Circle := Real.fourierChar (-(3 * (i.val : ℝ) + 1 + (t : ℝ)) / (2 * p + 3 * n))
  let x : nonOrientableFreeRaw p n :=
    ⟨literalBoundaryPoint (2 * p + 3 * n) i.val t, nonOrientable_open_h_mem_free p n i t⟩
  have hxraw : x.val = rawDiscBoundaryPoint u := rfl
  have hx : x.val ∈ (rawDiscNativeChartAt u).source := by
    rw [hxraw]
    exact rawDiscNativeChartAt_mem_source u
  have hs := nonOrientableFreeNativeChartAt_spec p n u x hx
  let c := e.toOpenPartialHomeomorph.trans (nonOrientableFreeNativeChartAt p n u)
  have hc : e.symm (Quot.mk (NonOrientableRel p n) x.val) ∈ c.source := by
    simpa only [c, mfld_simps, e.apply_symm_apply] using hs.1
  have hv : c (e.symm (Quot.mk (NonOrientableRel p n) x.val)) =
      rawDiscNativeChartAt u (rawDiscBoundaryPoint u) := by
    change nonOrientableFreeNativeChartAt p n u (e (e.symm (Quot.mk (NonOrientableRel p n) x.val))) = _
    rw [e.apply_symm_apply, ← hxraw]
    exact hs.2
  apply (InvarianceOfDomain.isBoundaryPoint_iff_any_chart
    (I := SurfaceLocalGeometry.boundaryModel) hc).mpr
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (c (e.symm (Quot.mk (NonOrientableRel p n) x.val))).val 0
  rw [hv]
  exact (rawDiscNativeChartAt_boundary_normal u u).symm


/-- Both closed h corners on the original native surface are genuine boundary
points, by closedness of its boundary and the already-proved open h charts. -/
theorem orientable_closed_h_isBoundaryPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S] (p n : ℕ)
    (e : S ≃ₜ Quot (OrientableRel p n)) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint
      (e.symm (Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val t))) := by
  let f : C(ℝ, S) := ⟨fun x => e.symm (orientableBoundaryParameter p n i x),
    e.symm.continuous.comp (orientableBoundaryParameter p n i).continuous⟩
  let K : Set ℝ := f ⁻¹' SurfaceLocalGeometry.boundaryModel.boundary S
  have hK : IsClosed K :=
    (SurfaceLocalGeometry.boundaryModel.isClosed_boundary (M := S) (n := ∞) (by simp)).preimage f.continuous
  have hU : Ioo (0 : ℝ) 1 ⊆ K := by
    intro x hx
    exact orientable_open_h_isBoundaryPoint p n e i ⟨x, hx⟩
  have hc := closure_mono hU
  rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num), hK.closure_eq] at hc
  exact hc t.property

theorem nonOrientable_closed_h_isBoundaryPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint
      (e.symm (Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val t))) := by
  let f : C(ℝ, S) := ⟨fun x => e.symm (nonOrientableBoundaryParameter p n i x),
    e.symm.continuous.comp (nonOrientableBoundaryParameter p n i).continuous⟩
  let K : Set ℝ := f ⁻¹' SurfaceLocalGeometry.boundaryModel.boundary S
  have hK : IsClosed K :=
    (SurfaceLocalGeometry.boundaryModel.isClosed_boundary (M := S) (n := ∞) (by simp)).preimage f.continuous
  have hU : Ioo (0 : ℝ) 1 ⊆ K := by
    intro x hx
    exact nonOrientable_open_h_isBoundaryPoint p n e i ⟨x, hx⟩
  have hc := closure_mono hU
  rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num), hK.closure_eq] at hc
  exact hc t.property

/-- One direction of the true boundary identification, for the WHOLE actual
written h circles. The converse and the remaining glued stars are separate. -/
theorem orientable_writtenBoundary_subset_native_image {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S] (p n : ℕ)
    (e : S ≃ₜ Quot (OrientableRel p n)) :
    orientableWrittenBoundary p n ⊆ e '' SurfaceLocalGeometry.boundaryModel.boundary S := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  rw [orientableBoundaryCircle_range] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  refine ⟨e.symm (orientableBoundaryParameter p n i t), ?_, e.apply_symm_apply _⟩
  exact orientable_closed_h_isBoundaryPoint p n e i ⟨t, ht⟩

theorem nonOrientable_writtenBoundary_subset_native_image {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) :
    nonOrientableWrittenBoundary p n ⊆ e '' SurfaceLocalGeometry.boundaryModel.boundary S := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  rw [nonOrientableBoundaryCircle_range] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  refine ⟨e.symm (nonOrientableBoundaryParameter p n i t), ?_, e.apply_symm_apply _⟩
  exact nonOrientable_closed_h_isBoundaryPoint p n e i ⟨t, ht⟩

end KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary

namespace KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary
open Set
open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceClassificationHomology
set_option autoImplicit false
universe u

/-- Two actual half-planes glued only at corresponding height-zero points.
The model is used for paired-edge neighborhoods, before relating their literal
saturated raw-disc patches to this quotient. -/
abbrev DoubleHalfPlane := (ℝ × Ici (0 : ℝ)) ⊕ (ℝ × Ici (0 : ℝ))

inductive doubleHalfPlaneRel : DoubleHalfPlane → DoubleHalfPlane → Prop
  | seam (t : ℝ) : doubleHalfPlaneRel
      (Sum.inl (t, ⟨0, by simp⟩)) (Sum.inr (t, ⟨0, by simp⟩))

def halfPlaneUpperFold (x : ℝ × Ici (0 : ℝ)) : ℝ × ℝ := (x.1, x.2.val)
def halfPlaneLowerFold (x : ℝ × Ici (0 : ℝ)) : ℝ × ℝ := (x.1, -x.2.val)
def doubleHalfPlaneFold : DoubleHalfPlane → ℝ × ℝ :=
  Sum.elim halfPlaneUpperFold halfPlaneLowerFold

def heightReflection : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem doubleHalfPlaneFold_continuous : Continuous doubleHalfPlaneFold := by
  exact (show Continuous halfPlaneUpperFold by unfold halfPlaneUpperFold; fun_prop).sumElim
    (show Continuous halfPlaneLowerFold by unfold halfPlaneLowerFold; fun_prop)

theorem doubleHalfPlaneFold_isClosedMap : IsClosedMap doubleHalfPlaneFold := by
  have hi : Topology.IsClosedEmbedding (id : ℝ → ℝ) :=
    (Homeomorph.refl ℝ).isClosedEmbedding
  have hs : Topology.IsClosedEmbedding (fun r : Ici (0 : ℝ) => r.val) :=
    Topology.IsClosedEmbedding.subtypeVal isClosed_Ici
  have hu : IsClosedMap halfPlaneUpperFold := (hi.prodMap hs).isClosedMap
  have hl : IsClosedMap halfPlaneLowerFold :=
    heightReflection.isClosedMap.comp hu
  exact hu.sumElim hl

theorem doubleHalfPlaneFold_respects (a b : DoubleHalfPlane)
    (h : doubleHalfPlaneRel a b) : doubleHalfPlaneFold a = doubleHalfPlaneFold b := by
  cases h
  simp [doubleHalfPlaneFold, halfPlaneUpperFold, halfPlaneLowerFold]

def doubleHalfPlaneQuotientFold : Quot doubleHalfPlaneRel → ℝ × ℝ :=
  Quot.lift doubleHalfPlaneFold doubleHalfPlaneFold_respects

/-- Exact fold fibres: within either sheet they are singletons, and between
sheets they consist only of the two corresponding literal seam points. -/
theorem doubleHalfPlane_mk_eq_of_fold_eq (a b : DoubleHalfPlane)
    (h : doubleHalfPlaneFold a = doubleHalfPlaneFold b) :
    Quot.mk doubleHalfPlaneRel a = Quot.mk doubleHalfPlaneRel b := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have hxy : x = y := Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) h)
        (Subtype.ext (congrArg (fun z : ℝ × ℝ => z.2) h))
      rw [hxy]
    | inr y =>
      have ht : x.1 = y.1 := congrArg (fun z : ℝ × ℝ => z.1) h
      have hn : x.2.val = -y.2.val := congrArg (fun z : ℝ × ℝ => z.2) h
      have hx0 : x.2.val = 0 := by have hx := mem_Ici.mp x.2.property; have hy := mem_Ici.mp y.2.property; linarith
      have hy0 : y.2.val = 0 := by have hx := mem_Ici.mp x.2.property; have hy := mem_Ici.mp y.2.property; linarith
      have hx : x = (x.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hx0)
      have hy : y = (y.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hy0)
      rw [hx, hy, ht]
      exact Quot.sound (doubleHalfPlaneRel.seam y.1)
  | inr x =>
    cases b with
    | inl y =>
      have ht : x.1 = y.1 := congrArg (fun z : ℝ × ℝ => z.1) h
      have hn : -x.2.val = y.2.val := congrArg (fun z : ℝ × ℝ => z.2) h
      have hx0 : x.2.val = 0 := by have hx := mem_Ici.mp x.2.property; have hy := mem_Ici.mp y.2.property; linarith
      have hy0 : y.2.val = 0 := by have hx := mem_Ici.mp x.2.property; have hy := mem_Ici.mp y.2.property; linarith
      have hx : x = (x.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hx0)
      have hy : y = (y.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hy0)
      rw [hx, hy, ht]
      exact (Quot.sound (doubleHalfPlaneRel.seam y.1)).symm
    | inr y =>
      have hxy : x = y := Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) h)
        (Subtype.ext (neg_inj.mp (congrArg (fun z : ℝ × ℝ => z.2) h)))
      rw [hxy]

theorem doubleHalfPlaneQuotientFold_injective :
    Function.Injective doubleHalfPlaneQuotientFold := by
  intro a b
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  intro y h
  exact doubleHalfPlane_mk_eq_of_fold_eq x y h

theorem doubleHalfPlaneFold_surjective : Function.Surjective doubleHalfPlaneFold := by
  intro p
  by_cases hp : 0 ≤ p.2
  · exact ⟨Sum.inl (p.1, ⟨p.2, mem_Ici.mpr hp⟩), rfl⟩
  · refine ⟨Sum.inr (p.1, ⟨-p.2, mem_Ici.mpr (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hp)))⟩), ?_⟩
    simp [doubleHalfPlaneFold, halfPlaneLowerFold]

theorem doubleHalfPlaneQuotientFold_surjective :
    Function.Surjective doubleHalfPlaneQuotientFold := by
  intro p
  obtain ⟨x, hx⟩ := doubleHalfPlaneFold_surjective p
  exact ⟨Quot.mk doubleHalfPlaneRel x, hx⟩

theorem doubleHalfPlaneQuotientFold_continuous : Continuous doubleHalfPlaneQuotientFold :=
  continuous_quot_lift doubleHalfPlaneFold_respects doubleHalfPlaneFold_continuous

theorem doubleHalfPlaneQuotientFold_isClosedMap : IsClosedMap doubleHalfPlaneQuotientFold := by
  intro s hs
  have heq : doubleHalfPlaneQuotientFold '' s =
      doubleHalfPlaneFold '' ((Quot.mk doubleHalfPlaneRel) ⁻¹' s) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep q
      exact ⟨x, hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quot.mk doubleHalfPlaneRel x, hx, rfl⟩
  rw [heq]
  exact doubleHalfPlaneFold_isClosedMap _ (hs.preimage continuous_quot_mk)

/-- Genuine global quotient homeomorphism, with the fold and its continuity,
closedness and exact fibres proved rather than supplied as certificate fields. -/
def doubleHalfPlaneHomeomorph : Quot doubleHalfPlaneRel ≃ₜ (ℝ × ℝ) :=
  (Equiv.ofBijective doubleHalfPlaneQuotientFold
    ⟨doubleHalfPlaneQuotientFold_injective, doubleHalfPlaneQuotientFold_surjective⟩).toHomeomorphOfContinuousClosed doubleHalfPlaneQuotientFold_continuous
      doubleHalfPlaneQuotientFold_isClosedMap

@[simp] theorem doubleHalfPlaneHomeomorph_upper (x : ℝ × Ici (0 : ℝ)) :
    doubleHalfPlaneHomeomorph (Quot.mk doubleHalfPlaneRel (Sum.inl x)) =
      (x.1, x.2.val) := rfl

@[simp] theorem doubleHalfPlaneHomeomorph_lower (x : ℝ × Ici (0 : ℝ)) :
    doubleHalfPlaneHomeomorph (Quot.mk doubleHalfPlaneRel (Sum.inr x)) =
      (x.1, -x.2.val) := rfl


/-- Closed-positive period version, including both raw corner endpoints. -/
theorem scaledBoundaryPoint_eq_iff_positive_closed_open {d : ℝ} (hd : 0 < d)
    {x y : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Ioo 0 d) :
    scaledBoundaryPoint d x = scaledBoundaryPoint d y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (scaledBoundaryPoint_eq_iff_integer hd x y).mp h
    have hkl : (-1 : ℝ) < (k : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hd).mp
      nlinarith [hx.1, hy.2]
    have hku : (k : ℝ) < 1 := by
      apply (mul_lt_mul_iff_left₀ hd).mp
      nlinarith [hx.2, hy.1]
    have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
    have hku' : k < (1 : ℤ) := by exact_mod_cast hku
    have hk0 : k = 0 := by omega
    simpa [hk0] using hk
  · intro h
    rw [h]

theorem scaledBoundaryPoint_eq_iff_negative_closed_positive_open {d : ℝ} (hd : 0 < d)
    {x y : ℝ} (hx : x ∈ Icc (-d) 0) (hy : y ∈ Ioo 0 d) :
    scaledBoundaryPoint d x = scaledBoundaryPoint d y ↔ x + d = y := by
  rw [← scaledBoundaryPoint_add_period hd x]
  exact scaledBoundaryPoint_eq_iff_positive_closed_open hd ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy

/-- A strict unit-cell point cannot be a closed point of any other integer
cell. This prevents all paired corners from entering the local a patch. -/
theorem closedUnitCell_eq_openUnitCell {k l : ℕ} {u t : ℝ}
    (hu : u ∈ Icc 0 1) (ht : t ∈ Ioo 0 1)
    (h : (k : ℝ) + u = (l : ℝ) + t) : k = l ∧ u = t := by
  have hkl : k ≤ l := by
    by_contra hh
    have hn : l + 1 ≤ k := by omega
    have hr : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hn
    linarith [hu.1, ht.2]
  have hlk : l ≤ k := by
    by_contra hh
    have hn : k + 1 ≤ l := by omega
    have hr : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hn
    linarith [hu.2, ht.1]
  have hkl' : k = l := le_antisymm hkl hlk
  exact ⟨hkl', by simpa [hkl'] using h⟩

/-- The two SAME-direction literal a edges, with the side index retained. -/
def nonOrientableAEdgePoint (p n : ℕ) (i : Fin p) (side : Fin 2) (t : ℝ) :
    Complex.ClosedUnitDisc :=
  scaledBoundaryPoint (2 * p + 3 * n) (2 * (i.val : ℝ) + (side.val : ℝ) + t)

theorem nonOrientableAEdgePoint_coordinate (p n : ℕ) (i : Fin p)
    (side : Fin 2) (t : Ioo (0 : ℝ) 1) :
    0 < (2 * (p : ℝ) + 3 * (n : ℝ)) ∧
      2 * (i.val : ℝ) + (side.val : ℝ) + t.val ∈ Ioo 0 (2 * (p : ℝ)) ∧
      2 * (i.val : ℝ) + (side.val : ℝ) + t.val ∈
        Ioo 0 (2 * (p : ℝ) + 3 * (n : ℝ)) := by
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  have hs : (side.val : ℝ) ≤ 1 := by exact_mod_cast (show side.val ≤ 1 by omega)
  have hin : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hsn : 0 ≤ (side.val : ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨by linarith, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩,
    ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

/-- Literal primitive left-edge hits, for arbitrary CLOSED source parameters.
The other a edge and every c edge, including corners, are excluded. -/
theorem nonOrientableRawPairLeft_hits_open_a (p n : ℕ) (i : Fin p) (side : Fin 2)
    (t : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (v : Icc (0 : ℝ) 1)
    (h : nonOrientableRawPairLeft p n j v = nonOrientableAEdgePoint p n i side t) :
    j = Sum.inl i ∧ side.val = 0 ∧ v.val = t.val := by
  obtain ⟨hd, ht, htd⟩ := nonOrientableAEdgePoint_coordinate p n i side t
  cases j with
  | inl q =>
    have hq : (q.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast q.isLt
    have hqn : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hx : 2 * (q.val : ℝ) + v.val ∈ Icc 0 (2 * (p : ℝ) + 3 * (n : ℝ)) :=
      ⟨by linarith [v.property.1], by linarith [v.property.2]⟩
    simp only [nonOrientableRawPairLeft, scaledBoundarySegment, ContinuousMap.coe_mk,
      one_mul, nonOrientableAEdgePoint] at h
    have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd hx htd).mp h
    have he' : ((2 * q.val : ℕ) : ℝ) + v.val =
        ((2 * i.val + side.val : ℕ) : ℝ) + t.val := by push_cast; exact he
    obtain ⟨hi, hv⟩ := closedUnitCell_eq_openUnitCell v.property t.property he'
    have hqi : q.val = i.val ∧ side.val = 0 := by omega
    exact ⟨congrArg Sum.inl (Fin.ext hqi.1), hqi.2, hv⟩
  | inr q =>
    have hq : (q.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast q.isLt
    have hqn : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hx : -(3 * (q.val : ℝ)) - v.val ∈ Icc (-(2 * (p : ℝ) + 3 * (n : ℝ))) 0 :=
      ⟨by linarith [v.property.2], by linarith [v.property.1]⟩
    simp only [nonOrientableRawPairLeft, scaledBoundarySegment, ContinuousMap.coe_mk,
      neg_one_mul, nonOrientableAEdgePoint] at h
    have he := (scaledBoundaryPoint_eq_iff_negative_closed_positive_open hd hx htd).mp h
    linarith [v.property.2, ht.2]

theorem nonOrientableRawPairRight_hits_open_a (p n : ℕ) (i : Fin p) (side : Fin 2)
    (t : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (v : Icc (0 : ℝ) 1)
    (h : nonOrientableRawPairRight p n j v = nonOrientableAEdgePoint p n i side t) :
    j = Sum.inl i ∧ side.val = 1 ∧ v.val = t.val := by
  obtain ⟨hd, ht, htd⟩ := nonOrientableAEdgePoint_coordinate p n i side t
  cases j with
  | inl q =>
    have hq : (q.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast q.isLt
    have hqn : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hx : 2 * (q.val : ℝ) + 1 + v.val ∈ Icc 0 (2 * (p : ℝ) + 3 * (n : ℝ)) :=
      ⟨by linarith [v.property.1], by linarith [v.property.2]⟩
    simp only [nonOrientableRawPairRight, scaledBoundarySegment, ContinuousMap.coe_mk,
      one_mul, nonOrientableAEdgePoint] at h
    have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd hx htd).mp h
    have he' : ((2 * q.val + 1 : ℕ) : ℝ) + v.val =
        ((2 * i.val + side.val : ℕ) : ℝ) + t.val := by push_cast; exact he
    obtain ⟨hi, hv⟩ := closedUnitCell_eq_openUnitCell v.property t.property he'
    have hqi : q.val = i.val ∧ side.val = 1 := by omega
    exact ⟨congrArg Sum.inl (Fin.ext hqi.1), hqi.2, hv⟩
  | inr q =>
    have hq : (q.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast q.isLt
    have hqn : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hx : -(3 * (q.val : ℝ)) - 3 + v.val ∈ Icc (-(2 * (p : ℝ) + 3 * (n : ℝ))) 0 :=
      ⟨by linarith [v.property.1], by linarith [v.property.2]⟩
    simp only [nonOrientableRawPairRight, scaledBoundarySegment, ContinuousMap.coe_mk,
      one_mul, nonOrientableAEdgePoint] at h
    have he := (scaledBoundaryPoint_eq_iff_negative_closed_positive_open hd hx htd).mp h
    linarith [v.property.1, ht.2]

def nonOrientableAOrbit (p n : ℕ) (i : Fin p) (t : ℝ) : Set Complex.ClosedUnitDisc :=
  {z | z = nonOrientableAEdgePoint p n i 0 t ∨ z = nonOrientableAEdgePoint p n i 1 t}

theorem nonOrientableAOrbit_rawPair_saturated (p n : ℕ) (i : Fin p)
    (t : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (v : Icc (0 : ℝ) 1) :
    nonOrientableRawPairLeft p n j v ∈ nonOrientableAOrbit p n i t ↔
      nonOrientableRawPairRight p n j v ∈ nonOrientableAOrbit p n i t := by
  constructor
  · rintro (h | h)
    · obtain ⟨hj, _, hv⟩ := nonOrientableRawPairLeft_hits_open_a p n i 0 t j v h
      right
      rw [hj]
      simp [nonOrientableRawPairRight, scaledBoundarySegment, nonOrientableAEdgePoint, hv]
    · obtain ⟨_, hs, _⟩ := nonOrientableRawPairLeft_hits_open_a p n i 1 t j v h
      norm_num at hs
  · rintro (h | h)
    · obtain ⟨_, hs, _⟩ := nonOrientableRawPairRight_hits_open_a p n i 0 t j v h
      norm_num at hs
    · obtain ⟨hj, _, hv⟩ := nonOrientableRawPairRight_hits_open_a p n i 1 t j v h
      left
      rw [hj]
      simp [nonOrientableRawPairLeft, scaledBoundarySegment, nonOrientableAEdgePoint, hv]

theorem nonOrientableAOrbit_saturated (p n : ℕ) (i : Fin p) (t : Ioo (0 : ℝ) 1)
    (x y : Complex.ClosedUnitDisc) (h : NonOrientableRel p n x y) :
    x ∈ nonOrientableAOrbit p n i t ↔ y ∈ nonOrientableAOrbit p n i t := by
  obtain ⟨j, v, rfl, rfl⟩ := (nonOrientableRel_iff_rawPair p n x y).mp h
  exact nonOrientableAOrbit_rawPair_saturated p n i t j v

theorem nonOrientableAEdge_quot_eq (p n : ℕ) (i : Fin p) (t : Ioo (0 : ℝ) 1) :
    Quot.mk (NonOrientableRel p n) (nonOrientableAEdgePoint p n i 0 t) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAEdgePoint p n i 1 t) := by
  let v : Icc (0 : ℝ) 1 := ⟨t.val, t.property.1.le, t.property.2.le⟩
  simpa [nonOrientableRawPairLeft, nonOrientableRawPairRight, scaledBoundarySegment,
    nonOrientableAEdgePoint, v] using Quot.sound (nonOrientableRawPair_rel p n (.inl i) v)

/-- WHOLE raw-disc fibres of an actual open a point, including all closed
primitive edges and all finite chains of the literal quotient relation. -/
theorem nonOrientable_quot_eq_open_a_iff (p n : ℕ) (i : Fin p) (t : Ioo (0 : ℝ) 1)
    (z : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) z =
      Quot.mk (NonOrientableRel p n) (nonOrientableAEdgePoint p n i 0 t) ↔
        z ∈ nonOrientableAOrbit p n i t := by
  constructor
  · intro h
    exact (actualSaturatedEqvGen_mem_iff _ _
      (nonOrientableAOrbit_saturated p n i t) (Quot.eqvGen_exact h.symm)).mp (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact (nonOrientableAEdge_quot_eq p n i t).symm

def actualDiscInteriorOrigin : actualDiscInterior :=
  ⟨⟨0, by simp⟩, by simp [actualDiscInterior]⟩

/-- Actual ordinary-plane chart on the WHOLE original open-disc sheet, with
literal Complex-to-native-Plane coordinates. No chart of the glued edges is
claimed by this construction. -/
def actualInteriorNativeChart
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    OpenPartialHomeomorph (Quot r) SurfaceLocalGeometry.Plane := by
  letI : Nonempty actualDiscInterior := ⟨actualDiscInteriorOrigin⟩
  let q := (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).toOpenPartialHomeomorph (fun x : actualDiscInterior => Quot.mk r x.val)
  let a := actualDiscInteriorPlaneHomeomorph
  letI : Nonempty actualDiscInteriorPlaneDomain := ⟨a actualDiscInteriorOrigin⟩
  let j := (actualDiscInteriorPlaneDomain_isOpen.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph (fun x : actualDiscInteriorPlaneDomain => x.val)
  exact (q.symm.transHomeomorph a).trans j

theorem actualInteriorNativeChart_source
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    (actualInteriorNativeChart r hr).source = actualModelInteriorSheet r := by
  rw [actualModelInteriorSheet_eq_range]
  simp only [actualInteriorNativeChart, OpenPartialHomeomorph.transHomeomorph_source, mfld_simps, preimage_univ, inter_univ]

theorem actualInteriorNativeChart_spec
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior)
    (x : actualDiscInterior) :
    Quot.mk r x.val ∈ (actualInteriorNativeChart r hr).source ∧
      actualInteriorNativeChart r hr (Quot.mk r x.val) = complexModelPlaneHomeomorph x.val.val := by
  constructor
  · rw [actualInteriorNativeChart_source, actualModelInteriorSheet_eq_range]
    exact ⟨x, rfl⟩
  · let : Nonempty actualDiscInterior := ⟨actualDiscInteriorOrigin⟩
    let q := (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).toOpenPartialHomeomorph (fun x : actualDiscInterior => Quot.mk r x.val)
    have hq : q.symm (Quot.mk r x.val) = x :=
      (quotientFreePart_isOpenEmbedding r actualDiscInterior actualDiscInterior_isOpen hr).toOpenPartialHomeomorph_left_inv _
    change (actualDiscInteriorPlaneHomeomorph (q.symm (Quot.mk r x.val))).val = _
    rw [hq]
    rfl

theorem actualInteriorNativeChart_source_connected
    (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (hr : ∀ x y, r x y → x ∉ actualDiscInterior ∧ y ∉ actualDiscInterior) :
    IsConnected (actualInteriorNativeChart r hr).source := by
  rw [actualInteriorNativeChart_source]
  let _ := actualModelInteriorSheetContractible r hr
  exact isConnected_iff_connectedSpace.mpr inferInstance

def orientableInteriorNativeChart (p n : ℕ) :
    OpenPartialHomeomorph (Quot (OrientableRel p n)) SurfaceLocalGeometry.Plane :=
  actualInteriorNativeChart _ (orientableRel_outside_discInterior p n)

def nonOrientableInteriorNativeChart (p n : ℕ) :
    OpenPartialHomeomorph (Quot (NonOrientableRel p n)) SurfaceLocalGeometry.Plane :=
  actualInteriorNativeChart _ (nonOrientableRel_outside_discInterior p n)

theorem rawDiscLogInverse_continuous : Continuous rawDiscLogInverse := by
  unfold rawDiscLogInverse
  apply Continuous.subtype_mk
  fun_prop

def nonOrientableAEdgeCenter (p n : ℕ) (i : Fin p) (side : Fin 2) : Circle :=
  Real.fourierChar ((2 * (i.val : ℝ) + (side.val : ℝ) + 1 / 2) / (2 * p + 3 * n))

def nonOrientableARawSheet (p n : ℕ) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) : Complex.ClosedUnitDisc :=
  rawDiscRotation (nonOrientableAEdgeCenter p n i side) (rawDiscLogInverse q)

theorem nonOrientableARawSheet_continuous (p n : ℕ) (i : Fin p) (side : Fin 2) :
    Continuous (nonOrientableARawSheet p n i side) :=
  (rawDiscRotation _).continuous.comp rawDiscLogInverse_continuous

/-- Actual Euclidean complex radius; this is not a product max-norm. -/
theorem nonOrientableARawSheet_norm (p n : ℕ) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    ‖(nonOrientableARawSheet p n i side q).val‖ = Real.exp (-q.2.val) := by
  change ‖(nonOrientableAEdgeCenter p n i side : ℂ) *
    Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp]
  simp

def nonOrientableAHalfWidth (p n : ℕ) : ℝ := Real.pi / (2 * (2 * p + 3 * n))
def nonOrientableAClock (p n : ℕ) (theta : ℝ) : ℝ :=
  1 / 2 + (2 * p + 3 * n) * theta / (2 * Real.pi)

theorem nonOrientableAHalfWidth_bounds (p n : ℕ) (i : Fin p) :
    0 < nonOrientableAHalfWidth p n ∧ nonOrientableAHalfWidth p n < Real.pi := by
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  have hin : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  constructor
  · exact div_pos Real.pi_pos (by positivity)
  · unfold nonOrientableAHalfWidth
    apply (div_lt_iff₀ (show 0 < 2 * (2 * (p : ℝ) + 3 * (n : ℝ)) by positivity)).mpr
    nlinarith [Real.pi_pos]

/-- A fixed CLOSED angular window stays strictly inside the literal a edges.
Consequently all actual closed pairing endpoints remain outside this patch. -/
theorem nonOrientableAClock_window (p n : ℕ) (i : Fin p) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    nonOrientableAClock p n theta ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      nonOrientableAClock p n theta ∈ Ioo (0 : ℝ) 1 := by
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  have hin : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hden : 0 < 2 * (2 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hlo : -Real.pi ≤ theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := by
    apply (div_le_iff₀ hden).mp
    simpa [nonOrientableAHalfWidth, neg_div] using ht.1
  have hhi : theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) ≤ Real.pi :=
    (le_div_iff₀ hden).mp ht.2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcl : -(1 / 4 : ℝ) ≤ (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) := by
    apply (le_div_iff₀ hpi).mpr
    nlinarith
  have hcu : (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hpi).mpr
    nlinarith
  unfold nonOrientableAClock
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem rawDiscRotation_logInverse_zero_fourier (alpha theta : ℝ) :
    rawDiscRotation (Real.fourierChar alpha) (rawDiscLogInverse (theta, ⟨0, by simp⟩)) =
      rawDiscBoundaryPoint (Real.fourierChar (alpha + theta / (2 * Real.pi))) := by
  apply Subtype.ext
  change (Real.fourierChar alpha : ℂ) *
    Complex.exp (-(0 : ℂ) + (theta : ℂ) * Complex.I) =
      (Real.fourierChar (alpha + theta / (2 * Real.pi)) : ℂ)
  simp only [neg_zero, zero_add, Real.fourierChar_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Exact zero-height value of BOTH actual raw a sheets. SAME t is used on
both sides; no sign reversal of the canonical NonOrientableRel parameter. -/
theorem nonOrientableARawSheet_zero (p n : ℕ) (i : Fin p) (side : Fin 2) (theta : ℝ) :
    nonOrientableARawSheet p n i side (theta, ⟨0, by simp⟩) =
      nonOrientableAEdgePoint p n i side (nonOrientableAClock p n theta) := by
  have hd := (nonOrientableAEdgePoint_coordinate p n i side ⟨1 / 2, by norm_num⟩).1
  rw [nonOrientableARawSheet, nonOrientableAEdgeCenter,
    rawDiscRotation_logInverse_zero_fourier]
  change Complex.ClosedUnitDisc.bdyPtOfReal _ = Complex.ClosedUnitDisc.bdyPtOfReal _
  congr 1
  unfold nonOrientableAClock
  field_simp [hd.ne', Real.pi_ne_zero]
  ring

theorem nonOrientableARawSheet_zero_quot_eq (p n : ℕ) (i : Fin p) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 0 (theta, ⟨0, by simp⟩)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 1 (theta, ⟨0, by simp⟩)) := by
  rw [nonOrientableARawSheet_zero, nonOrientableARawSheet_zero]
  exact nonOrientableAEdge_quot_eq p n i ⟨_, (nonOrientableAClock_window p n i ht).2⟩

theorem rawDiscLogInverse_radial (q : ℝ × Ici (0 : ℝ)) :
    (rawDiscLogInverse q).val = (Real.exp (-q.2.val) : ℂ) *
      (rawDiscLogInverse (q.1, ⟨0, by simp⟩)).val := by
  change Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I) =
    (Real.exp (-q.2.val) : ℂ) * Complex.exp (-(0 : ℂ) + (q.1 : ℂ) * Complex.I)
  rw [Complex.exp_add]
  simp only [Complex.ofReal_exp, Complex.ofReal_neg, neg_zero, zero_add]

theorem nonOrientableARawSheet_radial (p n : ℕ) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    (nonOrientableARawSheet p n i side q).val = (Real.exp (-q.2.val) : ℂ) *
      (nonOrientableAEdgePoint p n i side (nonOrientableAClock p n q.1)).val := by
  have hz := congrArg Subtype.val (nonOrientableARawSheet_zero p n i side q.1)
  change (nonOrientableAEdgeCenter p n i side : ℂ) * (rawDiscLogInverse q).val = _
  rw [rawDiscLogInverse_radial]
  rw [← hz]
  change (nonOrientableAEdgeCenter p n i side : ℂ) *
    ((Real.exp (-q.2.val) : ℂ) * (rawDiscLogInverse (q.1, ⟨0, by simp⟩)).val) =
      (Real.exp (-q.2.val) : ℂ) *
        ((nonOrientableAEdgeCenter p n i side : ℂ) * (rawDiscLogInverse (q.1, ⟨0, by simp⟩)).val)
  ring

/-- Within the fixed CLOSED angular window the actual raw sheets are each
injective and mutually disjoint, even at height zero. The only later quotient
collision will therefore come from the literal a identification. -/
theorem nonOrientableARawSheet_window_injective (p n : ℕ) (i : Fin p)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (hr : r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (h : nonOrientableARawSheet p n i side q = nonOrientableARawSheet p n i other r) :
    side = other ∧ q = r := by
  have hn := congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) h
  simp only [nonOrientableARawSheet_norm] at hn
  have hh : q.2.val = r.2.val := neg_inj.mp (Real.exp_injective hn)
  have hm := congrArg Subtype.val h
  rw [nonOrientableARawSheet_radial, nonOrientableARawSheet_radial, hh] at hm
  have hexp : (Real.exp (-r.2.val) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero (-r.2.val)
  have hp : nonOrientableAEdgePoint p n i side (nonOrientableAClock p n q.1) =
      nonOrientableAEdgePoint p n i other (nonOrientableAClock p n r.1) :=
    Subtype.ext (mul_left_cancel₀ hexp hm)
  have hqc := (nonOrientableAClock_window p n i hq).2
  have hrc := (nonOrientableAClock_window p n i hr).2
  obtain ⟨hd, _, hxd⟩ := nonOrientableAEdgePoint_coordinate p n i side ⟨_, hqc⟩
  have hyd := (nonOrientableAEdgePoint_coordinate p n i other ⟨_, hrc⟩).2.2
  simp only [nonOrientableAEdgePoint] at hp
  have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd
    ⟨hxd.1.le, hxd.2.le⟩ hyd).mp hp
  have he' : ((2 * i.val + side.val : ℕ) : ℝ) + nonOrientableAClock p n q.1 =
      ((2 * i.val + other.val : ℕ) : ℝ) + nonOrientableAClock p n r.1 := by
    push_cast
    exact he
  obtain ⟨hs, hc⟩ := closedUnitCell_eq_openUnitCell ⟨hqc.1.le, hqc.2.le⟩ hrc he'
  have hside : side = other := Fin.ext (by omega)
  have htheta : q.1 = r.1 := by
    unfold nonOrientableAClock at hc
    have hmul := congrArg (fun x : ℝ => x * (2 * Real.pi)) hc
    field_simp [Real.pi_ne_zero] at hmul
    nlinarith
  exact ⟨hside, Prod.ext htheta (Subtype.ext hh)⟩

def nonOrientableAClampedTangent (p n : ℕ) (theta : ℝ) : ℝ :=
  max (-nonOrientableAHalfWidth p n) (min (nonOrientableAHalfWidth p n) theta)

theorem nonOrientableAClampedTangent_continuous (p n : ℕ) :
    Continuous (nonOrientableAClampedTangent p n) := by
  unfold nonOrientableAClampedTangent
  fun_prop

theorem nonOrientableAClampedTangent_mem (p n : ℕ) (i : Fin p) (theta : ℝ) :
    nonOrientableAClampedTangent p n theta ∈
      Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) := by
  have hw := (nonOrientableAHalfWidth_bounds p n i).1
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem nonOrientableAClampedTangent_eq (p n : ℕ) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    nonOrientableAClampedTangent p n theta = theta := by
  unfold nonOrientableAClampedTangent
  rw [min_eq_right ht.2, max_eq_right ht.1]

def nonOrientableADoubleRaw (p n : ℕ) (i : Fin p) : DoubleHalfPlane → Complex.ClosedUnitDisc :=
  Sum.elim (fun q => nonOrientableARawSheet p n i 0 (nonOrientableAClampedTangent p n q.1, q.2))
    (fun q => nonOrientableARawSheet p n i 1 (nonOrientableAClampedTangent p n q.1, q.2))

theorem nonOrientableADoubleRaw_continuous (p n : ℕ) (i : Fin p) :
    Continuous (nonOrientableADoubleRaw p n i) := by
  have hc : Continuous (fun q : ℝ × Ici (0 : ℝ) =>
      (nonOrientableAClampedTangent p n q.1, q.2)) :=
    ((nonOrientableAClampedTangent_continuous p n).comp continuous_fst).prodMk continuous_snd
  exact ((nonOrientableARawSheet_continuous p n i 0).comp hc).sumElim
    ((nonOrientableARawSheet_continuous p n i 1).comp hc)

theorem nonOrientableADoubleRaw_quot_respects (p n : ℕ) (i : Fin p)
    (a b : DoubleHalfPlane) (h : doubleHalfPlaneRel a b) :
    Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i b) := by
  cases h with
  | seam theta =>
    exact nonOrientableARawSheet_zero_quot_eq p n i
      (nonOrientableAClampedTangent_mem p n i theta)

/-- An actual continuous descent to the literal quotient. Clamping is used
only to extend the tangent globally; it is identically the actual tangent
on the closed local window, and no global injectivity is claimed. -/
def nonOrientableAQuotientProjection (p n : ℕ) (i : Fin p) :
    Quot doubleHalfPlaneRel → Quot (NonOrientableRel p n) :=
  Quot.lift (fun z => Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i z))
    (nonOrientableADoubleRaw_quot_respects p n i)

theorem nonOrientableAQuotientProjection_continuous (p n : ℕ) (i : Fin p) :
    Continuous (nonOrientableAQuotientProjection p n i) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (nonOrientableADoubleRaw_continuous p n i))

def nonOrientableAFoldMap (p n : ℕ) (i : Fin p) : (ℝ × ℝ) → Quot (NonOrientableRel p n) :=
  nonOrientableAQuotientProjection p n i ∘ doubleHalfPlaneHomeomorph.symm

theorem nonOrientableAFoldMap_continuous (p n : ℕ) (i : Fin p) :
    Continuous (nonOrientableAFoldMap p n i) :=
  (nonOrientableAQuotientProjection_continuous p n i).comp doubleHalfPlaneHomeomorph.symm.continuous

theorem nonOrientableAFoldMap_upper (p n : ℕ) (i : Fin p) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientableAFoldMap p n i (q.1, q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientableARawSheet p n i 0 (nonOrientableAClampedTangent p n q.1, q.2)) := by
  change nonOrientableAQuotientProjection p n i
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inl q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

theorem nonOrientableAFoldMap_lower (p n : ℕ) (i : Fin p) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientableAFoldMap p n i (q.1, -q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientableARawSheet p n i 1 (nonOrientableAClampedTangent p n q.1, q.2)) := by
  change nonOrientableAQuotientProjection p n i
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inr q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

/-- Actual quotient kernel on the closed angular window. Positive-height
points are free; height-zero points have exactly the two literal a lifts. -/
theorem nonOrientableARawSheet_quot_kernel (p n : ℕ) (i : Fin p)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (hr : r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i side q) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i other r)) :
    q.1 = r.1 ∧ q.2.val = r.2.val ∧ (q.2.val = 0 ∨ side = other) := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientableAClock_window p n i hq).2
    have hqbase : Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientableAEdgePoint p n i 0 (nonOrientableAClock p n q.1)) := by
      calc
        _ = Quot.mk (NonOrientableRel p n)
            (nonOrientableAEdgePoint p n i side (nonOrientableAClock p n q.1)) := by
          congr 1
          rw [hqe, nonOrientableARawSheet_zero]
        _ = _ := by
          fin_cases side
          · rfl
          · exact (nonOrientableAEdge_quot_eq p n i ⟨_, hqc⟩).symm
    have ho := (nonOrientable_quot_eq_open_a_iff p n i ⟨_, hqc⟩
      (nonOrientableARawSheet p n i other r)).mp (h.symm.trans hqbase)
    rcases ho with ho | ho
    · have hz := ho.trans (nonOrientableARawSheet_zero p n i 0 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientableARawSheet_window_injective p n i other 0 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
    · have hz := ho.trans (nonOrientableARawSheet_zero p n i 1 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientableARawSheet_window_injective p n i other 1 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
  · have hqpos : 0 < q.2.val := lt_of_le_of_ne (mem_Ici.mp q.2.property) (Ne.symm hq0)
    have hqin : nonOrientableARawSheet p n i side q ∈ actualDiscInterior := by
      change ‖(nonOrientableARawSheet p n i side q).val‖ < 1
      rw [nonOrientableARawSheet_norm]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have he := eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inl hqin)
    obtain ⟨hs, hqr⟩ := nonOrientableARawSheet_window_injective p n i side other q r hq hr he
    exact ⟨congrArg (fun z : ℝ × Ici (0 : ℝ) => z.1) hqr,
      congrArg (fun z : ℝ × Ici (0 : ℝ) => z.2.val) hqr, Or.inr hs⟩

theorem nonOrientableAFoldMap_fold (p n : ℕ) (i : Fin p) (a : DoubleHalfPlane) :
    nonOrientableAFoldMap p n i (doubleHalfPlaneFold a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i a) := by
  cases a with
  | inl q => exact nonOrientableAFoldMap_upper p n i q
  | inr q => exact nonOrientableAFoldMap_lower p n i q

theorem nonOrientableADoubleRaw_kernel (p n : ℕ) (i : Fin p) (a b : DoubleHalfPlane)
    (ha : (doubleHalfPlaneFold a).1 ∈
      Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (hb : (doubleHalfPlaneFold b).1 ∈
      Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableADoubleRaw p n i b)) :
    doubleHalfPlaneFold a = doubleHalfPlaneFold b := by
  cases a with
  | inl q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at ha
      change r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at hb
      simp only [nonOrientableADoubleRaw, Sum.elim_inl,
        nonOrientableAClampedTangent_eq p n ha, nonOrientableAClampedTangent_eq p n hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientableARawSheet_quot_kernel p n i 0 0 q r ha hb h
      exact Prod.ext ht hh
    | inr r =>
      change q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at ha
      change r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at hb
      simp only [nonOrientableADoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientableAClampedTangent_eq p n ha, nonOrientableAClampedTangent_eq p n hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientableARawSheet_quot_kernel p n i 0 1 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, q.2.val) = (r.1, -r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
  | inr q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at ha
      change r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at hb
      simp only [nonOrientableADoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientableAClampedTangent_eq p n ha, nonOrientableAClampedTangent_eq p n hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientableARawSheet_quot_kernel p n i 1 0 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, -q.2.val) = (r.1, r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
    | inr r =>
      change q.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at ha
      change r.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) at hb
      simp only [nonOrientableADoubleRaw, Sum.elim_inr,
        nonOrientableAClampedTangent_eq p n ha, nonOrientableAClampedTangent_eq p n hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientableARawSheet_quot_kernel p n i 1 1 q r ha hb h
      exact Prod.ext ht (congrArg Neg.neg hh)

/-- Only the actual CLOSED local strip is claimed injective. Clipping away
from this strip is a continuous extension and is not a global inverse. -/
theorem nonOrientableAFoldMap_injOn_closedStrip (p n : ℕ) (i : Fin p) :
    Set.InjOn (nonOrientableAFoldMap p n i)
      {z | z.1 ∈ Icc (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)} := by
  intro v hv w hw h
  obtain ⟨a, rfl⟩ := doubleHalfPlaneFold_surjective v
  obtain ⟨b, rfl⟩ := doubleHalfPlaneFold_surjective w
  rw [nonOrientableAFoldMap_fold, nonOrientableAFoldMap_fold] at h
  exact nonOrientableADoubleRaw_kernel p n i a b hv hw h

/-- A continuous injection of an actual open native Plane set into the
ORIGINAL native surface is an open embedding. Openness on every open subset
is derived from the frozen Brouwer public API, not supplied as an inverse
or chart certificate. No smoothness of a whole classification e is assumed. -/
theorem nativePlaneContinuousInjection_isOpenEmbedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] {U : Set SurfaceLocalGeometry.Plane}
    (hU : IsOpen U) (f : U → S) (hf : Continuous f) (hinj : Function.Injective f) :
    Topology.IsOpenEmbedding f := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf hinj
  intro V hV
  let j : V → SurfaceLocalGeometry.Plane := fun v => v.val.val
  have hj : Topology.IsOpenEmbedding j :=
    hU.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  let W : Set SurfaceLocalGeometry.Plane := range j
  let a : V ≃ₜ W := hj.isEmbedding.toHomeomorph
  let g : W → S := fun w => f (a.symm w).val
  have hg : Continuous g := hf.comp (continuous_subtype_val.comp a.symm.continuous)
  have hgi : Function.Injective g := by
    intro x y h
    apply a.symm.injective
    apply Subtype.ext
    exact hinj h
  have hw : IsOpen W := hj.isOpen_range
  have ho := InvarianceOfDomain.isOpen_range_of_isOpen_of_continuous_injective
    SurfaceLocalGeometry.boundaryModel hw g hg hgi
  have he : range g = f '' V := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(a.symm w).val, (a.symm w).property, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨a ⟨v, hv⟩, ?_⟩
      simp [g]
  rwa [he] at ho

/-- Literal complex chart convention: native coordinate0=Re, coordinate1=Im. -/
theorem complexModelPlaneHomeomorph_coordinates (z : ℂ) :
    (complexModelPlaneHomeomorph z) 0 = z.re ∧ (complexModelPlaneHomeomorph z) 1 = z.im := by
  constructor <;> rfl

/-- Fold product is (tangent, signed height); native Plane is
(normal0=signed height, tangent1=tangent). -/
def nativeFoldCoordinateHomeomorph : (ℝ × ℝ) ≃ₜ SurfaceLocalGeometry.Plane :=
  (Homeomorph.prodComm ℝ ℝ).trans PuncturedTorusCharts.planeCoordinates.toHomeomorph

theorem nativeFoldCoordinateHomeomorph_coordinates (q : ℝ × ℝ) :
    (nativeFoldCoordinateHomeomorph q) 0 = q.2 ∧
      (nativeFoldCoordinateHomeomorph q) 1 = q.1 := by
  constructor <;> rfl

def nonOrientableANativeDomain (p n : ℕ) : Set SurfaceLocalGeometry.Plane :=
  {z | (nativeFoldCoordinateHomeomorph.symm z).1 ∈
    Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)}

theorem nonOrientableANativeDomain_isOpen (p n : ℕ) : IsOpen (nonOrientableANativeDomain p n) :=
  isOpen_Ioo.preimage (continuous_fst.comp nativeFoldCoordinateHomeomorph.symm.continuous)

def nonOrientableANativeDomainZero (p n : ℕ) (i : Fin p) : nonOrientableANativeDomain p n :=
  ⟨nativeFoldCoordinateHomeomorph (0, 0), by
    have hw := (nonOrientableAHalfWidth_bounds p n i).1
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, 0))).1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩⟩

def nonOrientableANativeFoldMap (p n : ℕ) (i : Fin p) :
    SurfaceLocalGeometry.Plane → Quot (NonOrientableRel p n) :=
  nonOrientableAFoldMap p n i ∘ nativeFoldCoordinateHomeomorph.symm

theorem nonOrientableANativeFoldMap_continuous (p n : ℕ) (i : Fin p) :
    Continuous (nonOrientableANativeFoldMap p n i) :=
  (nonOrientableAFoldMap_continuous p n i).comp nativeFoldCoordinateHomeomorph.symm.continuous

theorem nonOrientableANativeFoldMap_injOn (p n : ℕ) (i : Fin p) :
    Set.InjOn (nonOrientableANativeFoldMap p n i) (nonOrientableANativeDomain p n) := by
  intro z hz w hw h
  apply nativeFoldCoordinateHomeomorph.symm.injective
  exact nonOrientableAFoldMap_injOn_closedStrip p n i ⟨hz.1.le, hz.2.le⟩
    ⟨hw.1.le, hw.2.le⟩ h

theorem nonOrientableANativeFoldMap_restrict_injective (p n : ℕ) (i : Fin p) :
    Function.Injective (fun z : nonOrientableANativeDomain p n => nonOrientableANativeFoldMap p n i z.val) := by
  intro z w h
  apply Subtype.ext
  exact nonOrientableANativeFoldMap_injOn p n i z.property w.property h

/-- The actual native original carrier supplies Brouwer charted-space data.
The literal model map and its injectivity were already constructed above. -/
theorem nonOrientableANativeFoldMap_isOpenEmbedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    Topology.IsOpenEmbedding (fun z : nonOrientableANativeDomain p n =>
      nonOrientableANativeFoldMap p n i z.val) := by
  have hf : Continuous (fun z : nonOrientableANativeDomain p n =>
      e.symm (nonOrientableANativeFoldMap p n i z.val)) :=
    e.symm.continuous.comp ((nonOrientableANativeFoldMap_continuous p n i).comp continuous_subtype_val)
  have hi := e.symm.injective.comp (nonOrientableANativeFoldMap_restrict_injective p n i)
  have h := nativePlaneContinuousInjection_isOpenEmbedding (nonOrientableANativeDomain_isOpen p n) _ hf hi
  simpa only [Function.comp_def, e.apply_symm_apply] using e.isOpenEmbedding.comp h

/-- GENUINE actual quotient chart at the middle of the same-direction a pair.
Its source, inverse and continuity are generated by the proved local map;
no desired chart, inverse or orientation certificate is an input. -/
def nonOrientableANativeChart {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    OpenPartialHomeomorph (Quot (NonOrientableRel p n)) SurfaceLocalGeometry.Plane := by
  letI : Nonempty (nonOrientableANativeDomain p n) := ⟨nonOrientableANativeDomainZero p n i⟩
  let f := (nonOrientableANativeFoldMap_isOpenEmbedding p n e i).toOpenPartialHomeomorph (fun z : nonOrientableANativeDomain p n => nonOrientableANativeFoldMap p n i z.val)
  let j := (nonOrientableANativeDomain_isOpen p n).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : nonOrientableANativeDomain p n => z.val)
  exact f.symm.trans j

theorem nonOrientableANativeChart_source {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    (nonOrientableANativeChart p n e i).source =
      range (fun z : nonOrientableANativeDomain p n => nonOrientableANativeFoldMap p n i z.val) := by
  simp only [nonOrientableANativeChart, mfld_simps, preimage_univ, inter_univ]

theorem nonOrientableANativeChart_target {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    (nonOrientableANativeChart p n e i).target = nonOrientableANativeDomain p n := by
  simp only [nonOrientableANativeChart, mfld_simps, preimage_univ, Subtype.range_coe_subtype]
  rfl

theorem nonOrientableANativeChart_spec {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : nonOrientableANativeDomain p n) :
    nonOrientableANativeFoldMap p n i z.val ∈ (nonOrientableANativeChart p n e i).source ∧
      nonOrientableANativeChart p n e i (nonOrientableANativeFoldMap p n i z.val) = z.val := by
  constructor
  · rw [nonOrientableANativeChart_source]
    exact ⟨z, rfl⟩
  · let : Nonempty (nonOrientableANativeDomain p n) := ⟨nonOrientableANativeDomainZero p n i⟩
    let f := (nonOrientableANativeFoldMap_isOpenEmbedding p n e i).toOpenPartialHomeomorph (fun z : nonOrientableANativeDomain p n => nonOrientableANativeFoldMap p n i z.val)
    have hf : f.symm (nonOrientableANativeFoldMap p n i z.val) = z :=
      (nonOrientableANativeFoldMap_isOpenEmbedding p n e i).toOpenPartialHomeomorph_left_inv _
    change (f.symm (nonOrientableANativeFoldMap p n i z.val)).val = _
    rw [hf]

theorem nonOrientableANativeChart_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : nonOrientableANativeDomain p n) :
    (nonOrientableANativeChart p n e i).symm z.val = nonOrientableANativeFoldMap p n i z.val := by
  have h := nonOrientableANativeChart_spec p n e i z
  calc
    (nonOrientableANativeChart p n e i).symm z.val =
        (nonOrientableANativeChart p n e i).symm
          (nonOrientableANativeChart p n e i (nonOrientableANativeFoldMap p n i z.val)) := congrArg _ h.2.symm
    _ = nonOrientableANativeFoldMap p n i z.val := (nonOrientableANativeChart p n e i).left_inv h.1


theorem nonOrientableANativeDomain_connected (p n : ℕ) (i : Fin p) :
    IsConnected (nonOrientableANativeDomain p n) := by
  have hw := (nonOrientableAHalfWidth_bounds p n i).1
  have hr : IsConnected (Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioo (by linarith)).prod isConnected_univ
  have he : nonOrientableANativeDomain p n = nativeFoldCoordinateHomeomorph ''
      (Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨nativeFoldCoordinateHomeomorph.symm z, ⟨hz, mem_univ _⟩,
        nativeFoldCoordinateHomeomorph.apply_symm_apply z⟩
    · rintro ⟨q, hq, rfl⟩
      change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph q)).1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)
      simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using hq.1
  rw [he]
  exact hr.image _ nativeFoldCoordinateHomeomorph.continuous.continuousOn

theorem nonOrientableANativeChart_source_connected {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    IsConnected (nonOrientableANativeChart p n e i).source := by
  rw [nonOrientableANativeChart_source]
  let : ConnectedSpace (nonOrientableANativeDomain p n) :=
    isConnected_iff_connectedSpace.mp (nonOrientableANativeDomain_connected p n i)
  exact isConnected_range ((nonOrientableANativeFoldMap_continuous p n i).comp continuous_subtype_val)

theorem nonOrientableANativeChart_upper_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    (nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 0 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientableANativeDomain p n := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientableANativeChart_inverse p n e i ⟨_, hz⟩
  simpa only [nonOrientableANativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAFoldMap_upper,
    nonOrientableAClampedTangent_eq p n ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h

theorem nonOrientableANativeChart_lower_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    (nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 1 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientableANativeDomain p n := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientableANativeChart_inverse p n e i ⟨_, hz⟩
  simpa only [nonOrientableANativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAFoldMap_lower,
    nonOrientableAClampedTangent_eq p n ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h

theorem nonOrientableARawSheet_mem_discInterior (p n : ℕ) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) (hh : 0 < q.2.val) :
    nonOrientableARawSheet p n i side q ∈ actualDiscInterior := by
  change ‖(nonOrientableARawSheet p n i side q).val‖ < 1
  rw [nonOrientableARawSheet_norm]
  exact (Real.exp_lt_one_iff).mpr (by linarith)

/-- Actual upper overlap, including its genuine source guard, not a formula
outside an OpenPartialHomeomorph domain. Native signed normal is positive. -/
theorem nonOrientableANativeChart_upper_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) (hh : 0 < q.2.val) :
    (nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientableAEdgeCenter p n i 0 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)) := by
  rw [nonOrientableANativeChart_upper_inverse p n e i q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientableARawSheet_mem_discInterior p n i 0 q hh⟩

/-- Actual lower overlap. Native signed normal=-height, so the exponential
normal coefficient is +1 when written in native Plane coordinates. -/
theorem nonOrientableANativeChart_lower_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) (hh : 0 < q.2.val) :
    (nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientableANativeChart p n e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientableAEdgeCenter p n i 1 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)) := by
  rw [nonOrientableANativeChart_lower_inverse p n e i q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientableARawSheet_mem_discInterior p n i 1 q hh⟩



theorem nativeFoldCoordinateHomeomorph_from_coordinates (z : SurfaceLocalGeometry.Plane) :
    nativeFoldCoordinateHomeomorph (z 1, z 0) = z := by
  ext k
  fin_cases k <;> rfl

/-- The true overlap in native coordinates (normal0, tangent1). This
identity holds on the whole open upper region, so it can supply a germ. -/
theorem nonOrientableANativeChart_upper_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) (hh : 0 < z 0) :
    (nonOrientableANativeChart p n e i).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientableANativeChart p n e i).symm z) =
        complexModelPlaneHomeomorph ((nonOrientableAEdgeCenter p n i 0 : ℂ) *
          Complex.exp (-(z 0 : ℂ) + (z 1 : ℂ) * Complex.I)) := by
  simpa only [nativeFoldCoordinateHomeomorph_from_coordinates] using
    nonOrientableANativeChart_upper_overlap p n e i (z 1, ⟨z 0, hh.le⟩) ht hh

/-- The actual lower transition has exponential coefficient +native normal.
This is a whole open-region equality with its source guard. -/
theorem nonOrientableANativeChart_lower_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) (hh : z 0 < 0) :
    (nonOrientableANativeChart p n e i).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientableANativeChart p n e i).symm z) =
        complexModelPlaneHomeomorph ((nonOrientableAEdgeCenter p n i 1 : ℂ) *
          Complex.exp ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)) := by
  have hneg : 0 < -z 0 := by linarith
  simpa only [neg_neg, nativeFoldCoordinateHomeomorph_from_coordinates, Complex.ofReal_neg] using
    nonOrientableANativeChart_lower_overlap p n e i (z 1, ⟨-z 0, hneg.le⟩) ht hneg



/-- Every raw representative of a point in the actual a-sheet lies on one
of the SAME two angular sheets. This quantifies over the WHOLE closed disk. -/
theorem nonOrientableARawSheet_all_preimages (p n : ℕ) (i : Fin p)
    (side : Fin 2) (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n))
    (x : Complex.ClosedUnitDisc)
    (h : Quot.mk (NonOrientableRel p n) x =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i side q)) :
    ∃ other : Fin 2, x = nonOrientableARawSheet p n i other q := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientableAClock_window p n i ⟨ht.1.le, ht.2.le⟩).2
    have hbase : Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientableAEdgePoint p n i 0 (nonOrientableAClock p n q.1)) := by
      rw [hqe, nonOrientableARawSheet_zero]
      fin_cases side
      · rfl
      · exact (nonOrientableAEdge_quot_eq p n i ⟨_, hqc⟩).symm
    have ho := (nonOrientable_quot_eq_open_a_iff p n i ⟨_, hqc⟩ x).mp (h.trans hbase)
    rcases ho with ho | ho
    · exact ⟨0, by rw [hqe, nonOrientableARawSheet_zero]; exact ho⟩
    · exact ⟨1, by rw [hqe, nonOrientableARawSheet_zero]; exact ho⟩
  · have hpos : 0 < q.2.val := lt_of_le_of_ne q.2.property (Ne.symm hq0)
    have hi := nonOrientableARawSheet_mem_discInterior p n i side q hpos
    exact ⟨side, eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inr hi)⟩

def nonOrientableARawPatch (p n : ℕ) (i : Fin p) : Set Complex.ClosedUnitDisc :=
  {x | ∃ side : Fin 2, ∃ q : ℝ × Ici (0 : ℝ),
    q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) ∧
      x = nonOrientableARawSheet p n i side q}

theorem nonOrientableANativeFoldMap_upper_coordinates (p n : ℕ) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    nonOrientableANativeFoldMap p n i (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 0 q) := by
  simp only [nonOrientableANativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAFoldMap_upper,
    nonOrientableAClampedTangent_eq p n ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]

theorem nonOrientableANativeFoldMap_lower_coordinates (p n : ℕ) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n)) :
    nonOrientableANativeFoldMap p n i (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 1 q) := by
  simp only [nonOrientableANativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAFoldMap_lower,
    nonOrientableAClampedTangent_eq p n ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]

/-- The chart is a literal saturated two-sheet quotient patch. No unwanted
raw point from any closed paired/unpaired edge or any vertex is admitted. -/
theorem nonOrientableANativeChart_source_preimage {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (x : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) x ∈ (nonOrientableANativeChart p n e i).source ↔
      x ∈ nonOrientableARawPatch p n i := by
  rw [nonOrientableANativeChart_source]
  constructor
  · rintro ⟨z, hz⟩
    let v := nativeFoldCoordinateHomeomorph.symm z.val
    have ht : v.1 ∈ Ioo (-nonOrientableAHalfWidth p n) (nonOrientableAHalfWidth p n) := z.property
    by_cases hv : 0 ≤ v.2
    · let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨v.2, hv⟩)
      have he : nonOrientableANativeFoldMap p n i z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 0 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, q.2.val) = z.val :=
          nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientableANativeFoldMap_upper_coordinates p n i q ht
      obtain ⟨other, hother⟩ := nonOrientableARawSheet_all_preimages p n i 0 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
    · have hvn : 0 ≤ -v.2 := by linarith
      let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨-v.2, hvn⟩)
      have he : nonOrientableANativeFoldMap p n i z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientableARawSheet p n i 1 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) = z.val := by
          change nativeFoldCoordinateHomeomorph (v.1, -(-v.2)) = z.val
          rw [neg_neg]
          exact nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientableANativeFoldMap_lower_coordinates p n i q ht
      obtain ⟨other, hother⟩ := nonOrientableARawSheet_all_preimages p n i 1 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
  · rintro ⟨side, q, ht, rfl⟩
    fin_cases side
    · have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientableANativeDomain p n := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientableANativeFoldMap_upper_coordinates p n i q ht⟩
    · have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientableANativeDomain p n := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientableANativeFoldMap_lower_coordinates p n i q ht⟩

theorem nonOrientableARawPatch_isOpen {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    IsOpen (nonOrientableARawPatch p n i) := by
  have he : nonOrientableARawPatch p n i =
      (Quot.mk (NonOrientableRel p n)) ⁻¹' (nonOrientableANativeChart p n e i).source := by
    ext x
    exact (nonOrientableANativeChart_source_preimage p n e i x).symm
  rw [he]
  exact (nonOrientableANativeChart p n e i).open_source.preimage continuous_quot_mk



/-- Original native interior conclusion for the SAME actual quotient patch.
The original carrier's atlas is used only through genuine Brouwer geometry. -/
theorem nonOrientableARawPatch_original_isInteriorPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (x : Complex.ClosedUnitDisc)
    (hx : x ∈ nonOrientableARawPatch p n i) :
    SurfaceLocalGeometry.boundaryModel.IsInteriorPoint (e.symm (Quot.mk (NonOrientableRel p n) x)) := by
  have hs := (nonOrientableANativeChart_source_preimage p n e i x).mpr hx
  rw [nonOrientableANativeChart_source] at hs
  obtain ⟨z, hz⟩ := hs
  let f : nonOrientableANativeDomain p n → S :=
    fun w => e.symm (nonOrientableANativeFoldMap p n i w.val)
  have hf : Continuous f := e.symm.continuous.comp
    ((nonOrientableANativeFoldMap_continuous p n i).comp continuous_subtype_val)
  have hi : Function.Injective f := e.symm.injective.comp
    (nonOrientableANativeFoldMap_restrict_injective p n i)
  have h := openEuclideanEmbedding_isInteriorPoint SurfaceLocalGeometry.boundaryModel
    (nonOrientableANativeDomain_isOpen p n) f hf hi z
  change SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
    (e.symm (nonOrientableANativeFoldMap p n i z.val)) at h
  change nonOrientableANativeFoldMap p n i z.val = Quot.mk (NonOrientableRel p n) x at hz
  rwa [hz] at h

/-- A reusable literal two-sheet descent. Its inputs are raw maps and the
actual zero-height gluing equality, never a desired chart or inverse. -/
def twoSheetQuotientProjection {X : Type} (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩)) :
    Quot doubleHalfPlaneRel → X :=
  Quot.lift (Sum.elim left right) (by
    intro a b h
    cases h with
    | seam t => exact hseam t)

def twoSheetFoldMap {X : Type} (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩)) : (ℝ × ℝ) → X :=
  twoSheetQuotientProjection left right hseam ∘ doubleHalfPlaneHomeomorph.symm

theorem twoSheetFoldMap_continuous {X : Type} [TopologicalSpace X]
    (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩))
    (hl : Continuous left) (hr : Continuous right) :
    Continuous (twoSheetFoldMap left right hseam) :=
  (continuous_quot_lift _ (hl.sumElim hr)).comp doubleHalfPlaneHomeomorph.symm.continuous

theorem twoSheetFoldMap_upper {X : Type} (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩))
    (q : ℝ × Ici (0 : ℝ)) :
    twoSheetFoldMap left right hseam (q.1, q.2.val) = left q := by
  change twoSheetQuotientProjection left right hseam
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inl q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

theorem twoSheetFoldMap_lower {X : Type} (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩))
    (q : ℝ × Ici (0 : ℝ)) :
    twoSheetFoldMap left right hseam (q.1, -q.2.val) = right q := by
  change twoSheetQuotientProjection left right hseam
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inr q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

theorem twoSheetFoldMap_fold {X : Type} (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩)) (a : DoubleHalfPlane) :
    twoSheetFoldMap left right hseam (doubleHalfPlaneFold a) = Sum.elim left right a := by
  cases a with
  | inl q => exact twoSheetFoldMap_upper left right hseam q
  | inr q => exact twoSheetFoldMap_lower left right hseam q

/-- Only a closed local strip is claimed injective. This follows from the
actual raw fibre calculation on that strip, not from a desired inverse. -/
theorem twoSheetFoldMap_injOn_closedStrip {X : Type}
    (left right : ℝ × Ici (0 : ℝ) → X)
    (hseam : ∀ t, left (t, ⟨0, by simp⟩) = right (t, ⟨0, by simp⟩)) (width : ℝ)
    (hkernel : ∀ a b : DoubleHalfPlane,
      (doubleHalfPlaneFold a).1 ∈ Icc (-width) width →
      (doubleHalfPlaneFold b).1 ∈ Icc (-width) width →
      Sum.elim left right a = Sum.elim left right b → doubleHalfPlaneFold a = doubleHalfPlaneFold b) :
    Set.InjOn (twoSheetFoldMap left right hseam) {z | z.1 ∈ Icc (-width) width} := by
  intro v hv w hw h
  obtain ⟨a, rfl⟩ := doubleHalfPlaneFold_surjective v
  obtain ⟨b, rfl⟩ := doubleHalfPlaneFold_surjective w
  rw [twoSheetFoldMap_fold, twoSheetFoldMap_fold] at h
  exact hkernel a b hv hw h


/-! Arbitrary open a-edge parameter: the new positive width depends on the
actual distance of t0 to BOTH closed endpoints. No geometry certificate input. -/

def nonOrientableAParameterEdgeCenter (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2) : Circle :=
  Real.fourierChar ((2 * (i.val : ℝ) + (side.val : ℝ) + t0.val) / (2 * p + 3 * n))

def nonOrientableAParameterRawSheet (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) : Complex.ClosedUnitDisc :=
  rawDiscRotation (nonOrientableAParameterEdgeCenter p n t0 i side) (rawDiscLogInverse q)


theorem nonOrientableAParameterRawSheet_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2) :
    Continuous (nonOrientableAParameterRawSheet p n t0 i side) :=
  (rawDiscRotation _).continuous.comp rawDiscLogInverse_continuous

/-- Actual Euclidean complex radius; this is not a product max-norm. -/

theorem nonOrientableAParameterRawSheet_norm (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    ‖(nonOrientableAParameterRawSheet p n t0 i side q).val‖ = Real.exp (-q.2.val) := by
  change ‖(nonOrientableAParameterEdgeCenter p n t0 i side : ℂ) *
    Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp]
  simp


def nonOrientableAParameterHalfWidth (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : ℝ :=
  nonOrientableAHalfWidth p n * min t0.val (1 - t0.val)

def nonOrientableAParameterClock (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  t0.val + (2 * p + 3 * n) * theta / (2 * Real.pi)

theorem nonOrientableAParameterHalfWidth_bounds (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    0 < nonOrientableAParameterHalfWidth p n t0 ∧ nonOrientableAParameterHalfWidth p n t0 < Real.pi := by
  have hw := nonOrientableAHalfWidth_bounds p n i
  have hm : 0 < min t0.val (1 - t0.val) := lt_min t0.property.1 (by linarith [t0.property.2])
  have hm1 : min t0.val (1 - t0.val) ≤ 1 := (min_le_left _ _).trans t0.property.2.le
  exact ⟨mul_pos hw.1 hm, lt_of_le_of_lt (mul_le_of_le_one_right hw.1.le hm1) hw.2⟩

theorem nonOrientableAParameterClock_window (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    nonOrientableAParameterClock p n t0 theta ∈
        Icc (t0.val - min t0.val (1 - t0.val) / 4) (t0.val + min t0.val (1 - t0.val) / 4) ∧
      nonOrientableAParameterClock p n t0 theta ∈ Ioo (0 : ℝ) 1 := by
  let margin := min t0.val (1 - t0.val)
  have hml : margin ≤ t0.val := min_le_left _ _
  have hmr : margin ≤ 1 - t0.val := min_le_right _ _
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  have hin : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hden : 0 < 2 * (2 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hwidth : nonOrientableAParameterHalfWidth p n t0 =
      Real.pi * margin / (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := by
    unfold nonOrientableAParameterHalfWidth nonOrientableAHalfWidth margin
    ring
  have hlo : -(Real.pi * margin) ≤ theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := by
    apply (div_le_iff₀ hden).mp
    simpa only [hwidth, neg_div] using ht.1
  have hhi : theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) ≤ Real.pi * margin := by
    apply (le_div_iff₀ hden).mp
    simpa only [hwidth] using ht.2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcl : -margin / 4 ≤ (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) := by
    apply (le_div_iff₀ hpi).mpr
    nlinarith
  have hcu : (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) ≤ margin / 4 := by
    apply (div_le_iff₀ hpi).mpr
    nlinarith
  unfold nonOrientableAParameterClock
  change _ ∈ Icc (t0.val - margin / 4) (t0.val + margin / 4) ∧ _ ∈ Ioo (0 : ℝ) 1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [t0.property.1], by linarith [t0.property.2]⟩⟩

theorem nonOrientableAParameterRawSheet_zero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2) (theta : ℝ) :
    nonOrientableAParameterRawSheet p n t0 i side (theta, ⟨0, by simp⟩) =
      nonOrientableAEdgePoint p n i side (nonOrientableAParameterClock p n t0 theta) := by
  have hd := (nonOrientableAEdgePoint_coordinate p n i side ⟨1 / 2, by norm_num⟩).1
  rw [nonOrientableAParameterRawSheet, nonOrientableAParameterEdgeCenter,
    rawDiscRotation_logInverse_zero_fourier]
  change Complex.ClosedUnitDisc.bdyPtOfReal _ = Complex.ClosedUnitDisc.bdyPtOfReal _
  congr 1
  unfold nonOrientableAParameterClock
  field_simp [hd.ne', Real.pi_ne_zero]
  ring


theorem nonOrientableAParameterRawSheet_zero_quot_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 0 (theta, ⟨0, by simp⟩)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 1 (theta, ⟨0, by simp⟩)) := by
  rw [nonOrientableAParameterRawSheet_zero, nonOrientableAParameterRawSheet_zero]
  exact nonOrientableAEdge_quot_eq p n i ⟨_, (nonOrientableAParameterClock_window p n t0 i ht).2⟩


theorem nonOrientableAParameterRawSheet_radial (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    (nonOrientableAParameterRawSheet p n t0 i side q).val = (Real.exp (-q.2.val) : ℂ) *
      (nonOrientableAEdgePoint p n i side (nonOrientableAParameterClock p n t0 q.1)).val := by
  have hz := congrArg Subtype.val (nonOrientableAParameterRawSheet_zero p n t0 i side q.1)
  change (nonOrientableAParameterEdgeCenter p n t0 i side : ℂ) * (rawDiscLogInverse q).val = _
  rw [rawDiscLogInverse_radial]
  rw [← hz]
  change (nonOrientableAParameterEdgeCenter p n t0 i side : ℂ) *
    ((Real.exp (-q.2.val) : ℂ) * (rawDiscLogInverse (q.1, ⟨0, by simp⟩)).val) =
      (Real.exp (-q.2.val) : ℂ) *
        ((nonOrientableAParameterEdgeCenter p n t0 i side : ℂ) * (rawDiscLogInverse (q.1, ⟨0, by simp⟩)).val)
  ring

/-- Within the fixed CLOSED angular window the actual raw sheets are each
injective and mutually disjoint, even at height zero. The only later quotient
collision will therefore come from the literal a identification. -/

theorem nonOrientableAParameterRawSheet_window_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (h : nonOrientableAParameterRawSheet p n t0 i side q = nonOrientableAParameterRawSheet p n t0 i other r) :
    side = other ∧ q = r := by
  have hn := congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) h
  simp only [nonOrientableAParameterRawSheet_norm] at hn
  have hh : q.2.val = r.2.val := neg_inj.mp (Real.exp_injective hn)
  have hm := congrArg Subtype.val h
  rw [nonOrientableAParameterRawSheet_radial, nonOrientableAParameterRawSheet_radial, hh] at hm
  have hexp : (Real.exp (-r.2.val) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero (-r.2.val)
  have hp : nonOrientableAEdgePoint p n i side (nonOrientableAParameterClock p n t0 q.1) =
      nonOrientableAEdgePoint p n i other (nonOrientableAParameterClock p n t0 r.1) :=
    Subtype.ext (mul_left_cancel₀ hexp hm)
  have hqc := (nonOrientableAParameterClock_window p n t0 i hq).2
  have hrc := (nonOrientableAParameterClock_window p n t0 i hr).2
  obtain ⟨hd, _, hxd⟩ := nonOrientableAEdgePoint_coordinate p n i side ⟨_, hqc⟩
  have hyd := (nonOrientableAEdgePoint_coordinate p n i other ⟨_, hrc⟩).2.2
  simp only [nonOrientableAEdgePoint] at hp
  have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd
    ⟨hxd.1.le, hxd.2.le⟩ hyd).mp hp
  have he' : ((2 * i.val + side.val : ℕ) : ℝ) + nonOrientableAParameterClock p n t0 q.1 =
      ((2 * i.val + other.val : ℕ) : ℝ) + nonOrientableAParameterClock p n t0 r.1 := by
    push_cast
    exact he
  obtain ⟨hs, hc⟩ := closedUnitCell_eq_openUnitCell ⟨hqc.1.le, hqc.2.le⟩ hrc he'
  have hside : side = other := Fin.ext (by omega)
  have htheta : q.1 = r.1 := by
    unfold nonOrientableAParameterClock at hc
    have hmul := congrArg (fun x : ℝ => x * (2 * Real.pi)) hc
    field_simp [Real.pi_ne_zero] at hmul
    nlinarith
  exact ⟨hside, Prod.ext htheta (Subtype.ext hh)⟩


def nonOrientableAParameterClampedTangent (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  max (-nonOrientableAParameterHalfWidth p n t0) (min (nonOrientableAParameterHalfWidth p n t0) theta)


theorem nonOrientableAParameterClampedTangent_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) :
    Continuous (nonOrientableAParameterClampedTangent p n t0) := by
  unfold nonOrientableAParameterClampedTangent
  fun_prop


theorem nonOrientableAParameterClampedTangent_mem (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (theta : ℝ) :
    nonOrientableAParameterClampedTangent p n t0 theta ∈
      Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) := by
  have hw := (nonOrientableAParameterHalfWidth_bounds p n t0 i).1
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩


theorem nonOrientableAParameterClampedTangent_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    nonOrientableAParameterClampedTangent p n t0 theta = theta := by
  unfold nonOrientableAParameterClampedTangent
  rw [min_eq_right ht.2, max_eq_right ht.1]


def nonOrientableAParameterDoubleRaw (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) : DoubleHalfPlane → Complex.ClosedUnitDisc :=
  Sum.elim (fun q => nonOrientableAParameterRawSheet p n t0 i 0 (nonOrientableAParameterClampedTangent p n t0 q.1, q.2))
    (fun q => nonOrientableAParameterRawSheet p n t0 i 1 (nonOrientableAParameterClampedTangent p n t0 q.1, q.2))


theorem nonOrientableAParameterDoubleRaw_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Continuous (nonOrientableAParameterDoubleRaw p n t0 i) := by
  have hc : Continuous (fun q : ℝ × Ici (0 : ℝ) =>
      (nonOrientableAParameterClampedTangent p n t0 q.1, q.2)) :=
    ((nonOrientableAParameterClampedTangent_continuous p n t0).comp continuous_fst).prodMk continuous_snd
  exact ((nonOrientableAParameterRawSheet_continuous p n t0 i 0).comp hc).sumElim
    ((nonOrientableAParameterRawSheet_continuous p n t0 i 1).comp hc)


theorem nonOrientableAParameterDoubleRaw_quot_respects (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (a b : DoubleHalfPlane) (h : doubleHalfPlaneRel a b) :
    Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i b) := by
  cases h with
  | seam theta =>
    exact nonOrientableAParameterRawSheet_zero_quot_eq p n t0 i
      (nonOrientableAParameterClampedTangent_mem p n t0 i theta)

/-- An actual continuous descent to the literal quotient. Clamping is used
only to extend the tangent globally; it is identically the actual tangent
on the closed local window, and no global injectivity is claimed. -/

def nonOrientableAParameterQuotientProjection (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Quot doubleHalfPlaneRel → Quot (NonOrientableRel p n) :=
  Quot.lift (fun z => Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i z))
    (nonOrientableAParameterDoubleRaw_quot_respects p n t0 i)


theorem nonOrientableAParameterQuotientProjection_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Continuous (nonOrientableAParameterQuotientProjection p n t0 i) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (nonOrientableAParameterDoubleRaw_continuous p n t0 i))


def nonOrientableAParameterFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) : (ℝ × ℝ) → Quot (NonOrientableRel p n) :=
  nonOrientableAParameterQuotientProjection p n t0 i ∘ doubleHalfPlaneHomeomorph.symm


theorem nonOrientableAParameterFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Continuous (nonOrientableAParameterFoldMap p n t0 i) :=
  (nonOrientableAParameterQuotientProjection_continuous p n t0 i).comp doubleHalfPlaneHomeomorph.symm.continuous


theorem nonOrientableAParameterFoldMap_upper (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientableAParameterFoldMap p n t0 i (q.1, q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientableAParameterRawSheet p n t0 i 0 (nonOrientableAParameterClampedTangent p n t0 q.1, q.2)) := by
  change nonOrientableAParameterQuotientProjection p n t0 i
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inl q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl


theorem nonOrientableAParameterFoldMap_lower (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientableAParameterFoldMap p n t0 i (q.1, -q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientableAParameterRawSheet p n t0 i 1 (nonOrientableAParameterClampedTangent p n t0 q.1, q.2)) := by
  change nonOrientableAParameterQuotientProjection p n t0 i
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inr q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

/-- Actual quotient kernel on the closed angular window. Positive-height
points are free; height-zero points have exactly the two literal a lifts. -/

theorem nonOrientableAParameterRawSheet_quot_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i side q) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i other r)) :
    q.1 = r.1 ∧ q.2.val = r.2.val ∧ (q.2.val = 0 ∨ side = other) := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientableAParameterClock_window p n t0 i hq).2
    have hqbase : Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientableAEdgePoint p n i 0 (nonOrientableAParameterClock p n t0 q.1)) := by
      calc
        _ = Quot.mk (NonOrientableRel p n)
            (nonOrientableAEdgePoint p n i side (nonOrientableAParameterClock p n t0 q.1)) := by
          congr 1
          rw [hqe, nonOrientableAParameterRawSheet_zero]
        _ = _ := by
          fin_cases side
          · rfl
          · exact (nonOrientableAEdge_quot_eq p n i ⟨_, hqc⟩).symm
    have ho := (nonOrientable_quot_eq_open_a_iff p n i ⟨_, hqc⟩
      (nonOrientableAParameterRawSheet p n t0 i other r)).mp (h.symm.trans hqbase)
    rcases ho with ho | ho
    · have hz := ho.trans (nonOrientableAParameterRawSheet_zero p n t0 i 0 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientableAParameterRawSheet_window_injective p n t0 i other 0 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
    · have hz := ho.trans (nonOrientableAParameterRawSheet_zero p n t0 i 1 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientableAParameterRawSheet_window_injective p n t0 i other 1 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
  · have hqpos : 0 < q.2.val := lt_of_le_of_ne (mem_Ici.mp q.2.property) (Ne.symm hq0)
    have hqin : nonOrientableAParameterRawSheet p n t0 i side q ∈ actualDiscInterior := by
      change ‖(nonOrientableAParameterRawSheet p n t0 i side q).val‖ < 1
      rw [nonOrientableAParameterRawSheet_norm]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have he := eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inl hqin)
    obtain ⟨hs, hqr⟩ := nonOrientableAParameterRawSheet_window_injective p n t0 i side other q r hq hr he
    exact ⟨congrArg (fun z : ℝ × Ici (0 : ℝ) => z.1) hqr,
      congrArg (fun z : ℝ × Ici (0 : ℝ) => z.2.val) hqr, Or.inr hs⟩


theorem nonOrientableAParameterFoldMap_fold (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (a : DoubleHalfPlane) :
    nonOrientableAParameterFoldMap p n t0 i (doubleHalfPlaneFold a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i a) := by
  cases a with
  | inl q => exact nonOrientableAParameterFoldMap_upper p n t0 i q
  | inr q => exact nonOrientableAParameterFoldMap_lower p n t0 i q


theorem nonOrientableAParameterDoubleRaw_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (a b : DoubleHalfPlane)
    (ha : (doubleHalfPlaneFold a).1 ∈
      Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (hb : (doubleHalfPlaneFold b).1 ∈
      Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i a) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterDoubleRaw p n t0 i b)) :
    doubleHalfPlaneFold a = doubleHalfPlaneFold b := by
  cases a with
  | inl q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at hb
      simp only [nonOrientableAParameterDoubleRaw, Sum.elim_inl,
        nonOrientableAParameterClampedTangent_eq p n t0 ha, nonOrientableAParameterClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientableAParameterRawSheet_quot_kernel p n t0 i 0 0 q r ha hb h
      exact Prod.ext ht hh
    | inr r =>
      change q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at hb
      simp only [nonOrientableAParameterDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientableAParameterClampedTangent_eq p n t0 ha, nonOrientableAParameterClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientableAParameterRawSheet_quot_kernel p n t0 i 0 1 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, q.2.val) = (r.1, -r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
  | inr q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at hb
      simp only [nonOrientableAParameterDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientableAParameterClampedTangent_eq p n t0 ha, nonOrientableAParameterClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientableAParameterRawSheet_quot_kernel p n t0 i 1 0 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, -q.2.val) = (r.1, r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
    | inr r =>
      change q.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) at hb
      simp only [nonOrientableAParameterDoubleRaw, Sum.elim_inr,
        nonOrientableAParameterClampedTangent_eq p n t0 ha, nonOrientableAParameterClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientableAParameterRawSheet_quot_kernel p n t0 i 1 1 q r ha hb h
      exact Prod.ext ht (congrArg Neg.neg hh)

/-- Only the actual CLOSED local strip is claimed injective. Clipping away
from this strip is a continuous extension and is not a global inverse. -/

theorem nonOrientableAParameterFoldMap_injOn_closedStrip (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Set.InjOn (nonOrientableAParameterFoldMap p n t0 i)
      {z | z.1 ∈ Icc (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)} := by
  intro v hv w hw h
  obtain ⟨a, rfl⟩ := doubleHalfPlaneFold_surjective v
  obtain ⟨b, rfl⟩ := doubleHalfPlaneFold_surjective w
  rw [nonOrientableAParameterFoldMap_fold, nonOrientableAParameterFoldMap_fold] at h
  exact nonOrientableAParameterDoubleRaw_kernel p n t0 i a b hv hw h

/-- A continuous injection of an actual open native Plane set into the
ORIGINAL native surface is an open embedding. Openness on every open subset
is derived from the frozen Brouwer public API, not supplied as an inverse
or chart certificate. No smoothness of a whole classification e is assumed. -/

def nonOrientableAParameterNativeDomain (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : Set SurfaceLocalGeometry.Plane :=
  {z | (nativeFoldCoordinateHomeomorph.symm z).1 ∈
    Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)}


theorem nonOrientableAParameterNativeDomain_isOpen (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : IsOpen (nonOrientableAParameterNativeDomain p n t0) :=
  isOpen_Ioo.preimage (continuous_fst.comp nativeFoldCoordinateHomeomorph.symm.continuous)


def nonOrientableAParameterNativeDomainZero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) : nonOrientableAParameterNativeDomain p n t0 :=
  ⟨nativeFoldCoordinateHomeomorph (0, 0), by
    have hw := (nonOrientableAParameterHalfWidth_bounds p n t0 i).1
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, 0))).1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩⟩


def nonOrientableAParameterNativeFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    SurfaceLocalGeometry.Plane → Quot (NonOrientableRel p n) :=
  nonOrientableAParameterFoldMap p n t0 i ∘ nativeFoldCoordinateHomeomorph.symm


theorem nonOrientableAParameterNativeFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Continuous (nonOrientableAParameterNativeFoldMap p n t0 i) :=
  (nonOrientableAParameterFoldMap_continuous p n t0 i).comp nativeFoldCoordinateHomeomorph.symm.continuous


theorem nonOrientableAParameterNativeFoldMap_injOn (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Set.InjOn (nonOrientableAParameterNativeFoldMap p n t0 i) (nonOrientableAParameterNativeDomain p n t0) := by
  intro z hz w hw h
  apply nativeFoldCoordinateHomeomorph.symm.injective
  exact nonOrientableAParameterFoldMap_injOn_closedStrip p n t0 i ⟨hz.1.le, hz.2.le⟩
    ⟨hw.1.le, hw.2.le⟩ h


theorem nonOrientableAParameterNativeFoldMap_restrict_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    Function.Injective (fun z : nonOrientableAParameterNativeDomain p n t0 => nonOrientableAParameterNativeFoldMap p n t0 i z.val) := by
  intro z w h
  apply Subtype.ext
  exact nonOrientableAParameterNativeFoldMap_injOn p n t0 i z.property w.property h

/-- The actual native original carrier supplies Brouwer charted-space data.
The literal model map and its injectivity were already constructed above. -/

theorem nonOrientableAParameterNativeFoldMap_isOpenEmbedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    Topology.IsOpenEmbedding (fun z : nonOrientableAParameterNativeDomain p n t0 =>
      nonOrientableAParameterNativeFoldMap p n t0 i z.val) := by
  have hf : Continuous (fun z : nonOrientableAParameterNativeDomain p n t0 =>
      e.symm (nonOrientableAParameterNativeFoldMap p n t0 i z.val)) :=
    e.symm.continuous.comp ((nonOrientableAParameterNativeFoldMap_continuous p n t0 i).comp continuous_subtype_val)
  have hi := e.symm.injective.comp (nonOrientableAParameterNativeFoldMap_restrict_injective p n t0 i)
  have h := nativePlaneContinuousInjection_isOpenEmbedding (nonOrientableAParameterNativeDomain_isOpen p n t0) _ hf hi
  simpa only [Function.comp_def, e.apply_symm_apply] using e.isOpenEmbedding.comp h

/-- GENUINE actual quotient chart at the middle of the same-direction a pair.
Its source, inverse and continuity are generated by the proved local map;
no desired chart, inverse or orientation certificate is an input. -/

def nonOrientableAParameterNativeChart {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    OpenPartialHomeomorph (Quot (NonOrientableRel p n)) SurfaceLocalGeometry.Plane := by
  letI : Nonempty (nonOrientableAParameterNativeDomain p n t0) := ⟨nonOrientableAParameterNativeDomainZero p n t0 i⟩
  let f := (nonOrientableAParameterNativeFoldMap_isOpenEmbedding p n t0 e i).toOpenPartialHomeomorph (fun z : nonOrientableAParameterNativeDomain p n t0 => nonOrientableAParameterNativeFoldMap p n t0 i z.val)
  let j := (nonOrientableAParameterNativeDomain_isOpen p n t0).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : nonOrientableAParameterNativeDomain p n t0 => z.val)
  exact f.symm.trans j


theorem nonOrientableAParameterNativeChart_source {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    (nonOrientableAParameterNativeChart p n t0 e i).source =
      range (fun z : nonOrientableAParameterNativeDomain p n t0 => nonOrientableAParameterNativeFoldMap p n t0 i z.val) := by
  simp only [nonOrientableAParameterNativeChart, mfld_simps, preimage_univ, inter_univ]


theorem nonOrientableAParameterNativeChart_target {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    (nonOrientableAParameterNativeChart p n t0 e i).target = nonOrientableAParameterNativeDomain p n t0 := by
  simp only [nonOrientableAParameterNativeChart, mfld_simps, preimage_univ, Subtype.range_coe_subtype]
  rfl


theorem nonOrientableAParameterNativeChart_spec {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : nonOrientableAParameterNativeDomain p n t0) :
    nonOrientableAParameterNativeFoldMap p n t0 i z.val ∈ (nonOrientableAParameterNativeChart p n t0 e i).source ∧
      nonOrientableAParameterNativeChart p n t0 e i (nonOrientableAParameterNativeFoldMap p n t0 i z.val) = z.val := by
  constructor
  · rw [nonOrientableAParameterNativeChart_source]
    exact ⟨z, rfl⟩
  · let : Nonempty (nonOrientableAParameterNativeDomain p n t0) := ⟨nonOrientableAParameterNativeDomainZero p n t0 i⟩
    let f := (nonOrientableAParameterNativeFoldMap_isOpenEmbedding p n t0 e i).toOpenPartialHomeomorph (fun z : nonOrientableAParameterNativeDomain p n t0 => nonOrientableAParameterNativeFoldMap p n t0 i z.val)
    have hf : f.symm (nonOrientableAParameterNativeFoldMap p n t0 i z.val) = z :=
      (nonOrientableAParameterNativeFoldMap_isOpenEmbedding p n t0 e i).toOpenPartialHomeomorph_left_inv _
    change (f.symm (nonOrientableAParameterNativeFoldMap p n t0 i z.val)).val = _
    rw [hf]


theorem nonOrientableAParameterNativeChart_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : nonOrientableAParameterNativeDomain p n t0) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm z.val = nonOrientableAParameterNativeFoldMap p n t0 i z.val := by
  have h := nonOrientableAParameterNativeChart_spec p n t0 e i z
  calc
    (nonOrientableAParameterNativeChart p n t0 e i).symm z.val =
        (nonOrientableAParameterNativeChart p n t0 e i).symm
          (nonOrientableAParameterNativeChart p n t0 e i (nonOrientableAParameterNativeFoldMap p n t0 i z.val)) := congrArg _ h.2.symm
    _ = nonOrientableAParameterNativeFoldMap p n t0 i z.val := (nonOrientableAParameterNativeChart p n t0 e i).left_inv h.1



theorem nonOrientableAParameterNativeDomain_connected (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) :
    IsConnected (nonOrientableAParameterNativeDomain p n t0) := by
  have hw := (nonOrientableAParameterHalfWidth_bounds p n t0 i).1
  have hr : IsConnected (Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioo (by linarith)).prod isConnected_univ
  have he : nonOrientableAParameterNativeDomain p n t0 = nativeFoldCoordinateHomeomorph ''
      (Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨nativeFoldCoordinateHomeomorph.symm z, ⟨hz, mem_univ _⟩,
        nativeFoldCoordinateHomeomorph.apply_symm_apply z⟩
    · rintro ⟨q, hq, rfl⟩
      change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph q)).1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)
      simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using hq.1
  rw [he]
  exact hr.image _ nativeFoldCoordinateHomeomorph.continuous.continuousOn


theorem nonOrientableAParameterNativeChart_source_connected {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    IsConnected (nonOrientableAParameterNativeChart p n t0 e i).source := by
  rw [nonOrientableAParameterNativeChart_source]
  let : ConnectedSpace (nonOrientableAParameterNativeDomain p n t0) :=
    isConnected_iff_connectedSpace.mp (nonOrientableAParameterNativeDomain_connected p n t0 i)
  exact isConnected_range ((nonOrientableAParameterNativeFoldMap_continuous p n t0 i).comp continuous_subtype_val)


theorem nonOrientableAParameterNativeChart_upper_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 0 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientableAParameterNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientableAParameterNativeChart_inverse p n t0 e i ⟨_, hz⟩
  simpa only [nonOrientableAParameterNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAParameterFoldMap_upper,
    nonOrientableAParameterClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h


theorem nonOrientableAParameterNativeChart_lower_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 1 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientableAParameterNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientableAParameterNativeChart_inverse p n t0 e i ⟨_, hz⟩
  simpa only [nonOrientableAParameterNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAParameterFoldMap_lower,
    nonOrientableAParameterClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h


theorem nonOrientableAParameterRawSheet_mem_discInterior (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) (hh : 0 < q.2.val) :
    nonOrientableAParameterRawSheet p n t0 i side q ∈ actualDiscInterior := by
  change ‖(nonOrientableAParameterRawSheet p n t0 i side q).val‖ < 1
  rw [nonOrientableAParameterRawSheet_norm]
  exact (Real.exp_lt_one_iff).mpr (by linarith)

/-- Actual upper overlap, including its genuine source guard, not a formula
outside an OpenPartialHomeomorph domain. Native signed normal is positive. -/

theorem nonOrientableAParameterNativeChart_upper_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientableAParameterEdgeCenter p n t0 i 0 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)) := by
  rw [nonOrientableAParameterNativeChart_upper_inverse p n t0 e i q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientableAParameterRawSheet_mem_discInterior p n t0 i 0 q hh⟩

/-- Actual lower overlap. Native signed normal=-height, so the exponential
normal coefficient is +1 when written in native Plane coordinates. -/

theorem nonOrientableAParameterNativeChart_lower_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientableAParameterNativeChart p n t0 e i).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientableAParameterEdgeCenter p n t0 i 1 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + (q.1 : ℂ) * Complex.I)) := by
  rw [nonOrientableAParameterNativeChart_lower_inverse p n t0 e i q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientableAParameterRawSheet_mem_discInterior p n t0 i 1 q hh⟩




theorem nonOrientableAParameterNativeChart_upper_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) (hh : 0 < z 0) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientableAParameterNativeChart p n t0 e i).symm z) =
        complexModelPlaneHomeomorph ((nonOrientableAParameterEdgeCenter p n t0 i 0 : ℂ) *
          Complex.exp (-(z 0 : ℂ) + (z 1 : ℂ) * Complex.I)) := by
  simpa only [nativeFoldCoordinateHomeomorph_from_coordinates] using
    nonOrientableAParameterNativeChart_upper_overlap p n t0 e i (z 1, ⟨z 0, hh.le⟩) ht hh

/-- The actual lower transition has exponential coefficient +native normal.
This is a whole open-region equality with its source guard. -/

theorem nonOrientableAParameterNativeChart_lower_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) (hh : z 0 < 0) :
    (nonOrientableAParameterNativeChart p n t0 e i).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientableAParameterNativeChart p n t0 e i).symm z) =
        complexModelPlaneHomeomorph ((nonOrientableAParameterEdgeCenter p n t0 i 1 : ℂ) *
          Complex.exp ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)) := by
  have hneg : 0 < -z 0 := by linarith
  simpa only [neg_neg, nativeFoldCoordinateHomeomorph_from_coordinates, Complex.ofReal_neg] using
    nonOrientableAParameterNativeChart_lower_overlap p n t0 e i (z 1, ⟨-z 0, hneg.le⟩) ht hneg



/-- Every raw representative of a point in the actual a-sheet lies on one
of the SAME two angular sheets. This quantifies over the WHOLE closed disk. -/

theorem nonOrientableAParameterRawSheet_all_preimages (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (side : Fin 2) (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0))
    (x : Complex.ClosedUnitDisc)
    (h : Quot.mk (NonOrientableRel p n) x =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i side q)) :
    ∃ other : Fin 2, x = nonOrientableAParameterRawSheet p n t0 i other q := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientableAParameterClock_window p n t0 i ⟨ht.1.le, ht.2.le⟩).2
    have hbase : Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientableAEdgePoint p n i 0 (nonOrientableAParameterClock p n t0 q.1)) := by
      rw [hqe, nonOrientableAParameterRawSheet_zero]
      fin_cases side
      · rfl
      · exact (nonOrientableAEdge_quot_eq p n i ⟨_, hqc⟩).symm
    have ho := (nonOrientable_quot_eq_open_a_iff p n i ⟨_, hqc⟩ x).mp (h.trans hbase)
    rcases ho with ho | ho
    · exact ⟨0, by rw [hqe, nonOrientableAParameterRawSheet_zero]; exact ho⟩
    · exact ⟨1, by rw [hqe, nonOrientableAParameterRawSheet_zero]; exact ho⟩
  · have hpos : 0 < q.2.val := lt_of_le_of_ne q.2.property (Ne.symm hq0)
    have hi := nonOrientableAParameterRawSheet_mem_discInterior p n t0 i side q hpos
    exact ⟨side, eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inr hi)⟩


def nonOrientableAParameterRawPatch (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p) : Set Complex.ClosedUnitDisc :=
  {x | ∃ side : Fin 2, ∃ q : ℝ × Ici (0 : ℝ),
    q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) ∧
      x = nonOrientableAParameterRawSheet p n t0 i side q}


theorem nonOrientableAParameterNativeFoldMap_upper_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    nonOrientableAParameterNativeFoldMap p n t0 i (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 0 q) := by
  simp only [nonOrientableAParameterNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAParameterFoldMap_upper,
    nonOrientableAParameterClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]


theorem nonOrientableAParameterNativeFoldMap_lower_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (i : Fin p)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0)) :
    nonOrientableAParameterNativeFoldMap p n t0 i (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 1 q) := by
  simp only [nonOrientableAParameterNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientableAParameterFoldMap_lower,
    nonOrientableAParameterClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]

/-- The chart is a literal saturated two-sheet quotient patch. No unwanted
raw point from any closed paired/unpaired edge or any vertex is admitted. -/

theorem nonOrientableAParameterNativeChart_source_preimage {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (x : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) x ∈ (nonOrientableAParameterNativeChart p n t0 e i).source ↔
      x ∈ nonOrientableAParameterRawPatch p n t0 i := by
  rw [nonOrientableAParameterNativeChart_source]
  constructor
  · rintro ⟨z, hz⟩
    let v := nativeFoldCoordinateHomeomorph.symm z.val
    have ht : v.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) := z.property
    by_cases hv : 0 ≤ v.2
    · let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨v.2, hv⟩)
      have he : nonOrientableAParameterNativeFoldMap p n t0 i z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 0 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, q.2.val) = z.val :=
          nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientableAParameterNativeFoldMap_upper_coordinates p n t0 i q ht
      obtain ⟨other, hother⟩ := nonOrientableAParameterRawSheet_all_preimages p n t0 i 0 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
    · have hvn : 0 ≤ -v.2 := by linarith
      let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨-v.2, hvn⟩)
      have he : nonOrientableAParameterNativeFoldMap p n t0 i z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientableAParameterRawSheet p n t0 i 1 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) = z.val := by
          change nativeFoldCoordinateHomeomorph (v.1, -(-v.2)) = z.val
          rw [neg_neg]
          exact nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientableAParameterNativeFoldMap_lower_coordinates p n t0 i q ht
      obtain ⟨other, hother⟩ := nonOrientableAParameterRawSheet_all_preimages p n t0 i 1 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
  · rintro ⟨side, q, ht, rfl⟩
    fin_cases side
    · have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientableAParameterNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientableAParameterNativeFoldMap_upper_coordinates p n t0 i q ht⟩
    · have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientableAParameterNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientableAParameterNativeFoldMap_lower_coordinates p n t0 i q ht⟩


theorem nonOrientableAParameterRawPatch_isOpen {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) :
    IsOpen (nonOrientableAParameterRawPatch p n t0 i) := by
  have he : nonOrientableAParameterRawPatch p n t0 i =
      (Quot.mk (NonOrientableRel p n)) ⁻¹' (nonOrientableAParameterNativeChart p n t0 e i).source := by
    ext x
    exact (nonOrientableAParameterNativeChart_source_preimage p n t0 e i x).symm
  rw [he]
  exact (nonOrientableAParameterNativeChart p n t0 e i).open_source.preimage continuous_quot_mk




/-- Every actual open a point, not only the old midpoint, is an ORIGINAL
native interior point. The supplied chart and full raw patch are actual. -/
theorem nonOrientable_open_a_isInteriorPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (i : Fin p) (side : Fin 2)
    (t0 : Ioo (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
      (e.symm (Quot.mk (NonOrientableRel p n) (nonOrientableAEdgePoint p n i side t0))) := by
  let q : ℝ × Ici (0 : ℝ) := (0, ⟨0, by simp⟩)
  have hw := (nonOrientableAParameterHalfWidth_bounds p n t0 i).1
  have ht : q.1 ∈ Ioo (-nonOrientableAParameterHalfWidth p n t0) (nonOrientableAParameterHalfWidth p n t0) :=
    ⟨neg_lt_zero.mpr hw, hw⟩
  have hsheet : nonOrientableAParameterRawSheet p n t0 i side q = nonOrientableAEdgePoint p n i side t0 := by
    rw [nonOrientableAParameterRawSheet_zero]
    simp only [nonOrientableAParameterClock, mul_zero, zero_div, add_zero]
  have hx : nonOrientableAEdgePoint p n i side t0 ∈ nonOrientableAParameterRawPatch p n t0 i :=
    ⟨side, q, ht, hsheet.symm⟩
  have hs := (nonOrientableAParameterNativeChart_source_preimage p n t0 e i _).mpr hx
  rw [nonOrientableAParameterNativeChart_source] at hs
  obtain ⟨z, hz⟩ := hs
  let f : nonOrientableAParameterNativeDomain p n t0 → S :=
    fun w => e.symm (nonOrientableAParameterNativeFoldMap p n t0 i w.val)
  have hf : Continuous f := e.symm.continuous.comp
    ((nonOrientableAParameterNativeFoldMap_continuous p n t0 i).comp continuous_subtype_val)
  have hi : Function.Injective f := e.symm.injective.comp
    (nonOrientableAParameterNativeFoldMap_restrict_injective p n t0 i)
  have h := openEuclideanEmbedding_isInteriorPoint SurfaceLocalGeometry.boundaryModel
    (nonOrientableAParameterNativeDomain_isOpen p n t0) f hf hi z
  change SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
    (e.symm (nonOrientableAParameterNativeFoldMap p n t0 i z.val)) at h
  change nonOrientableAParameterNativeFoldMap p n t0 i z.val = _ at hz
  rwa [hz] at h

/-- Physical positive unit cells of EVERY paired side. Negative c clocks
are converted using the literal full period, without deleting endpoints. -/
def orientablePairSlot (p n : ℕ) : OrientablePairIndex p n → Fin 2 → ℕ
  | .inl (.inl i), s => 4 * i.val + 2 * s.val
  | .inl (.inr i), s => 4 * i.val + 1 + 2 * s.val
  | .inr i, s => 4 * p + 3 * n - (3 * i.val + 1 + 2 * s.val)

def nonOrientablePairSlot (p n : ℕ) : NonOrientablePairIndex p n → Fin 2 → ℕ
  | .inl i, s => 2 * i.val + s.val
  | .inr i, s => 2 * p + 3 * n - (3 * i.val + 1 + 2 * s.val)

theorem orientablePairSlot_lt (p n : ℕ) (j : OrientablePairIndex p n) (s : Fin 2) :
    orientablePairSlot p n j s < 4 * p + 3 * n := by
  rcases j with (i | i) | i <;> fin_cases s <;> simp only [orientablePairSlot] <;> omega

theorem nonOrientablePairSlot_lt (p n : ℕ) (j : NonOrientablePairIndex p n) (s : Fin 2) :
    nonOrientablePairSlot p n j s < 2 * p + 3 * n := by
  rcases j with i | i <;> fin_cases s <;> simp only [nonOrientablePairSlot] <;> omega

theorem orientablePairSlot_injective (p n : ℕ) :
    Function.Injective (fun a : OrientablePairIndex p n × Fin 2 => orientablePairSlot p n a.1 a.2) := by
  intro x y h
  rcases x with ⟨(i | i) | i, s⟩ <;> rcases y with ⟨(j | j) | j, t⟩ <;>
    fin_cases s <;> fin_cases t <;> simp only [orientablePairSlot] at h
  all_goals try omega
  all_goals (congr 3; omega)

theorem nonOrientablePairSlot_injective (p n : ℕ) :
    Function.Injective (fun a : NonOrientablePairIndex p n × Fin 2 => nonOrientablePairSlot p n a.1 a.2) := by
  intro x y h
  rcases x with ⟨i | i, s⟩ <;> rcases y with ⟨j | j, t⟩ <;>
    fin_cases s <;> fin_cases t <;> simp only [nonOrientablePairSlot] at h
  all_goals try omega
  all_goals (congr 3; omega)



def orientablePairClock (p n : ℕ) : OrientablePairIndex p n → Fin 2 → ℝ → ℝ
  | .inl _, s, t => if s.val = 0 then t else 1 - t
  | .inr _, s, t => if s.val = 0 then 1 - t else t

def nonOrientablePairClock (p n : ℕ) : NonOrientablePairIndex p n → Fin 2 → ℝ → ℝ
  | .inl _, _, t => t
  | .inr _, s, t => if s.val = 0 then 1 - t else t

theorem orientablePairClock_mem_Icc (p n : ℕ) (j : OrientablePairIndex p n) (s : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : orientablePairClock p n j s t ∈ Icc (0 : ℝ) 1 := by
  rcases j with (i | i) | i <;> fin_cases s <;> simp only [orientablePairClock] <;>
    (try split_ifs) <;> constructor <;> linarith [ht.1, ht.2]

theorem nonOrientablePairClock_mem_Icc (p n : ℕ) (j : NonOrientablePairIndex p n) (s : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : nonOrientablePairClock p n j s t ∈ Icc (0 : ℝ) 1 := by
  rcases j with i | i <;> fin_cases s <;> simp only [nonOrientablePairClock] <;>
    (try split_ifs) <;> constructor <;> linarith [ht.1, ht.2]

theorem orientablePairClock_mem_Ioo (p n : ℕ) (j : OrientablePairIndex p n) (s : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : orientablePairClock p n j s t ∈ Ioo (0 : ℝ) 1 := by
  rcases j with (i | i) | i <;> fin_cases s <;> simp only [orientablePairClock] <;>
    (try split_ifs) <;> constructor <;> linarith [ht.1, ht.2]

theorem nonOrientablePairClock_mem_Ioo (p n : ℕ) (j : NonOrientablePairIndex p n) (s : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : nonOrientablePairClock p n j s t ∈ Ioo (0 : ℝ) 1 := by
  rcases j with i | i <;> fin_cases s <;> simp only [nonOrientablePairClock] <;>
    (try split_ifs) <;> constructor <;> linarith [ht.1, ht.2]

theorem orientablePairClock_injective (p n : ℕ) (j : OrientablePairIndex p n) (s : Fin 2) :
    Function.Injective (orientablePairClock p n j s) := by
  intro t v h
  rcases j with (i | i) | i <;> fin_cases s <;> simp only [orientablePairClock] at h <;>
    (try split_ifs at h) <;> linarith

theorem nonOrientablePairClock_injective (p n : ℕ) (j : NonOrientablePairIndex p n) (s : Fin 2) :
    Function.Injective (nonOrientablePairClock p n j s) := by
  intro t v h
  rcases j with i | i <;> fin_cases s <;> simp only [nonOrientablePairClock] at h <;>
    (try split_ifs at h) <;> linarith

def orientablePairPhysicalPoint (p n : ℕ) (j : OrientablePairIndex p n) (s : Fin 2) (t : ℝ) :
    Complex.ClosedUnitDisc :=
  scaledBoundaryPoint (4 * p + 3 * n)
    ((orientablePairSlot p n j s : ℝ) + orientablePairClock p n j s t)

def nonOrientablePairPhysicalPoint (p n : ℕ) (j : NonOrientablePairIndex p n) (s : Fin 2) (t : ℝ) :
    Complex.ClosedUnitDisc :=
  scaledBoundaryPoint (2 * p + 3 * n)
    ((nonOrientablePairSlot p n j s : ℝ) + nonOrientablePairClock p n j s t)

/-- Every closed primitive source parameter is included on the first side;
only the point being hit uses a strictly interior parameter. -/
theorem orientablePairPhysicalPoint_closed_open_hit (p n : ℕ)
    (j k : OrientablePairIndex p n) (s r : Fin 2) (v : Icc (0 : ℝ) 1) (t : Ioo (0 : ℝ) 1)
    (h : orientablePairPhysicalPoint p n j s v = orientablePairPhysicalPoint p n k r t) :
    j = k ∧ s = r ∧ v.val = t.val := by
  have hjs := orientablePairSlot_lt p n j s
  have hkr := orientablePairSlot_lt p n k r
  have hjr : (orientablePairSlot p n j s : ℝ) + 1 ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hjs
  have hkr' : (orientablePairSlot p n k r : ℝ) + 1 ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hkr
  have hj0 : 0 ≤ (orientablePairSlot p n j s : ℝ) := Nat.cast_nonneg _
  have hk0 : 0 ≤ (orientablePairSlot p n k r : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hv := orientablePairClock_mem_Icc p n j s v.property
  have ht := orientablePairClock_mem_Ioo p n k r t.property
  have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd
    (show (orientablePairSlot p n j s : ℝ) + orientablePairClock p n j s v ∈
      Icc 0 (4 * (p : ℝ) + 3 * (n : ℝ)) from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (show (orientablePairSlot p n k r : ℝ) + orientablePairClock p n k r t ∈
      Ioo 0 (4 * (p : ℝ) + 3 * (n : ℝ)) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mp h
  obtain ⟨hslot, hclock⟩ := closedUnitCell_eq_openUnitCell hv ht he
  have hpair : (j, s) = (k, r) := orientablePairSlot_injective p n hslot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨rfl, rfl, orientablePairClock_injective p n j s hclock⟩

theorem nonOrientablePairPhysicalPoint_closed_open_hit (p n : ℕ)
    (j k : NonOrientablePairIndex p n) (s r : Fin 2) (v : Icc (0 : ℝ) 1) (t : Ioo (0 : ℝ) 1)
    (h : nonOrientablePairPhysicalPoint p n j s v = nonOrientablePairPhysicalPoint p n k r t) :
    j = k ∧ s = r ∧ v.val = t.val := by
  have hjs := nonOrientablePairSlot_lt p n j s
  have hkr := nonOrientablePairSlot_lt p n k r
  have hjr : (nonOrientablePairSlot p n j s : ℝ) + 1 ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hjs
  have hkr' : (nonOrientablePairSlot p n k r : ℝ) + 1 ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hkr
  have hj0 : 0 ≤ (nonOrientablePairSlot p n j s : ℝ) := Nat.cast_nonneg _
  have hk0 : 0 ≤ (nonOrientablePairSlot p n k r : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hv := nonOrientablePairClock_mem_Icc p n j s v.property
  have ht := nonOrientablePairClock_mem_Ioo p n k r t.property
  have he := (scaledBoundaryPoint_eq_iff_positive_closed_open hd
    (show (nonOrientablePairSlot p n j s : ℝ) + nonOrientablePairClock p n j s v ∈
      Icc 0 (2 * (p : ℝ) + 3 * (n : ℝ)) from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (show (nonOrientablePairSlot p n k r : ℝ) + nonOrientablePairClock p n k r t ∈
      Ioo 0 (2 * (p : ℝ) + 3 * (n : ℝ)) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mp h
  obtain ⟨hslot, hclock⟩ := closedUnitCell_eq_openUnitCell hv ht he
  have hpair : (j, s) = (k, r) := nonOrientablePairSlot_injective p n hslot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact ⟨rfl, rfl, nonOrientablePairClock_injective p n j s hclock⟩



/-- Exact equality to the original primitive maps, including every CLOSED
source endpoint. The c-cell uses the literal whole-period identity. -/
theorem orientableRawPairLeft_eq_physical (p n : ℕ) (j : OrientablePairIndex p n)
    (v : Icc (0 : ℝ) 1) :
    orientableRawPairLeft p n j v = orientablePairPhysicalPoint p n j 0 v := by
  rcases j with (i | i) | i <;> simp only [orientableRawPairLeft, scaledBoundarySegment, ContinuousMap.coe_mk, one_mul, neg_one_mul]
  · change scaledBoundaryPoint (4 * p + 3 * n) (4 * (i.val : ℝ) + v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * i.val + 2 * 0 : ℕ) : ℝ) + v.val)
    congr 1
    push_cast
    ring
  · change scaledBoundaryPoint (4 * p + 3 * n) (4 * (i.val : ℝ) + 1 + v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * i.val + 1 + 2 * 0 : ℕ) : ℝ) + v.val)
    congr 1
    push_cast
    ring
  · have hn : 3 * i.val + 1 ≤ 4 * p + 3 * n := by omega
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
    change scaledBoundaryPoint (4 * p + 3 * n) (-(3 * (i.val : ℝ)) - v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * p + 3 * n - (3 * i.val + 1) : ℕ) : ℝ) + (1 - v.val))
    rw [Nat.cast_sub hn]
    push_cast
    calc
      _ = scaledBoundaryPoint (4 * p + 3 * n) (-(3 * (i.val : ℝ)) - v.val + (4 * p + 3 * n)) :=
        (scaledBoundaryPoint_add_period hd _).symm
      _ = _ := by congr 1; ring

theorem orientableRawPairRight_eq_physical (p n : ℕ) (j : OrientablePairIndex p n)
    (v : Icc (0 : ℝ) 1) :
    orientableRawPairRight p n j v = orientablePairPhysicalPoint p n j 1 v := by
  rcases j with (i | i) | i <;> simp only [orientableRawPairRight, scaledBoundarySegment, ContinuousMap.coe_mk, one_mul, neg_one_mul]
  · change scaledBoundaryPoint (4 * p + 3 * n) (4 * (i.val : ℝ) + 3 - v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * i.val + 2 : ℕ) : ℝ) + (1 - v.val))
    congr 1
    push_cast
    ring
  · change scaledBoundaryPoint (4 * p + 3 * n) (4 * (i.val : ℝ) + 4 - v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * i.val + 1 + 2 : ℕ) : ℝ) + (1 - v.val))
    congr 1
    push_cast
    ring
  · have hn : 3 * i.val + 3 ≤ 4 * p + 3 * n := by omega
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
    change scaledBoundaryPoint (4 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3 + v.val) =
      scaledBoundaryPoint (4 * p + 3 * n) (((4 * p + 3 * n - (3 * i.val + 3) : ℕ) : ℝ) + v.val)
    rw [Nat.cast_sub hn]
    push_cast
    calc
      _ = scaledBoundaryPoint (4 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3 + v.val + (4 * p + 3 * n)) :=
        (scaledBoundaryPoint_add_period hd _).symm
      _ = _ := by congr 1; ring

theorem nonOrientableRawPairLeft_eq_physical (p n : ℕ) (j : NonOrientablePairIndex p n)
    (v : Icc (0 : ℝ) 1) :
    nonOrientableRawPairLeft p n j v = nonOrientablePairPhysicalPoint p n j 0 v := by
  rcases j with i | i <;> simp only [nonOrientableRawPairLeft, scaledBoundarySegment, ContinuousMap.coe_mk, one_mul, neg_one_mul]
  · change scaledBoundaryPoint (2 * p + 3 * n) (2 * (i.val : ℝ) + v.val) =
      scaledBoundaryPoint (2 * p + 3 * n) (((2 * i.val + 0 : ℕ) : ℝ) + v.val)
    congr 1
    push_cast
    ring
  · have hn : 3 * i.val + 1 ≤ 2 * p + 3 * n := by omega
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
    change scaledBoundaryPoint (2 * p + 3 * n) (-(3 * (i.val : ℝ)) - v.val) =
      scaledBoundaryPoint (2 * p + 3 * n) (((2 * p + 3 * n - (3 * i.val + 1) : ℕ) : ℝ) + (1 - v.val))
    rw [Nat.cast_sub hn]
    push_cast
    calc
      _ = scaledBoundaryPoint (2 * p + 3 * n) (-(3 * (i.val : ℝ)) - v.val + (2 * p + 3 * n)) :=
        (scaledBoundaryPoint_add_period hd _).symm
      _ = _ := by congr 1; ring

theorem nonOrientableRawPairRight_eq_physical (p n : ℕ) (j : NonOrientablePairIndex p n)
    (v : Icc (0 : ℝ) 1) :
    nonOrientableRawPairRight p n j v = nonOrientablePairPhysicalPoint p n j 1 v := by
  rcases j with i | i <;> simp only [nonOrientableRawPairRight, scaledBoundarySegment, ContinuousMap.coe_mk, one_mul]
  · change scaledBoundaryPoint (2 * p + 3 * n) (2 * (i.val : ℝ) + 1 + v.val) =
      scaledBoundaryPoint (2 * p + 3 * n) (((2 * i.val + 1 : ℕ) : ℝ) + v.val)
    congr 1
    push_cast
    ring
  · have hn : 3 * i.val + 3 ≤ 2 * p + 3 * n := by omega
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
    change scaledBoundaryPoint (2 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3 + v.val) =
      scaledBoundaryPoint (2 * p + 3 * n) (((2 * p + 3 * n - (3 * i.val + 3) : ℕ) : ℝ) + v.val)
    rw [Nat.cast_sub hn]
    push_cast
    calc
      _ = scaledBoundaryPoint (2 * p + 3 * n) (-(3 * (i.val : ℝ)) - 3 + v.val + (2 * p + 3 * n)) :=
        (scaledBoundaryPoint_add_period hd _).symm
      _ = _ := by congr 1; ring



def orientablePairOrbit (p n : ℕ) (j : OrientablePairIndex p n) (t : Ioo (0 : ℝ) 1) : Set Complex.ClosedUnitDisc :=
  {z | z = orientablePairPhysicalPoint p n j 0 t ∨ z = orientablePairPhysicalPoint p n j 1 t}

/-- Saturation under EVERY primitive CLOSED pairing. The whole closed
source is used, while the target remains a strictly interior point. -/
theorem orientablePairOrbit_saturated (p n : ℕ) (j : OrientablePairIndex p n) (t : Ioo (0 : ℝ) 1)
    (x y : Complex.ClosedUnitDisc) (h : OrientableRel p n x y) :
    x ∈ orientablePairOrbit p n j t ↔ y ∈ orientablePairOrbit p n j t := by
  obtain ⟨k, v, rfl, rfl⟩ := (orientableRel_iff_rawPair p n x y).mp h
  rw [orientableRawPairLeft_eq_physical, orientableRawPairRight_eq_physical]
  constructor
  · rintro (h | h)
    · obtain ⟨hk, _, hv⟩ := orientablePairPhysicalPoint_closed_open_hit p n k j 0 0 v t h
      subst k
      right
      change orientablePairPhysicalPoint p n j 1 v = orientablePairPhysicalPoint p n j 1 t
      rw [hv]
    · obtain ⟨_, hs, _⟩ := orientablePairPhysicalPoint_closed_open_hit p n k j 0 1 v t h
      norm_num at hs
  · rintro (h | h)
    · obtain ⟨_, hs, _⟩ := orientablePairPhysicalPoint_closed_open_hit p n k j 1 0 v t h
      norm_num at hs
    · obtain ⟨hk, _, hv⟩ := orientablePairPhysicalPoint_closed_open_hit p n k j 1 1 v t h
      subst k
      left
      change orientablePairPhysicalPoint p n j 0 v = orientablePairPhysicalPoint p n j 0 t
      rw [hv]

theorem orientablePairPhysicalPoint_quot_eq (p n : ℕ) (j : OrientablePairIndex p n) (t : Ioo (0 : ℝ) 1) :
    Quot.mk (OrientableRel p n) (orientablePairPhysicalPoint p n j 0 t) =
      Quot.mk (OrientableRel p n) (orientablePairPhysicalPoint p n j 1 t) := by
  let v : Icc (0 : ℝ) 1 := ⟨t.val, t.property.1.le, t.property.2.le⟩
  simpa only [orientableRawPairLeft_eq_physical, orientableRawPairRight_eq_physical] using
    Quot.sound (orientableRawPair_rel p n j v)

/-- WHOLE raw-disk fibres for EVERY paired open edge. All literal a/b/c
primitive endpoints and all finite EqvGen chains are accounted for. -/
theorem orientablePairPhysicalPoint_quot_fibre (p n : ℕ) (j : OrientablePairIndex p n)
    (t : Ioo (0 : ℝ) 1) (x : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p n) x = Quot.mk (OrientableRel p n) (orientablePairPhysicalPoint p n j 0 t) ↔
      x ∈ orientablePairOrbit p n j t := by
  constructor
  · intro h
    exact (actualSaturatedEqvGen_mem_iff _ _ (orientablePairOrbit_saturated p n j t)
      (Quot.eqvGen_exact h.symm)).mp (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact (orientablePairPhysicalPoint_quot_eq p n j t).symm


def nonOrientablePairOrbit (p n : ℕ) (j : NonOrientablePairIndex p n) (t : Ioo (0 : ℝ) 1) : Set Complex.ClosedUnitDisc :=
  {z | z = nonOrientablePairPhysicalPoint p n j 0 t ∨ z = nonOrientablePairPhysicalPoint p n j 1 t}

/-- Saturation under EVERY primitive CLOSED pairing. The whole closed
source is used, while the target remains a strictly interior point. -/
theorem nonOrientablePairOrbit_saturated (p n : ℕ) (j : NonOrientablePairIndex p n) (t : Ioo (0 : ℝ) 1)
    (x y : Complex.ClosedUnitDisc) (h : NonOrientableRel p n x y) :
    x ∈ nonOrientablePairOrbit p n j t ↔ y ∈ nonOrientablePairOrbit p n j t := by
  obtain ⟨k, v, rfl, rfl⟩ := (nonOrientableRel_iff_rawPair p n x y).mp h
  rw [nonOrientableRawPairLeft_eq_physical, nonOrientableRawPairRight_eq_physical]
  constructor
  · rintro (h | h)
    · obtain ⟨hk, _, hv⟩ := nonOrientablePairPhysicalPoint_closed_open_hit p n k j 0 0 v t h
      subst k
      right
      change nonOrientablePairPhysicalPoint p n j 1 v = nonOrientablePairPhysicalPoint p n j 1 t
      rw [hv]
    · obtain ⟨_, hs, _⟩ := nonOrientablePairPhysicalPoint_closed_open_hit p n k j 0 1 v t h
      norm_num at hs
  · rintro (h | h)
    · obtain ⟨_, hs, _⟩ := nonOrientablePairPhysicalPoint_closed_open_hit p n k j 1 0 v t h
      norm_num at hs
    · obtain ⟨hk, _, hv⟩ := nonOrientablePairPhysicalPoint_closed_open_hit p n k j 1 1 v t h
      subst k
      left
      change nonOrientablePairPhysicalPoint p n j 0 v = nonOrientablePairPhysicalPoint p n j 0 t
      rw [hv]

theorem nonOrientablePairPhysicalPoint_quot_eq (p n : ℕ) (j : NonOrientablePairIndex p n) (t : Ioo (0 : ℝ) 1) :
    Quot.mk (NonOrientableRel p n) (nonOrientablePairPhysicalPoint p n j 0 t) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairPhysicalPoint p n j 1 t) := by
  let v : Icc (0 : ℝ) 1 := ⟨t.val, t.property.1.le, t.property.2.le⟩
  simpa only [nonOrientableRawPairLeft_eq_physical, nonOrientableRawPairRight_eq_physical] using
    Quot.sound (nonOrientableRawPair_rel p n j v)

/-- WHOLE raw-disk fibres for EVERY paired open edge. All literal a/b/c
primitive endpoints and all finite EqvGen chains are accounted for. -/
theorem nonOrientablePairPhysicalPoint_quot_fibre (p n : ℕ) (j : NonOrientablePairIndex p n)
    (t : Ioo (0 : ℝ) 1) (x : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) x = Quot.mk (NonOrientableRel p n) (nonOrientablePairPhysicalPoint p n j 0 t) ↔
      x ∈ nonOrientablePairOrbit p n j t := by
  constructor
  · intro h
    exact (actualSaturatedEqvGen_mem_iff _ _ (nonOrientablePairOrbit_saturated p n j t)
      (Quot.eqvGen_exact h.symm)).mp (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact (nonOrientablePairPhysicalPoint_quot_eq p n j t).symm


/-! All literal Orientable paired a/b/c interior parameters. Actual closed
slot/clock equations and whole raw fibres supply every geometry premise. -/

def orientablePairSlope (p n : ℕ) : OrientablePairIndex p n → Fin 2 → ℝ
  | .inl _, side => if side.val = 0 then 1 else -1
  | .inr _, side => if side.val = 0 then -1 else 1

theorem orientablePairClock_affine (p n : ℕ) (j : OrientablePairIndex p n) (side : Fin 2) (a b : ℝ) :
    orientablePairClock p n j side (a + b) = orientablePairClock p n j side a + orientablePairSlope p n j side * b := by
  rcases j with (i | i) | i <;> fin_cases side <;>
    simp [orientablePairClock, orientablePairSlope]
  all_goals ring

def orientablePairedEdgeCenter (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2) : Circle :=
  Real.fourierChar (((orientablePairSlot p n j side : ℝ) + orientablePairClock p n j side t0) / (4 * p + 3 * n))

def orientablePairedRawSheet (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) : Complex.ClosedUnitDisc :=
  rawDiscRotation (orientablePairedEdgeCenter p n t0 j side) (rawDiscLogInverse (orientablePairSlope p n j side * q.1, q.2))

theorem orientablePairedRawSheet_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2) :
    Continuous (orientablePairedRawSheet p n t0 j side) := by
  unfold orientablePairedRawSheet
  exact (rawDiscRotation _).continuous.comp (rawDiscLogInverse_continuous.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd))

theorem orientablePairedRawSheet_norm (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    ‖(orientablePairedRawSheet p n t0 j side q).val‖ = Real.exp (-q.2.val) := by
  change ‖(orientablePairedEdgeCenter p n t0 j side : ℂ) *
    Complex.exp (-(q.2.val : ℂ) + ((orientablePairSlope p n j side * q.1 : ℝ) : ℂ) * Complex.I)‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp]
  simp



def orientablePairedHalfWidth (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : ℝ :=
  Real.pi / (2 * (4 * p + 3 * n)) * min t0.val (1 - t0.val)

def orientablePairedClock (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  t0.val + (4 * p + 3 * n) * theta / (2 * Real.pi)

theorem orientablePairedHalfWidth_bounds (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    0 < orientablePairedHalfWidth p n t0 ∧ orientablePairedHalfWidth p n t0 < Real.pi := by
  have hs := orientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 4 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hden : 0 < 2 * (4 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hw : 0 < Real.pi / (2 * (4 * (p : ℝ) + 3 * (n : ℝ))) := div_pos Real.pi_pos hden
  have hwp : Real.pi / (2 * (4 * (p : ℝ) + 3 * (n : ℝ))) < Real.pi := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [Real.pi_pos]
  have hm : 0 < min t0.val (1 - t0.val) := lt_min t0.property.1 (by linarith [t0.property.2])
  have hm1 : min t0.val (1 - t0.val) ≤ 1 := (min_le_left _ _).trans t0.property.2.le
  exact ⟨mul_pos hw hm, lt_of_le_of_lt (mul_le_of_le_one_right hw.le hm1) hwp⟩

theorem orientablePairedClock_window (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) {theta : ℝ}
    (ht : theta ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    orientablePairedClock p n t0 theta ∈
        Icc (t0.val - min t0.val (1 - t0.val) / 4) (t0.val + min t0.val (1 - t0.val) / 4) ∧
      orientablePairedClock p n t0 theta ∈ Ioo (0 : ℝ) 1 := by
  let margin := min t0.val (1 - t0.val)
  have hml : margin ≤ t0.val := min_le_left _ _
  have hmr : margin ≤ 1 - t0.val := min_le_right _ _
  have hs := orientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 4 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hden : 0 < 2 * (4 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hwidth : orientablePairedHalfWidth p n t0 =
      Real.pi * margin / (2 * (4 * (p : ℝ) + 3 * (n : ℝ))) := by
    unfold orientablePairedHalfWidth margin
    ring
  have hlo : -(Real.pi * margin) ≤ theta * (2 * (4 * (p : ℝ) + 3 * (n : ℝ))) := by
    apply (div_le_iff₀ hden).mp
    simpa only [hwidth, neg_div] using ht.1
  have hhi : theta * (2 * (4 * (p : ℝ) + 3 * (n : ℝ))) ≤ Real.pi * margin := by
    apply (le_div_iff₀ hden).mp
    simpa only [hwidth] using ht.2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcl : -margin / 4 ≤ (4 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) := by
    apply (le_div_iff₀ hpi).mpr
    nlinarith
  have hcu : (4 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) ≤ margin / 4 := by
    apply (div_le_iff₀ hpi).mpr
    nlinarith
  unfold orientablePairedClock
  change _ ∈ Icc (t0.val - margin / 4) (t0.val + margin / 4) ∧ _ ∈ Ioo (0 : ℝ) 1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [t0.property.1], by linarith [t0.property.2]⟩⟩


theorem orientablePairedRawSheet_zero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2) (theta : ℝ) :
    orientablePairedRawSheet p n t0 j side (theta, ⟨0, by simp⟩) =
      orientablePairPhysicalPoint p n j side (orientablePairedClock p n t0 theta) := by
  have hs := orientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 4 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  rw [orientablePairedRawSheet, orientablePairedEdgeCenter, rawDiscRotation_logInverse_zero_fourier]
  change Complex.ClosedUnitDisc.bdyPtOfReal _ = Complex.ClosedUnitDisc.bdyPtOfReal _
  congr 1
  unfold orientablePairedClock
  rw [orientablePairClock_affine]
  field_simp [hd.ne', Real.pi_ne_zero]
  ring

theorem orientablePairedRawSheet_zero_quot_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) {theta : ℝ}
    (ht : theta ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 0 (theta, ⟨0, by simp⟩)) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 1 (theta, ⟨0, by simp⟩)) := by
  rw [orientablePairedRawSheet_zero, orientablePairedRawSheet_zero]
  exact orientablePairPhysicalPoint_quot_eq p n j ⟨_, (orientablePairedClock_window p n t0 j ht).2⟩



theorem orientablePairedRawSheet_radial (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    (orientablePairedRawSheet p n t0 j side q).val = (Real.exp (-q.2.val) : ℂ) *
      (orientablePairPhysicalPoint p n j side (orientablePairedClock p n t0 q.1)).val := by
  have hz := congrArg Subtype.val (orientablePairedRawSheet_zero p n t0 j side q.1)
  change (orientablePairedEdgeCenter p n t0 j side : ℂ) * (rawDiscLogInverse (orientablePairSlope p n j side * q.1, q.2)).val = _
  rw [rawDiscLogInverse_radial]
  rw [← hz]
  change (orientablePairedEdgeCenter p n t0 j side : ℂ) *
    ((Real.exp (-q.2.val) : ℂ) * (rawDiscLogInverse (orientablePairSlope p n j side * q.1, ⟨0, by simp⟩)).val) =
      (Real.exp (-q.2.val) : ℂ) *
        ((orientablePairedEdgeCenter p n t0 j side : ℂ) * (rawDiscLogInverse (orientablePairSlope p n j side * q.1, ⟨0, by simp⟩)).val)
  ring

/-- Within the fixed CLOSED angular window the actual raw sheets are each
injective and mutually disjoint, even at height zero. The only later quotient
collision will therefore come from the literal a identification. -/


theorem orientablePairedRawSheet_window_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (h : orientablePairedRawSheet p n t0 j side q = orientablePairedRawSheet p n t0 j other r) :
    side = other ∧ q = r := by
  have hn := congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) h
  simp only [orientablePairedRawSheet_norm] at hn
  have hh : q.2.val = r.2.val := neg_inj.mp (Real.exp_injective hn)
  have hm := congrArg Subtype.val h
  rw [orientablePairedRawSheet_radial, orientablePairedRawSheet_radial, hh] at hm
  have hexp : (Real.exp (-r.2.val) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-r.2.val)
  have hp : orientablePairPhysicalPoint p n j side (orientablePairedClock p n t0 q.1) =
      orientablePairPhysicalPoint p n j other (orientablePairedClock p n t0 r.1) := Subtype.ext (mul_left_cancel₀ hexp hm)
  have hqc := (orientablePairedClock_window p n t0 j hq).2
  have hrc := (orientablePairedClock_window p n t0 j hr).2
  obtain ⟨_, hside, hc⟩ := orientablePairPhysicalPoint_closed_open_hit p n j j side other
    ⟨_, hqc.1.le, hqc.2.le⟩ ⟨_, hrc⟩ hp
  have hs := orientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 4 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have htheta : q.1 = r.1 := by
    unfold orientablePairedClock at hc
    have hmul := congrArg (fun x : ℝ => x * (2 * Real.pi)) hc
    field_simp [Real.pi_ne_zero] at hmul
    nlinarith
  exact ⟨hside, Prod.ext htheta (Subtype.ext hh)⟩

def orientablePairedClampedTangent (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  max (-orientablePairedHalfWidth p n t0) (min (orientablePairedHalfWidth p n t0) theta)



theorem orientablePairedClampedTangent_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) :
    Continuous (orientablePairedClampedTangent p n t0) := by
  unfold orientablePairedClampedTangent
  fun_prop



theorem orientablePairedClampedTangent_mem (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (theta : ℝ) :
    orientablePairedClampedTangent p n t0 theta ∈
      Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) := by
  have hw := (orientablePairedHalfWidth_bounds p n t0 j).1
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩



theorem orientablePairedClampedTangent_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) {theta : ℝ}
    (ht : theta ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    orientablePairedClampedTangent p n t0 theta = theta := by
  unfold orientablePairedClampedTangent
  rw [min_eq_right ht.2, max_eq_right ht.1]



def orientablePairedDoubleRaw (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) : DoubleHalfPlane → Complex.ClosedUnitDisc :=
  Sum.elim (fun q => orientablePairedRawSheet p n t0 j 0 (orientablePairedClampedTangent p n t0 q.1, q.2))
    (fun q => orientablePairedRawSheet p n t0 j 1 (orientablePairedClampedTangent p n t0 q.1, q.2))



theorem orientablePairedDoubleRaw_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Continuous (orientablePairedDoubleRaw p n t0 j) := by
  have hc : Continuous (fun q : ℝ × Ici (0 : ℝ) =>
      (orientablePairedClampedTangent p n t0 q.1, q.2)) :=
    ((orientablePairedClampedTangent_continuous p n t0).comp continuous_fst).prodMk continuous_snd
  exact ((orientablePairedRawSheet_continuous p n t0 j 0).comp hc).sumElim
    ((orientablePairedRawSheet_continuous p n t0 j 1).comp hc)



theorem orientablePairedDoubleRaw_quot_respects (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (a b : DoubleHalfPlane) (h : doubleHalfPlaneRel a b) :
    Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j a) =
      Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j b) := by
  cases h with
  | seam theta =>
    exact orientablePairedRawSheet_zero_quot_eq p n t0 j
      (orientablePairedClampedTangent_mem p n t0 j theta)

/-- An actual continuous descent to the literal quotient. Clamping is used
only to extend the tangent globally; it is identically the actual tangent
on the closed local window, and no global injectivity is claimed. -/


def orientablePairedQuotientProjection (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Quot doubleHalfPlaneRel → Quot (OrientableRel p n) :=
  Quot.lift (fun z => Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j z))
    (orientablePairedDoubleRaw_quot_respects p n t0 j)



theorem orientablePairedQuotientProjection_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Continuous (orientablePairedQuotientProjection p n t0 j) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (orientablePairedDoubleRaw_continuous p n t0 j))



def orientablePairedFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) : (ℝ × ℝ) → Quot (OrientableRel p n) :=
  orientablePairedQuotientProjection p n t0 j ∘ doubleHalfPlaneHomeomorph.symm



theorem orientablePairedFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Continuous (orientablePairedFoldMap p n t0 j) :=
  (orientablePairedQuotientProjection_continuous p n t0 j).comp doubleHalfPlaneHomeomorph.symm.continuous



theorem orientablePairedFoldMap_upper (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (q : ℝ × Ici (0 : ℝ)) :
    orientablePairedFoldMap p n t0 j (q.1, q.2.val) =
      Quot.mk (OrientableRel p n)
        (orientablePairedRawSheet p n t0 j 0 (orientablePairedClampedTangent p n t0 q.1, q.2)) := by
  change orientablePairedQuotientProjection p n t0 j
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inl q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl



theorem orientablePairedFoldMap_lower (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (q : ℝ × Ici (0 : ℝ)) :
    orientablePairedFoldMap p n t0 j (q.1, -q.2.val) =
      Quot.mk (OrientableRel p n)
        (orientablePairedRawSheet p n t0 j 1 (orientablePairedClampedTangent p n t0 q.1, q.2)) := by
  change orientablePairedQuotientProjection p n t0 j
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inr q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

/-- Actual quotient kernel on the closed angular window. Positive-height
points are free; height-zero points have exactly the two literal a lifts. -/


theorem orientablePairedRawSheet_quot_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (h : Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j side q) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j other r)) :
    q.1 = r.1 ∧ q.2.val = r.2.val ∧ (q.2.val = 0 ∨ side = other) := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (orientablePairedClock_window p n t0 j hq).2
    have hqbase : Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j side q) =
        Quot.mk (OrientableRel p n)
          (orientablePairPhysicalPoint p n j 0 (orientablePairedClock p n t0 q.1)) := by
      calc
        _ = Quot.mk (OrientableRel p n)
            (orientablePairPhysicalPoint p n j side (orientablePairedClock p n t0 q.1)) := by
          congr 1
          rw [hqe, orientablePairedRawSheet_zero]
        _ = _ := by
          fin_cases side
          · rfl
          · exact (orientablePairPhysicalPoint_quot_eq p n j ⟨_, hqc⟩).symm
    have ho := (orientablePairPhysicalPoint_quot_fibre p n j ⟨_, hqc⟩
      (orientablePairedRawSheet p n t0 j other r)).mp (h.symm.trans hqbase)
    rcases ho with ho | ho
    · have hz := ho.trans (orientablePairedRawSheet_zero p n t0 j 0 q.1).symm
      obtain ⟨_, hre⟩ := orientablePairedRawSheet_window_injective p n t0 j other 0 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
    · have hz := ho.trans (orientablePairedRawSheet_zero p n t0 j 1 q.1).symm
      obtain ⟨_, hre⟩ := orientablePairedRawSheet_window_injective p n t0 j other 1 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
  · have hqpos : 0 < q.2.val := lt_of_le_of_ne (mem_Ici.mp q.2.property) (Ne.symm hq0)
    have hqin : orientablePairedRawSheet p n t0 j side q ∈ actualDiscInterior := by
      change ‖(orientablePairedRawSheet p n t0 j side q).val‖ < 1
      rw [orientablePairedRawSheet_norm]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have he := eqvGen_eq_of_freePart (OrientableRel p n) actualDiscInterior
      (orientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inl hqin)
    obtain ⟨hs, hqr⟩ := orientablePairedRawSheet_window_injective p n t0 j side other q r hq hr he
    exact ⟨congrArg (fun z : ℝ × Ici (0 : ℝ) => z.1) hqr,
      congrArg (fun z : ℝ × Ici (0 : ℝ) => z.2.val) hqr, Or.inr hs⟩



theorem orientablePairedFoldMap_fold (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (a : DoubleHalfPlane) :
    orientablePairedFoldMap p n t0 j (doubleHalfPlaneFold a) =
      Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j a) := by
  cases a with
  | inl q => exact orientablePairedFoldMap_upper p n t0 j q
  | inr q => exact orientablePairedFoldMap_lower p n t0 j q



theorem orientablePairedDoubleRaw_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (a b : DoubleHalfPlane)
    (ha : (doubleHalfPlaneFold a).1 ∈
      Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (hb : (doubleHalfPlaneFold b).1 ∈
      Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (h : Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j a) =
      Quot.mk (OrientableRel p n) (orientablePairedDoubleRaw p n t0 j b)) :
    doubleHalfPlaneFold a = doubleHalfPlaneFold b := by
  cases a with
  | inl q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at hb
      simp only [orientablePairedDoubleRaw, Sum.elim_inl,
        orientablePairedClampedTangent_eq p n t0 ha, orientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := orientablePairedRawSheet_quot_kernel p n t0 j 0 0 q r ha hb h
      exact Prod.ext ht hh
    | inr r =>
      change q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at hb
      simp only [orientablePairedDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        orientablePairedClampedTangent_eq p n t0 ha, orientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := orientablePairedRawSheet_quot_kernel p n t0 j 0 1 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, q.2.val) = (r.1, -r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
  | inr q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at hb
      simp only [orientablePairedDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        orientablePairedClampedTangent_eq p n t0 ha, orientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := orientablePairedRawSheet_quot_kernel p n t0 j 1 0 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, -q.2.val) = (r.1, r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
    | inr r =>
      change q.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) at hb
      simp only [orientablePairedDoubleRaw, Sum.elim_inr,
        orientablePairedClampedTangent_eq p n t0 ha, orientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := orientablePairedRawSheet_quot_kernel p n t0 j 1 1 q r ha hb h
      exact Prod.ext ht (congrArg Neg.neg hh)

/-- Only the actual CLOSED local strip is claimed injective. Clipping away
from this strip is a continuous extension and is not a global inverse. -/


theorem orientablePairedFoldMap_injOn_closedStrip (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Set.InjOn (orientablePairedFoldMap p n t0 j)
      {z | z.1 ∈ Icc (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)} := by
  intro v hv w hw h
  obtain ⟨a, rfl⟩ := doubleHalfPlaneFold_surjective v
  obtain ⟨b, rfl⟩ := doubleHalfPlaneFold_surjective w
  rw [orientablePairedFoldMap_fold, orientablePairedFoldMap_fold] at h
  exact orientablePairedDoubleRaw_kernel p n t0 j a b hv hw h

/-- A continuous injection of an actual open native Plane set into the
ORIGINAL native surface is an open embedding. Openness on every open subset
is derived from the frozen Brouwer public API, not supplied as an inverse
or chart certificate. No smoothness of a whole classification e is assumed. -/


def orientablePairedNativeDomain (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : Set SurfaceLocalGeometry.Plane :=
  {z | (nativeFoldCoordinateHomeomorph.symm z).1 ∈
    Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)}



theorem orientablePairedNativeDomain_isOpen (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : IsOpen (orientablePairedNativeDomain p n t0) :=
  isOpen_Ioo.preimage (continuous_fst.comp nativeFoldCoordinateHomeomorph.symm.continuous)



def orientablePairedNativeDomainZero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) : orientablePairedNativeDomain p n t0 :=
  ⟨nativeFoldCoordinateHomeomorph (0, 0), by
    have hw := (orientablePairedHalfWidth_bounds p n t0 j).1
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, 0))).1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩⟩



def orientablePairedNativeFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    SurfaceLocalGeometry.Plane → Quot (OrientableRel p n) :=
  orientablePairedFoldMap p n t0 j ∘ nativeFoldCoordinateHomeomorph.symm



theorem orientablePairedNativeFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Continuous (orientablePairedNativeFoldMap p n t0 j) :=
  (orientablePairedFoldMap_continuous p n t0 j).comp nativeFoldCoordinateHomeomorph.symm.continuous



theorem orientablePairedNativeFoldMap_injOn (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Set.InjOn (orientablePairedNativeFoldMap p n t0 j) (orientablePairedNativeDomain p n t0) := by
  intro z hz w hw h
  apply nativeFoldCoordinateHomeomorph.symm.injective
  exact orientablePairedFoldMap_injOn_closedStrip p n t0 j ⟨hz.1.le, hz.2.le⟩
    ⟨hw.1.le, hw.2.le⟩ h



theorem orientablePairedNativeFoldMap_restrict_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    Function.Injective (fun z : orientablePairedNativeDomain p n t0 => orientablePairedNativeFoldMap p n t0 j z.val) := by
  intro z w h
  apply Subtype.ext
  exact orientablePairedNativeFoldMap_injOn p n t0 j z.property w.property h

/-- The actual native original carrier supplies Brouwer charted-space data.
The literal model map and its injectivity were already constructed above. -/


theorem orientablePairedNativeFoldMap_isOpenEmbedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    Topology.IsOpenEmbedding (fun z : orientablePairedNativeDomain p n t0 =>
      orientablePairedNativeFoldMap p n t0 j z.val) := by
  have hf : Continuous (fun z : orientablePairedNativeDomain p n t0 =>
      e.symm (orientablePairedNativeFoldMap p n t0 j z.val)) :=
    e.symm.continuous.comp ((orientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)
  have hi := e.symm.injective.comp (orientablePairedNativeFoldMap_restrict_injective p n t0 j)
  have h := nativePlaneContinuousInjection_isOpenEmbedding (orientablePairedNativeDomain_isOpen p n t0) _ hf hi
  simpa only [Function.comp_def, e.apply_symm_apply] using e.isOpenEmbedding.comp h

/-- GENUINE actual quotient chart at the middle of the same-direction a pair.
Its source, inverse and continuity are generated by the proved local map;
no desired chart, inverse or orientation certificate is an input. -/


def orientablePairedNativeChart {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    OpenPartialHomeomorph (Quot (OrientableRel p n)) SurfaceLocalGeometry.Plane := by
  letI : Nonempty (orientablePairedNativeDomain p n t0) := ⟨orientablePairedNativeDomainZero p n t0 j⟩
  let f := (orientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph (fun z : orientablePairedNativeDomain p n t0 => orientablePairedNativeFoldMap p n t0 j z.val)
  let j := (orientablePairedNativeDomain_isOpen p n t0).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : orientablePairedNativeDomain p n t0 => z.val)
  exact f.symm.trans j



theorem orientablePairedNativeChart_source {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    (orientablePairedNativeChart p n t0 e j).source =
      range (fun z : orientablePairedNativeDomain p n t0 => orientablePairedNativeFoldMap p n t0 j z.val) := by
  simp only [orientablePairedNativeChart, mfld_simps, preimage_univ, inter_univ]



theorem orientablePairedNativeChart_target {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    (orientablePairedNativeChart p n t0 e j).target = orientablePairedNativeDomain p n t0 := by
  simp only [orientablePairedNativeChart, mfld_simps, preimage_univ, Subtype.range_coe_subtype]
  rfl



theorem orientablePairedNativeChart_spec {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (z : orientablePairedNativeDomain p n t0) :
    orientablePairedNativeFoldMap p n t0 j z.val ∈ (orientablePairedNativeChart p n t0 e j).source ∧
      orientablePairedNativeChart p n t0 e j (orientablePairedNativeFoldMap p n t0 j z.val) = z.val := by
  constructor
  · rw [orientablePairedNativeChart_source]
    exact ⟨z, rfl⟩
  · let : Nonempty (orientablePairedNativeDomain p n t0) := ⟨orientablePairedNativeDomainZero p n t0 j⟩
    let f := (orientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph (fun z : orientablePairedNativeDomain p n t0 => orientablePairedNativeFoldMap p n t0 j z.val)
    have hf : f.symm (orientablePairedNativeFoldMap p n t0 j z.val) = z :=
      (orientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph_left_inv _
    change (f.symm (orientablePairedNativeFoldMap p n t0 j z.val)).val = _
    rw [hf]



theorem orientablePairedNativeChart_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (z : orientablePairedNativeDomain p n t0) :
    (orientablePairedNativeChart p n t0 e j).symm z.val = orientablePairedNativeFoldMap p n t0 j z.val := by
  have h := orientablePairedNativeChart_spec p n t0 e j z
  calc
    (orientablePairedNativeChart p n t0 e j).symm z.val =
        (orientablePairedNativeChart p n t0 e j).symm
          (orientablePairedNativeChart p n t0 e j (orientablePairedNativeFoldMap p n t0 j z.val)) := congrArg _ h.2.symm
    _ = orientablePairedNativeFoldMap p n t0 j z.val := (orientablePairedNativeChart p n t0 e j).left_inv h.1




theorem orientablePairedNativeDomain_connected (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) :
    IsConnected (orientablePairedNativeDomain p n t0) := by
  have hw := (orientablePairedHalfWidth_bounds p n t0 j).1
  have hr : IsConnected (Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioo (by linarith)).prod isConnected_univ
  have he : orientablePairedNativeDomain p n t0 = nativeFoldCoordinateHomeomorph ''
      (Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨nativeFoldCoordinateHomeomorph.symm z, ⟨hz, mem_univ _⟩,
        nativeFoldCoordinateHomeomorph.apply_symm_apply z⟩
    · rintro ⟨q, hq, rfl⟩
      change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph q)).1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)
      simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using hq.1
  rw [he]
  exact hr.image _ nativeFoldCoordinateHomeomorph.continuous.continuousOn



theorem orientablePairedNativeChart_source_connected {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    IsConnected (orientablePairedNativeChart p n t0 e j).source := by
  rw [orientablePairedNativeChart_source]
  let : ConnectedSpace (orientablePairedNativeDomain p n t0) :=
    isConnected_iff_connectedSpace.mp (orientablePairedNativeDomain_connected p n t0 j)
  exact isConnected_range ((orientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)



theorem orientablePairedNativeChart_upper_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    (orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 0 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ orientablePairedNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := orientablePairedNativeChart_inverse p n t0 e j ⟨_, hz⟩
  simpa only [orientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, orientablePairedFoldMap_upper,
    orientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h



theorem orientablePairedNativeChart_lower_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    (orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 1 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ orientablePairedNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := orientablePairedNativeChart_inverse p n t0 e j ⟨_, hz⟩
  simpa only [orientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, orientablePairedFoldMap_lower,
    orientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h



theorem orientablePairedRawSheet_mem_discInterior (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) (hh : 0 < q.2.val) :
    orientablePairedRawSheet p n t0 j side q ∈ actualDiscInterior := by
  change ‖(orientablePairedRawSheet p n t0 j side q).val‖ < 1
  rw [orientablePairedRawSheet_norm]
  exact (Real.exp_lt_one_iff).mpr (by linarith)

/-- Actual upper overlap, including its genuine source guard, not a formula
outside an OpenPartialHomeomorph domain. Native signed normal is positive. -/


theorem orientablePairedNativeChart_upper_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) ∈
        (orientableInteriorNativeChart p n).source ∧
      orientableInteriorNativeChart p n
        ((orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))) =
        complexModelPlaneHomeomorph ((orientablePairedEdgeCenter p n t0 j 0 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + ((orientablePairSlope p n j 0 * q.1 : ℝ) : ℂ) * Complex.I)) := by
  rw [orientablePairedNativeChart_upper_inverse p n t0 e j q ht]
  exact actualInteriorNativeChart_spec _ (orientableRel_outside_discInterior p n)
    ⟨_, orientablePairedRawSheet_mem_discInterior p n t0 j 0 q hh⟩

/-- Actual lower overlap. Native signed normal=-height, so the exponential
normal coefficient is +1 when written in native Plane coordinates. -/


theorem orientablePairedNativeChart_lower_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) ∈
        (orientableInteriorNativeChart p n).source ∧
      orientableInteriorNativeChart p n
        ((orientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))) =
        complexModelPlaneHomeomorph ((orientablePairedEdgeCenter p n t0 j 1 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + ((orientablePairSlope p n j 1 * q.1 : ℝ) : ℂ) * Complex.I)) := by
  rw [orientablePairedNativeChart_lower_inverse p n t0 e j q ht]
  exact actualInteriorNativeChart_spec _ (orientableRel_outside_discInterior p n)
    ⟨_, orientablePairedRawSheet_mem_discInterior p n t0 j 1 q hh⟩





theorem orientablePairedNativeChart_upper_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) (hh : 0 < z 0) :
    (orientablePairedNativeChart p n t0 e j).symm z ∈ (orientableInteriorNativeChart p n).source ∧
      orientableInteriorNativeChart p n ((orientablePairedNativeChart p n t0 e j).symm z) =
        complexModelPlaneHomeomorph ((orientablePairedEdgeCenter p n t0 j 0 : ℂ) *
          Complex.exp (-(z 0 : ℂ) + ((orientablePairSlope p n j 0 * z 1 : ℝ) : ℂ) * Complex.I)) := by
  simpa only [nativeFoldCoordinateHomeomorph_from_coordinates] using
    orientablePairedNativeChart_upper_overlap p n t0 e j (z 1, ⟨z 0, hh.le⟩) ht hh

/-- The actual lower transition has exponential coefficient +native normal.
This is a whole open-region equality with its source guard. -/


theorem orientablePairedNativeChart_lower_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) (hh : z 0 < 0) :
    (orientablePairedNativeChart p n t0 e j).symm z ∈ (orientableInteriorNativeChart p n).source ∧
      orientableInteriorNativeChart p n ((orientablePairedNativeChart p n t0 e j).symm z) =
        complexModelPlaneHomeomorph ((orientablePairedEdgeCenter p n t0 j 1 : ℂ) *
          Complex.exp ((z 0 : ℂ) + ((orientablePairSlope p n j 1 * z 1 : ℝ) : ℂ) * Complex.I)) := by
  have hneg : 0 < -z 0 := by linarith
  simpa only [neg_neg, nativeFoldCoordinateHomeomorph_from_coordinates, Complex.ofReal_neg] using
    orientablePairedNativeChart_lower_overlap p n t0 e j (z 1, ⟨-z 0, hneg.le⟩) ht hneg



/-- Every raw representative of a point in the actual a-sheet lies on one
of the SAME two angular sheets. This quantifies over the WHOLE closed disk. -/


theorem orientablePairedRawSheet_all_preimages (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (side : Fin 2) (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0))
    (x : Complex.ClosedUnitDisc)
    (h : Quot.mk (OrientableRel p n) x =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j side q)) :
    ∃ other : Fin 2, x = orientablePairedRawSheet p n t0 j other q := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (orientablePairedClock_window p n t0 j ⟨ht.1.le, ht.2.le⟩).2
    have hbase : Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j side q) =
        Quot.mk (OrientableRel p n)
          (orientablePairPhysicalPoint p n j 0 (orientablePairedClock p n t0 q.1)) := by
      rw [hqe, orientablePairedRawSheet_zero]
      fin_cases side
      · rfl
      · exact (orientablePairPhysicalPoint_quot_eq p n j ⟨_, hqc⟩).symm
    have ho := (orientablePairPhysicalPoint_quot_fibre p n j ⟨_, hqc⟩ x).mp (h.trans hbase)
    rcases ho with ho | ho
    · exact ⟨0, by rw [hqe, orientablePairedRawSheet_zero]; exact ho⟩
    · exact ⟨1, by rw [hqe, orientablePairedRawSheet_zero]; exact ho⟩
  · have hpos : 0 < q.2.val := lt_of_le_of_ne q.2.property (Ne.symm hq0)
    have hi := orientablePairedRawSheet_mem_discInterior p n t0 j side q hpos
    exact ⟨side, eqvGen_eq_of_freePart (OrientableRel p n) actualDiscInterior
      (orientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inr hi)⟩



def orientablePairedRawPatch (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n) : Set Complex.ClosedUnitDisc :=
  {x | ∃ side : Fin 2, ∃ q : ℝ × Ici (0 : ℝ),
    q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) ∧
      x = orientablePairedRawSheet p n t0 j side q}



theorem orientablePairedNativeFoldMap_upper_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    orientablePairedNativeFoldMap p n t0 j (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 0 q) := by
  simp only [orientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, orientablePairedFoldMap_upper,
    orientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]



theorem orientablePairedNativeFoldMap_lower_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : OrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0)) :
    orientablePairedNativeFoldMap p n t0 j (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 1 q) := by
  simp only [orientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, orientablePairedFoldMap_lower,
    orientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]

/-- The chart is a literal saturated two-sheet quotient patch. No unwanted
raw point from any closed paired/unpaired edge or any vertex is admitted. -/


theorem orientablePairedNativeChart_source_preimage {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (x : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p n) x ∈ (orientablePairedNativeChart p n t0 e j).source ↔
      x ∈ orientablePairedRawPatch p n t0 j := by
  rw [orientablePairedNativeChart_source]
  constructor
  · rintro ⟨z, hz⟩
    let v := nativeFoldCoordinateHomeomorph.symm z.val
    have ht : v.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) := z.property
    by_cases hv : 0 ≤ v.2
    · let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨v.2, hv⟩)
      have he : orientablePairedNativeFoldMap p n t0 j z.val =
          Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 0 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, q.2.val) = z.val :=
          nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact orientablePairedNativeFoldMap_upper_coordinates p n t0 j q ht
      obtain ⟨other, hother⟩ := orientablePairedRawSheet_all_preimages p n t0 j 0 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
    · have hvn : 0 ≤ -v.2 := by linarith
      let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨-v.2, hvn⟩)
      have he : orientablePairedNativeFoldMap p n t0 j z.val =
          Quot.mk (OrientableRel p n) (orientablePairedRawSheet p n t0 j 1 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) = z.val := by
          change nativeFoldCoordinateHomeomorph (v.1, -(-v.2)) = z.val
          rw [neg_neg]
          exact nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact orientablePairedNativeFoldMap_lower_coordinates p n t0 j q ht
      obtain ⟨other, hother⟩ := orientablePairedRawSheet_all_preimages p n t0 j 1 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
  · rintro ⟨side, q, ht, rfl⟩
    fin_cases side
    · have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ orientablePairedNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, orientablePairedNativeFoldMap_upper_coordinates p n t0 j q ht⟩
    · have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ orientablePairedNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, orientablePairedNativeFoldMap_lower_coordinates p n t0 j q ht⟩



theorem orientablePairedRawPatch_isOpen {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) :
    IsOpen (orientablePairedRawPatch p n t0 j) := by
  have he : orientablePairedRawPatch p n t0 j =
      (Quot.mk (OrientableRel p n)) ⁻¹' (orientablePairedNativeChart p n t0 e j).source := by
    ext x
    exact (orientablePairedNativeChart_source_preimage p n t0 e j x).symm
  rw [he]
  exact (orientablePairedNativeChart p n t0 e j).open_source.preimage continuous_quot_mk



/-! All literal NonOrientable paired a/b/c interior parameters. Actual closed
slot/clock equations and whole raw fibres supply every geometry premise. -/

def nonOrientablePairSlope (p n : ℕ) : NonOrientablePairIndex p n → Fin 2 → ℝ
  | .inl _, _ => 1
  | .inr _, side => if side.val = 0 then -1 else 1

theorem nonOrientablePairClock_affine (p n : ℕ) (j : NonOrientablePairIndex p n) (side : Fin 2) (a b : ℝ) :
    nonOrientablePairClock p n j side (a + b) = nonOrientablePairClock p n j side a + nonOrientablePairSlope p n j side * b := by
  rcases j with i | i <;> fin_cases side <;>
    simp [nonOrientablePairClock, nonOrientablePairSlope]
  all_goals ring

def nonOrientablePairedEdgeCenter (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2) : Circle :=
  Real.fourierChar (((nonOrientablePairSlot p n j side : ℝ) + nonOrientablePairClock p n j side t0) / (2 * p + 3 * n))

def nonOrientablePairedRawSheet (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) : Complex.ClosedUnitDisc :=
  rawDiscRotation (nonOrientablePairedEdgeCenter p n t0 j side) (rawDiscLogInverse (nonOrientablePairSlope p n j side * q.1, q.2))

theorem nonOrientablePairedRawSheet_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2) :
    Continuous (nonOrientablePairedRawSheet p n t0 j side) := by
  unfold nonOrientablePairedRawSheet
  exact (rawDiscRotation _).continuous.comp (rawDiscLogInverse_continuous.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd))

theorem nonOrientablePairedRawSheet_norm (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    ‖(nonOrientablePairedRawSheet p n t0 j side q).val‖ = Real.exp (-q.2.val) := by
  change ‖(nonOrientablePairedEdgeCenter p n t0 j side : ℂ) *
    Complex.exp (-(q.2.val : ℂ) + ((nonOrientablePairSlope p n j side * q.1 : ℝ) : ℂ) * Complex.I)‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp]
  simp



def nonOrientablePairedHalfWidth (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : ℝ :=
  Real.pi / (2 * (2 * p + 3 * n)) * min t0.val (1 - t0.val)

def nonOrientablePairedClock (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  t0.val + (2 * p + 3 * n) * theta / (2 * Real.pi)

theorem nonOrientablePairedHalfWidth_bounds (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    0 < nonOrientablePairedHalfWidth p n t0 ∧ nonOrientablePairedHalfWidth p n t0 < Real.pi := by
  have hs := nonOrientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 2 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hden : 0 < 2 * (2 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hw : 0 < Real.pi / (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := div_pos Real.pi_pos hden
  have hwp : Real.pi / (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) < Real.pi := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [Real.pi_pos]
  have hm : 0 < min t0.val (1 - t0.val) := lt_min t0.property.1 (by linarith [t0.property.2])
  have hm1 : min t0.val (1 - t0.val) ≤ 1 := (min_le_left _ _).trans t0.property.2.le
  exact ⟨mul_pos hw hm, lt_of_le_of_lt (mul_le_of_le_one_right hw.le hm1) hwp⟩

theorem nonOrientablePairedClock_window (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    nonOrientablePairedClock p n t0 theta ∈
        Icc (t0.val - min t0.val (1 - t0.val) / 4) (t0.val + min t0.val (1 - t0.val) / 4) ∧
      nonOrientablePairedClock p n t0 theta ∈ Ioo (0 : ℝ) 1 := by
  let margin := min t0.val (1 - t0.val)
  have hml : margin ≤ t0.val := min_le_left _ _
  have hmr : margin ≤ 1 - t0.val := min_le_right _ _
  have hs := nonOrientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 2 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have hden : 0 < 2 * (2 * (p : ℝ) + 3 * (n : ℝ)) := by positivity
  have hwidth : nonOrientablePairedHalfWidth p n t0 =
      Real.pi * margin / (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := by
    unfold nonOrientablePairedHalfWidth margin
    ring
  have hlo : -(Real.pi * margin) ≤ theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) := by
    apply (div_le_iff₀ hden).mp
    simpa only [hwidth, neg_div] using ht.1
  have hhi : theta * (2 * (2 * (p : ℝ) + 3 * (n : ℝ))) ≤ Real.pi * margin := by
    apply (le_div_iff₀ hden).mp
    simpa only [hwidth] using ht.2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcl : -margin / 4 ≤ (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) := by
    apply (le_div_iff₀ hpi).mpr
    nlinarith
  have hcu : (2 * (p : ℝ) + 3 * (n : ℝ)) * theta / (2 * Real.pi) ≤ margin / 4 := by
    apply (div_le_iff₀ hpi).mpr
    nlinarith
  unfold nonOrientablePairedClock
  change _ ∈ Icc (t0.val - margin / 4) (t0.val + margin / 4) ∧ _ ∈ Ioo (0 : ℝ) 1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [t0.property.1], by linarith [t0.property.2]⟩⟩


theorem nonOrientablePairedRawSheet_zero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2) (theta : ℝ) :
    nonOrientablePairedRawSheet p n t0 j side (theta, ⟨0, by simp⟩) =
      nonOrientablePairPhysicalPoint p n j side (nonOrientablePairedClock p n t0 theta) := by
  have hs := nonOrientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 2 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  rw [nonOrientablePairedRawSheet, nonOrientablePairedEdgeCenter, rawDiscRotation_logInverse_zero_fourier]
  change Complex.ClosedUnitDisc.bdyPtOfReal _ = Complex.ClosedUnitDisc.bdyPtOfReal _
  congr 1
  unfold nonOrientablePairedClock
  rw [nonOrientablePairClock_affine]
  field_simp [hd.ne', Real.pi_ne_zero]
  ring

theorem nonOrientablePairedRawSheet_zero_quot_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 0 (theta, ⟨0, by simp⟩)) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 1 (theta, ⟨0, by simp⟩)) := by
  rw [nonOrientablePairedRawSheet_zero, nonOrientablePairedRawSheet_zero]
  exact nonOrientablePairPhysicalPoint_quot_eq p n j ⟨_, (nonOrientablePairedClock_window p n t0 j ht).2⟩



theorem nonOrientablePairedRawSheet_radial (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) :
    (nonOrientablePairedRawSheet p n t0 j side q).val = (Real.exp (-q.2.val) : ℂ) *
      (nonOrientablePairPhysicalPoint p n j side (nonOrientablePairedClock p n t0 q.1)).val := by
  have hz := congrArg Subtype.val (nonOrientablePairedRawSheet_zero p n t0 j side q.1)
  change (nonOrientablePairedEdgeCenter p n t0 j side : ℂ) * (rawDiscLogInverse (nonOrientablePairSlope p n j side * q.1, q.2)).val = _
  rw [rawDiscLogInverse_radial]
  rw [← hz]
  change (nonOrientablePairedEdgeCenter p n t0 j side : ℂ) *
    ((Real.exp (-q.2.val) : ℂ) * (rawDiscLogInverse (nonOrientablePairSlope p n j side * q.1, ⟨0, by simp⟩)).val) =
      (Real.exp (-q.2.val) : ℂ) *
        ((nonOrientablePairedEdgeCenter p n t0 j side : ℂ) * (rawDiscLogInverse (nonOrientablePairSlope p n j side * q.1, ⟨0, by simp⟩)).val)
  ring

/-- Within the fixed CLOSED angular window the actual raw sheets are each
injective and mutually disjoint, even at height zero. The only later quotient
collision will therefore come from the literal a identification. -/


theorem nonOrientablePairedRawSheet_window_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (h : nonOrientablePairedRawSheet p n t0 j side q = nonOrientablePairedRawSheet p n t0 j other r) :
    side = other ∧ q = r := by
  have hn := congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) h
  simp only [nonOrientablePairedRawSheet_norm] at hn
  have hh : q.2.val = r.2.val := neg_inj.mp (Real.exp_injective hn)
  have hm := congrArg Subtype.val h
  rw [nonOrientablePairedRawSheet_radial, nonOrientablePairedRawSheet_radial, hh] at hm
  have hexp : (Real.exp (-r.2.val) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-r.2.val)
  have hp : nonOrientablePairPhysicalPoint p n j side (nonOrientablePairedClock p n t0 q.1) =
      nonOrientablePairPhysicalPoint p n j other (nonOrientablePairedClock p n t0 r.1) := Subtype.ext (mul_left_cancel₀ hexp hm)
  have hqc := (nonOrientablePairedClock_window p n t0 j hq).2
  have hrc := (nonOrientablePairedClock_window p n t0 j hr).2
  obtain ⟨_, hside, hc⟩ := nonOrientablePairPhysicalPoint_closed_open_hit p n j j side other
    ⟨_, hqc.1.le, hqc.2.le⟩ ⟨_, hrc⟩ hp
  have hs := nonOrientablePairSlot_lt p n j 0
  have hdN : 1 ≤ 2 * p + 3 * n := by omega
  have hd1 : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
  have htheta : q.1 = r.1 := by
    unfold nonOrientablePairedClock at hc
    have hmul := congrArg (fun x : ℝ => x * (2 * Real.pi)) hc
    field_simp [Real.pi_ne_zero] at hmul
    nlinarith
  exact ⟨hside, Prod.ext htheta (Subtype.ext hh)⟩

def nonOrientablePairedClampedTangent (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (theta : ℝ) : ℝ :=
  max (-nonOrientablePairedHalfWidth p n t0) (min (nonOrientablePairedHalfWidth p n t0) theta)



theorem nonOrientablePairedClampedTangent_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) :
    Continuous (nonOrientablePairedClampedTangent p n t0) := by
  unfold nonOrientablePairedClampedTangent
  fun_prop



theorem nonOrientablePairedClampedTangent_mem (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (theta : ℝ) :
    nonOrientablePairedClampedTangent p n t0 theta ∈
      Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) := by
  have hw := (nonOrientablePairedHalfWidth_bounds p n t0 j).1
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩



theorem nonOrientablePairedClampedTangent_eq (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) {theta : ℝ}
    (ht : theta ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    nonOrientablePairedClampedTangent p n t0 theta = theta := by
  unfold nonOrientablePairedClampedTangent
  rw [min_eq_right ht.2, max_eq_right ht.1]



def nonOrientablePairedDoubleRaw (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) : DoubleHalfPlane → Complex.ClosedUnitDisc :=
  Sum.elim (fun q => nonOrientablePairedRawSheet p n t0 j 0 (nonOrientablePairedClampedTangent p n t0 q.1, q.2))
    (fun q => nonOrientablePairedRawSheet p n t0 j 1 (nonOrientablePairedClampedTangent p n t0 q.1, q.2))



theorem nonOrientablePairedDoubleRaw_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Continuous (nonOrientablePairedDoubleRaw p n t0 j) := by
  have hc : Continuous (fun q : ℝ × Ici (0 : ℝ) =>
      (nonOrientablePairedClampedTangent p n t0 q.1, q.2)) :=
    ((nonOrientablePairedClampedTangent_continuous p n t0).comp continuous_fst).prodMk continuous_snd
  exact ((nonOrientablePairedRawSheet_continuous p n t0 j 0).comp hc).sumElim
    ((nonOrientablePairedRawSheet_continuous p n t0 j 1).comp hc)



theorem nonOrientablePairedDoubleRaw_quot_respects (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (a b : DoubleHalfPlane) (h : doubleHalfPlaneRel a b) :
    Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j a) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j b) := by
  cases h with
  | seam theta =>
    exact nonOrientablePairedRawSheet_zero_quot_eq p n t0 j
      (nonOrientablePairedClampedTangent_mem p n t0 j theta)

/-- An actual continuous descent to the literal quotient. Clamping is used
only to extend the tangent globally; it is identically the actual tangent
on the closed local window, and no global injectivity is claimed. -/


def nonOrientablePairedQuotientProjection (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Quot doubleHalfPlaneRel → Quot (NonOrientableRel p n) :=
  Quot.lift (fun z => Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j z))
    (nonOrientablePairedDoubleRaw_quot_respects p n t0 j)



theorem nonOrientablePairedQuotientProjection_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Continuous (nonOrientablePairedQuotientProjection p n t0 j) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (nonOrientablePairedDoubleRaw_continuous p n t0 j))



def nonOrientablePairedFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) : (ℝ × ℝ) → Quot (NonOrientableRel p n) :=
  nonOrientablePairedQuotientProjection p n t0 j ∘ doubleHalfPlaneHomeomorph.symm



theorem nonOrientablePairedFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Continuous (nonOrientablePairedFoldMap p n t0 j) :=
  (nonOrientablePairedQuotientProjection_continuous p n t0 j).comp doubleHalfPlaneHomeomorph.symm.continuous



theorem nonOrientablePairedFoldMap_upper (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientablePairedFoldMap p n t0 j (q.1, q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientablePairedRawSheet p n t0 j 0 (nonOrientablePairedClampedTangent p n t0 q.1, q.2)) := by
  change nonOrientablePairedQuotientProjection p n t0 j
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inl q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl



theorem nonOrientablePairedFoldMap_lower (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (q : ℝ × Ici (0 : ℝ)) :
    nonOrientablePairedFoldMap p n t0 j (q.1, -q.2.val) =
      Quot.mk (NonOrientableRel p n)
        (nonOrientablePairedRawSheet p n t0 j 1 (nonOrientablePairedClampedTangent p n t0 q.1, q.2)) := by
  change nonOrientablePairedQuotientProjection p n t0 j
    (doubleHalfPlaneHomeomorph.symm (doubleHalfPlaneHomeomorph
      (Quot.mk doubleHalfPlaneRel (Sum.inr q)))) = _
  rw [doubleHalfPlaneHomeomorph.symm_apply_apply]
  rfl

/-- Actual quotient kernel on the closed angular window. Positive-height
points are free; height-zero points have exactly the two literal a lifts. -/


theorem nonOrientablePairedRawSheet_quot_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (side other : Fin 2) (q r : ℝ × Ici (0 : ℝ))
    (hq : q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (hr : r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j side q) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j other r)) :
    q.1 = r.1 ∧ q.2.val = r.2.val ∧ (q.2.val = 0 ∨ side = other) := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientablePairedClock_window p n t0 j hq).2
    have hqbase : Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientablePairPhysicalPoint p n j 0 (nonOrientablePairedClock p n t0 q.1)) := by
      calc
        _ = Quot.mk (NonOrientableRel p n)
            (nonOrientablePairPhysicalPoint p n j side (nonOrientablePairedClock p n t0 q.1)) := by
          congr 1
          rw [hqe, nonOrientablePairedRawSheet_zero]
        _ = _ := by
          fin_cases side
          · rfl
          · exact (nonOrientablePairPhysicalPoint_quot_eq p n j ⟨_, hqc⟩).symm
    have ho := (nonOrientablePairPhysicalPoint_quot_fibre p n j ⟨_, hqc⟩
      (nonOrientablePairedRawSheet p n t0 j other r)).mp (h.symm.trans hqbase)
    rcases ho with ho | ho
    · have hz := ho.trans (nonOrientablePairedRawSheet_zero p n t0 j 0 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientablePairedRawSheet_window_injective p n t0 j other 0 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
    · have hz := ho.trans (nonOrientablePairedRawSheet_zero p n t0 j 1 q.1).symm
      obtain ⟨_, hre⟩ := nonOrientablePairedRawSheet_window_injective p n t0 j other 1 r
        (q.1, ⟨0, by simp⟩) hr hq hz
      rw [hre]
      exact ⟨rfl, hq0, Or.inl hq0⟩
  · have hqpos : 0 < q.2.val := lt_of_le_of_ne (mem_Ici.mp q.2.property) (Ne.symm hq0)
    have hqin : nonOrientablePairedRawSheet p n t0 j side q ∈ actualDiscInterior := by
      change ‖(nonOrientablePairedRawSheet p n t0 j side q).val‖ < 1
      rw [nonOrientablePairedRawSheet_norm]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have he := eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inl hqin)
    obtain ⟨hs, hqr⟩ := nonOrientablePairedRawSheet_window_injective p n t0 j side other q r hq hr he
    exact ⟨congrArg (fun z : ℝ × Ici (0 : ℝ) => z.1) hqr,
      congrArg (fun z : ℝ × Ici (0 : ℝ) => z.2.val) hqr, Or.inr hs⟩



theorem nonOrientablePairedFoldMap_fold (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (a : DoubleHalfPlane) :
    nonOrientablePairedFoldMap p n t0 j (doubleHalfPlaneFold a) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j a) := by
  cases a with
  | inl q => exact nonOrientablePairedFoldMap_upper p n t0 j q
  | inr q => exact nonOrientablePairedFoldMap_lower p n t0 j q



theorem nonOrientablePairedDoubleRaw_kernel (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (a b : DoubleHalfPlane)
    (ha : (doubleHalfPlaneFold a).1 ∈
      Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (hb : (doubleHalfPlaneFold b).1 ∈
      Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (h : Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j a) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedDoubleRaw p n t0 j b)) :
    doubleHalfPlaneFold a = doubleHalfPlaneFold b := by
  cases a with
  | inl q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at hb
      simp only [nonOrientablePairedDoubleRaw, Sum.elim_inl,
        nonOrientablePairedClampedTangent_eq p n t0 ha, nonOrientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientablePairedRawSheet_quot_kernel p n t0 j 0 0 q r ha hb h
      exact Prod.ext ht hh
    | inr r =>
      change q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at hb
      simp only [nonOrientablePairedDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientablePairedClampedTangent_eq p n t0 ha, nonOrientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientablePairedRawSheet_quot_kernel p n t0 j 0 1 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, q.2.val) = (r.1, -r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
  | inr q =>
    cases b with
    | inl r =>
      change q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at hb
      simp only [nonOrientablePairedDoubleRaw, Sum.elim_inl, Sum.elim_inr,
        nonOrientablePairedClampedTangent_eq p n t0 ha, nonOrientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, hz⟩ := nonOrientablePairedRawSheet_quot_kernel p n t0 j 1 0 q r ha hb h
      have hq0 := hz.resolve_right (by decide)
      change (q.1, -q.2.val) = (r.1, r.2.val)
      apply Prod.ext
      · exact ht
      · linarith
    | inr r =>
      change q.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at ha
      change r.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) at hb
      simp only [nonOrientablePairedDoubleRaw, Sum.elim_inr,
        nonOrientablePairedClampedTangent_eq p n t0 ha, nonOrientablePairedClampedTangent_eq p n t0 hb] at h
      obtain ⟨ht, hh, _⟩ := nonOrientablePairedRawSheet_quot_kernel p n t0 j 1 1 q r ha hb h
      exact Prod.ext ht (congrArg Neg.neg hh)

/-- Only the actual CLOSED local strip is claimed injective. Clipping away
from this strip is a continuous extension and is not a global inverse. -/


theorem nonOrientablePairedFoldMap_injOn_closedStrip (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Set.InjOn (nonOrientablePairedFoldMap p n t0 j)
      {z | z.1 ∈ Icc (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)} := by
  intro v hv w hw h
  obtain ⟨a, rfl⟩ := doubleHalfPlaneFold_surjective v
  obtain ⟨b, rfl⟩ := doubleHalfPlaneFold_surjective w
  rw [nonOrientablePairedFoldMap_fold, nonOrientablePairedFoldMap_fold] at h
  exact nonOrientablePairedDoubleRaw_kernel p n t0 j a b hv hw h

/-- A continuous injection of an actual open native Plane set into the
ORIGINAL native surface is an open embedding. Openness on every open subset
is derived from the frozen Brouwer public API, not supplied as an inverse
or chart certificate. No smoothness of a whole classification e is assumed. -/


def nonOrientablePairedNativeDomain (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : Set SurfaceLocalGeometry.Plane :=
  {z | (nativeFoldCoordinateHomeomorph.symm z).1 ∈
    Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)}



theorem nonOrientablePairedNativeDomain_isOpen (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) : IsOpen (nonOrientablePairedNativeDomain p n t0) :=
  isOpen_Ioo.preimage (continuous_fst.comp nativeFoldCoordinateHomeomorph.symm.continuous)



def nonOrientablePairedNativeDomainZero (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) : nonOrientablePairedNativeDomain p n t0 :=
  ⟨nativeFoldCoordinateHomeomorph (0, 0), by
    have hw := (nonOrientablePairedHalfWidth_bounds p n t0 j).1
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (0, 0))).1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)
    rw [nativeFoldCoordinateHomeomorph.symm_apply_apply]
    exact ⟨neg_lt_zero.mpr hw, hw⟩⟩



def nonOrientablePairedNativeFoldMap (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    SurfaceLocalGeometry.Plane → Quot (NonOrientableRel p n) :=
  nonOrientablePairedFoldMap p n t0 j ∘ nativeFoldCoordinateHomeomorph.symm



theorem nonOrientablePairedNativeFoldMap_continuous (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Continuous (nonOrientablePairedNativeFoldMap p n t0 j) :=
  (nonOrientablePairedFoldMap_continuous p n t0 j).comp nativeFoldCoordinateHomeomorph.symm.continuous



theorem nonOrientablePairedNativeFoldMap_injOn (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Set.InjOn (nonOrientablePairedNativeFoldMap p n t0 j) (nonOrientablePairedNativeDomain p n t0) := by
  intro z hz w hw h
  apply nativeFoldCoordinateHomeomorph.symm.injective
  exact nonOrientablePairedFoldMap_injOn_closedStrip p n t0 j ⟨hz.1.le, hz.2.le⟩
    ⟨hw.1.le, hw.2.le⟩ h



theorem nonOrientablePairedNativeFoldMap_restrict_injective (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    Function.Injective (fun z : nonOrientablePairedNativeDomain p n t0 => nonOrientablePairedNativeFoldMap p n t0 j z.val) := by
  intro z w h
  apply Subtype.ext
  exact nonOrientablePairedNativeFoldMap_injOn p n t0 j z.property w.property h

/-- The actual native original carrier supplies Brouwer charted-space data.
The literal model map and its injectivity were already constructed above. -/


theorem nonOrientablePairedNativeFoldMap_isOpenEmbedding {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    Topology.IsOpenEmbedding (fun z : nonOrientablePairedNativeDomain p n t0 =>
      nonOrientablePairedNativeFoldMap p n t0 j z.val) := by
  have hf : Continuous (fun z : nonOrientablePairedNativeDomain p n t0 =>
      e.symm (nonOrientablePairedNativeFoldMap p n t0 j z.val)) :=
    e.symm.continuous.comp ((nonOrientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)
  have hi := e.symm.injective.comp (nonOrientablePairedNativeFoldMap_restrict_injective p n t0 j)
  have h := nativePlaneContinuousInjection_isOpenEmbedding (nonOrientablePairedNativeDomain_isOpen p n t0) _ hf hi
  simpa only [Function.comp_def, e.apply_symm_apply] using e.isOpenEmbedding.comp h

/-- GENUINE actual quotient chart at the middle of the same-direction a pair.
Its source, inverse and continuity are generated by the proved local map;
no desired chart, inverse or orientation certificate is an input. -/


def nonOrientablePairedNativeChart {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    OpenPartialHomeomorph (Quot (NonOrientableRel p n)) SurfaceLocalGeometry.Plane := by
  letI : Nonempty (nonOrientablePairedNativeDomain p n t0) := ⟨nonOrientablePairedNativeDomainZero p n t0 j⟩
  let f := (nonOrientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph (fun z : nonOrientablePairedNativeDomain p n t0 => nonOrientablePairedNativeFoldMap p n t0 j z.val)
  let j := (nonOrientablePairedNativeDomain_isOpen p n t0).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : nonOrientablePairedNativeDomain p n t0 => z.val)
  exact f.symm.trans j



theorem nonOrientablePairedNativeChart_source {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    (nonOrientablePairedNativeChart p n t0 e j).source =
      range (fun z : nonOrientablePairedNativeDomain p n t0 => nonOrientablePairedNativeFoldMap p n t0 j z.val) := by
  simp only [nonOrientablePairedNativeChart, mfld_simps, preimage_univ, inter_univ]



theorem nonOrientablePairedNativeChart_target {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    (nonOrientablePairedNativeChart p n t0 e j).target = nonOrientablePairedNativeDomain p n t0 := by
  simp only [nonOrientablePairedNativeChart, mfld_simps, preimage_univ, Subtype.range_coe_subtype]
  rfl



theorem nonOrientablePairedNativeChart_spec {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (z : nonOrientablePairedNativeDomain p n t0) :
    nonOrientablePairedNativeFoldMap p n t0 j z.val ∈ (nonOrientablePairedNativeChart p n t0 e j).source ∧
      nonOrientablePairedNativeChart p n t0 e j (nonOrientablePairedNativeFoldMap p n t0 j z.val) = z.val := by
  constructor
  · rw [nonOrientablePairedNativeChart_source]
    exact ⟨z, rfl⟩
  · let : Nonempty (nonOrientablePairedNativeDomain p n t0) := ⟨nonOrientablePairedNativeDomainZero p n t0 j⟩
    let f := (nonOrientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph (fun z : nonOrientablePairedNativeDomain p n t0 => nonOrientablePairedNativeFoldMap p n t0 j z.val)
    have hf : f.symm (nonOrientablePairedNativeFoldMap p n t0 j z.val) = z :=
      (nonOrientablePairedNativeFoldMap_isOpenEmbedding p n t0 e j).toOpenPartialHomeomorph_left_inv _
    change (f.symm (nonOrientablePairedNativeFoldMap p n t0 j z.val)).val = _
    rw [hf]



theorem nonOrientablePairedNativeChart_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (z : nonOrientablePairedNativeDomain p n t0) :
    (nonOrientablePairedNativeChart p n t0 e j).symm z.val = nonOrientablePairedNativeFoldMap p n t0 j z.val := by
  have h := nonOrientablePairedNativeChart_spec p n t0 e j z
  calc
    (nonOrientablePairedNativeChart p n t0 e j).symm z.val =
        (nonOrientablePairedNativeChart p n t0 e j).symm
          (nonOrientablePairedNativeChart p n t0 e j (nonOrientablePairedNativeFoldMap p n t0 j z.val)) := congrArg _ h.2.symm
    _ = nonOrientablePairedNativeFoldMap p n t0 j z.val := (nonOrientablePairedNativeChart p n t0 e j).left_inv h.1




theorem nonOrientablePairedNativeDomain_connected (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) :
    IsConnected (nonOrientablePairedNativeDomain p n t0) := by
  have hw := (nonOrientablePairedHalfWidth_bounds p n t0 j).1
  have hr : IsConnected (Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioo (by linarith)).prod isConnected_univ
  have he : nonOrientablePairedNativeDomain p n t0 = nativeFoldCoordinateHomeomorph ''
      (Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨nativeFoldCoordinateHomeomorph.symm z, ⟨hz, mem_univ _⟩,
        nativeFoldCoordinateHomeomorph.apply_symm_apply z⟩
    · rintro ⟨q, hq, rfl⟩
      change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph q)).1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)
      simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using hq.1
  rw [he]
  exact hr.image _ nativeFoldCoordinateHomeomorph.continuous.continuousOn



theorem nonOrientablePairedNativeChart_source_connected {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    IsConnected (nonOrientablePairedNativeChart p n t0 e j).source := by
  rw [nonOrientablePairedNativeChart_source]
  let : ConnectedSpace (nonOrientablePairedNativeDomain p n t0) :=
    isConnected_iff_connectedSpace.mp (nonOrientablePairedNativeDomain_connected p n t0 j)
  exact isConnected_range ((nonOrientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)



theorem nonOrientablePairedNativeChart_upper_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    (nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 0 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientablePairedNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientablePairedNativeChart_inverse p n t0 e j ⟨_, hz⟩
  simpa only [nonOrientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientablePairedFoldMap_upper,
    nonOrientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h



theorem nonOrientablePairedNativeChart_lower_inverse {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    (nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 1 q) := by
  have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientablePairedNativeDomain p n t0 := by
    change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
    simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
  have h := nonOrientablePairedNativeChart_inverse p n t0 e j ⟨_, hz⟩
  simpa only [nonOrientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientablePairedFoldMap_lower,
    nonOrientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta] using h



theorem nonOrientablePairedRawSheet_mem_discInterior (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (q : ℝ × Ici (0 : ℝ)) (hh : 0 < q.2.val) :
    nonOrientablePairedRawSheet p n t0 j side q ∈ actualDiscInterior := by
  change ‖(nonOrientablePairedRawSheet p n t0 j side q).val‖ < 1
  rw [nonOrientablePairedRawSheet_norm]
  exact (Real.exp_lt_one_iff).mpr (by linarith)

/-- Actual upper overlap, including its genuine source guard, not a formula
outside an OpenPartialHomeomorph domain. Native signed normal is positive. -/


theorem nonOrientablePairedNativeChart_upper_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientablePairedEdgeCenter p n t0 j 0 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + ((nonOrientablePairSlope p n j 0 * q.1 : ℝ) : ℂ) * Complex.I)) := by
  rw [nonOrientablePairedNativeChart_upper_inverse p n t0 e j q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientablePairedRawSheet_mem_discInterior p n t0 j 0 q hh⟩

/-- Actual lower overlap. Native signed normal=-height, so the exponential
normal coefficient is +1 when written in native Plane coordinates. -/


theorem nonOrientablePairedNativeChart_lower_overlap {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) (hh : 0 < q.2.val) :
    (nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) ∈
        (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n
        ((nonOrientablePairedNativeChart p n t0 e j).symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))) =
        complexModelPlaneHomeomorph ((nonOrientablePairedEdgeCenter p n t0 j 1 : ℂ) *
          Complex.exp (-(q.2.val : ℂ) + ((nonOrientablePairSlope p n j 1 * q.1 : ℝ) : ℂ) * Complex.I)) := by
  rw [nonOrientablePairedNativeChart_lower_inverse p n t0 e j q ht]
  exact actualInteriorNativeChart_spec _ (nonOrientableRel_outside_discInterior p n)
    ⟨_, nonOrientablePairedRawSheet_mem_discInterior p n t0 j 1 q hh⟩





theorem nonOrientablePairedNativeChart_upper_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) (hh : 0 < z 0) :
    (nonOrientablePairedNativeChart p n t0 e j).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientablePairedNativeChart p n t0 e j).symm z) =
        complexModelPlaneHomeomorph ((nonOrientablePairedEdgeCenter p n t0 j 0 : ℂ) *
          Complex.exp (-(z 0 : ℂ) + ((nonOrientablePairSlope p n j 0 * z 1 : ℝ) : ℂ) * Complex.I)) := by
  simpa only [nativeFoldCoordinateHomeomorph_from_coordinates] using
    nonOrientablePairedNativeChart_upper_overlap p n t0 e j (z 1, ⟨z 0, hh.le⟩) ht hh

/-- The actual lower transition has exponential coefficient +native normal.
This is a whole open-region equality with its source guard. -/


theorem nonOrientablePairedNativeChart_lower_overlap_native {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (z : SurfaceLocalGeometry.Plane)
    (ht : z 1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) (hh : z 0 < 0) :
    (nonOrientablePairedNativeChart p n t0 e j).symm z ∈ (nonOrientableInteriorNativeChart p n).source ∧
      nonOrientableInteriorNativeChart p n ((nonOrientablePairedNativeChart p n t0 e j).symm z) =
        complexModelPlaneHomeomorph ((nonOrientablePairedEdgeCenter p n t0 j 1 : ℂ) *
          Complex.exp ((z 0 : ℂ) + ((nonOrientablePairSlope p n j 1 * z 1 : ℝ) : ℂ) * Complex.I)) := by
  have hneg : 0 < -z 0 := by linarith
  simpa only [neg_neg, nativeFoldCoordinateHomeomorph_from_coordinates, Complex.ofReal_neg] using
    nonOrientablePairedNativeChart_lower_overlap p n t0 e j (z 1, ⟨-z 0, hneg.le⟩) ht hneg



/-- Every raw representative of a point in the actual a-sheet lies on one
of the SAME two angular sheets. This quantifies over the WHOLE closed disk. -/


theorem nonOrientablePairedRawSheet_all_preimages (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (side : Fin 2) (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0))
    (x : Complex.ClosedUnitDisc)
    (h : Quot.mk (NonOrientableRel p n) x =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j side q)) :
    ∃ other : Fin 2, x = nonOrientablePairedRawSheet p n t0 j other q := by
  by_cases hq0 : q.2.val = 0
  · have hqe : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq0)
    have hqc := (nonOrientablePairedClock_window p n t0 j ⟨ht.1.le, ht.2.le⟩).2
    have hbase : Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j side q) =
        Quot.mk (NonOrientableRel p n)
          (nonOrientablePairPhysicalPoint p n j 0 (nonOrientablePairedClock p n t0 q.1)) := by
      rw [hqe, nonOrientablePairedRawSheet_zero]
      fin_cases side
      · rfl
      · exact (nonOrientablePairPhysicalPoint_quot_eq p n j ⟨_, hqc⟩).symm
    have ho := (nonOrientablePairPhysicalPoint_quot_fibre p n j ⟨_, hqc⟩ x).mp (h.trans hbase)
    rcases ho with ho | ho
    · exact ⟨0, by rw [hqe, nonOrientablePairedRawSheet_zero]; exact ho⟩
    · exact ⟨1, by rw [hqe, nonOrientablePairedRawSheet_zero]; exact ho⟩
  · have hpos : 0 < q.2.val := lt_of_le_of_ne q.2.property (Ne.symm hq0)
    have hi := nonOrientablePairedRawSheet_mem_discInterior p n t0 j side q hpos
    exact ⟨side, eqvGen_eq_of_freePart (NonOrientableRel p n) actualDiscInterior
      (nonOrientableRel_outside_discInterior p n) (Quot.eqvGen_exact h) (Or.inr hi)⟩



def nonOrientablePairedRawPatch (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n) : Set Complex.ClosedUnitDisc :=
  {x | ∃ side : Fin 2, ∃ q : ℝ × Ici (0 : ℝ),
    q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) ∧
      x = nonOrientablePairedRawSheet p n t0 j side q}



theorem nonOrientablePairedNativeFoldMap_upper_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    nonOrientablePairedNativeFoldMap p n t0 j (nativeFoldCoordinateHomeomorph (q.1, q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 0 q) := by
  simp only [nonOrientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientablePairedFoldMap_upper,
    nonOrientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]



theorem nonOrientablePairedNativeFoldMap_lower_coordinates (p n : ℕ) (t0 : Ioo (0 : ℝ) 1) (j : NonOrientablePairIndex p n)
    (q : ℝ × Ici (0 : ℝ))
    (ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0)) :
    nonOrientablePairedNativeFoldMap p n t0 j (nativeFoldCoordinateHomeomorph (q.1, -q.2.val)) =
      Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 1 q) := by
  simp only [nonOrientablePairedNativeFoldMap, Function.comp_apply,
    nativeFoldCoordinateHomeomorph.symm_apply_apply, nonOrientablePairedFoldMap_lower,
    nonOrientablePairedClampedTangent_eq p n t0 ⟨ht.1.le, ht.2.le⟩, Prod.mk.eta]

/-- The chart is a literal saturated two-sheet quotient patch. No unwanted
raw point from any closed paired/unpaired edge or any vertex is admitted. -/


theorem nonOrientablePairedNativeChart_source_preimage {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (x : Complex.ClosedUnitDisc) :
    Quot.mk (NonOrientableRel p n) x ∈ (nonOrientablePairedNativeChart p n t0 e j).source ↔
      x ∈ nonOrientablePairedRawPatch p n t0 j := by
  rw [nonOrientablePairedNativeChart_source]
  constructor
  · rintro ⟨z, hz⟩
    let v := nativeFoldCoordinateHomeomorph.symm z.val
    have ht : v.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) := z.property
    by_cases hv : 0 ≤ v.2
    · let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨v.2, hv⟩)
      have he : nonOrientablePairedNativeFoldMap p n t0 j z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 0 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, q.2.val) = z.val :=
          nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientablePairedNativeFoldMap_upper_coordinates p n t0 j q ht
      obtain ⟨other, hother⟩ := nonOrientablePairedRawSheet_all_preimages p n t0 j 0 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
    · have hvn : 0 ≤ -v.2 := by linarith
      let q : ℝ × Ici (0 : ℝ) := (v.1, ⟨-v.2, hvn⟩)
      have he : nonOrientablePairedNativeFoldMap p n t0 j z.val =
          Quot.mk (NonOrientableRel p n) (nonOrientablePairedRawSheet p n t0 j 1 q) := by
        have hm : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) = z.val := by
          change nativeFoldCoordinateHomeomorph (v.1, -(-v.2)) = z.val
          rw [neg_neg]
          exact nativeFoldCoordinateHomeomorph.apply_symm_apply z.val
        rw [← hm]
        exact nonOrientablePairedNativeFoldMap_lower_coordinates p n t0 j q ht
      obtain ⟨other, hother⟩ := nonOrientablePairedRawSheet_all_preimages p n t0 j 1 q ht x (hz.symm.trans he)
      exact ⟨other, q, ht, hother⟩
  · rintro ⟨side, q, ht, rfl⟩
    fin_cases side
    · have hz : nativeFoldCoordinateHomeomorph (q.1, q.2.val) ∈ nonOrientablePairedNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientablePairedNativeFoldMap_upper_coordinates p n t0 j q ht⟩
    · have hz : nativeFoldCoordinateHomeomorph (q.1, -q.2.val) ∈ nonOrientablePairedNativeDomain p n t0 := by
        change (nativeFoldCoordinateHomeomorph.symm (nativeFoldCoordinateHomeomorph (q.1, -q.2.val))).1 ∈ Ioo _ _
        simpa only [nativeFoldCoordinateHomeomorph.symm_apply_apply] using ht
      exact ⟨⟨_, hz⟩, nonOrientablePairedNativeFoldMap_lower_coordinates p n t0 j q ht⟩



theorem nonOrientablePairedRawPatch_isOpen {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ) (t0 : Ioo (0 : ℝ) 1)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) :
    IsOpen (nonOrientablePairedRawPatch p n t0 j) := by
  have he : nonOrientablePairedRawPatch p n t0 j =
      (Quot.mk (NonOrientableRel p n)) ⁻¹' (nonOrientablePairedNativeChart p n t0 e j).source := by
    ext x
    exact (nonOrientablePairedNativeChart_source_preimage p n t0 e j x).symm
  rw [he]
  exact (nonOrientablePairedNativeChart p n t0 e j).open_source.preimage continuous_quot_mk





/-- Every paired ordinary point is an ORIGINAL native interior point. The
raw domain, chart and inverse were generated above from the actual quotient. -/
theorem orientable_open_pair_isInteriorPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (OrientableRel p n)) (j : OrientablePairIndex p n) (side : Fin 2)
    (t0 : Ioo (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
      (e.symm (Quot.mk (OrientableRel p n) (orientablePairPhysicalPoint p n j side t0))) := by
  let q : ℝ × Ici (0 : ℝ) := (0, ⟨0, by simp⟩)
  have hw := (orientablePairedHalfWidth_bounds p n t0 j).1
  have ht : q.1 ∈ Ioo (-orientablePairedHalfWidth p n t0) (orientablePairedHalfWidth p n t0) :=
    ⟨neg_lt_zero.mpr hw, hw⟩
  have hsheet : orientablePairedRawSheet p n t0 j side q = orientablePairPhysicalPoint p n j side t0 := by
    rw [orientablePairedRawSheet_zero]
    simp only [orientablePairedClock, mul_zero, zero_div, add_zero]
  have hx : orientablePairPhysicalPoint p n j side t0 ∈ orientablePairedRawPatch p n t0 j :=
    ⟨side, q, ht, hsheet.symm⟩
  have hs := (orientablePairedNativeChart_source_preimage p n t0 e j _).mpr hx
  rw [orientablePairedNativeChart_source] at hs
  obtain ⟨z, hz⟩ := hs
  let f : orientablePairedNativeDomain p n t0 → S :=
    fun w => e.symm (orientablePairedNativeFoldMap p n t0 j w.val)
  have hf : Continuous f := e.symm.continuous.comp
    ((orientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)
  have hi : Function.Injective f := e.symm.injective.comp
    (orientablePairedNativeFoldMap_restrict_injective p n t0 j)
  have h := openEuclideanEmbedding_isInteriorPoint SurfaceLocalGeometry.boundaryModel
    (orientablePairedNativeDomain_isOpen p n t0) f hf hi z
  change SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
    (e.symm (orientablePairedNativeFoldMap p n t0 j z.val)) at h
  change orientablePairedNativeFoldMap p n t0 j z.val = _ at hz
  rwa [hz] at h


/-- Every paired ordinary point is an ORIGINAL native interior point. The
raw domain, chart and inverse were generated above from the actual quotient. -/
theorem nonOrientable_open_pair_isInteriorPoint {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S] (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (t0 : Ioo (0 : ℝ) 1) :
    SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
      (e.symm (Quot.mk (NonOrientableRel p n) (nonOrientablePairPhysicalPoint p n j side t0))) := by
  let q : ℝ × Ici (0 : ℝ) := (0, ⟨0, by simp⟩)
  have hw := (nonOrientablePairedHalfWidth_bounds p n t0 j).1
  have ht : q.1 ∈ Ioo (-nonOrientablePairedHalfWidth p n t0) (nonOrientablePairedHalfWidth p n t0) :=
    ⟨neg_lt_zero.mpr hw, hw⟩
  have hsheet : nonOrientablePairedRawSheet p n t0 j side q = nonOrientablePairPhysicalPoint p n j side t0 := by
    rw [nonOrientablePairedRawSheet_zero]
    simp only [nonOrientablePairedClock, mul_zero, zero_div, add_zero]
  have hx : nonOrientablePairPhysicalPoint p n j side t0 ∈ nonOrientablePairedRawPatch p n t0 j :=
    ⟨side, q, ht, hsheet.symm⟩
  have hs := (nonOrientablePairedNativeChart_source_preimage p n t0 e j _).mpr hx
  rw [nonOrientablePairedNativeChart_source] at hs
  obtain ⟨z, hz⟩ := hs
  let f : nonOrientablePairedNativeDomain p n t0 → S :=
    fun w => e.symm (nonOrientablePairedNativeFoldMap p n t0 j w.val)
  have hf : Continuous f := e.symm.continuous.comp
    ((nonOrientablePairedNativeFoldMap_continuous p n t0 j).comp continuous_subtype_val)
  have hi : Function.Injective f := e.symm.injective.comp
    (nonOrientablePairedNativeFoldMap_restrict_injective p n t0 j)
  have h := openEuclideanEmbedding_isInteriorPoint SurfaceLocalGeometry.boundaryModel
    (nonOrientablePairedNativeDomain_isOpen p n t0) f hf hi z
  change SurfaceLocalGeometry.boundaryModel.IsInteriorPoint
    (e.symm (nonOrientablePairedNativeFoldMap p n t0 j z.val)) at h
  change nonOrientablePairedNativeFoldMap p n t0 j z.val = _ at hz
  rwa [hz] at h



def flippedUnitParameter (u : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  ⟨1 - u.val, ⟨by linarith [u.property.2], by linarith [u.property.1]⟩⟩

theorem orientablePairPhysicalPoint_cell_eq (p n : ℕ) (j : OrientablePairIndex p n) (side : Fin 2)
    (k : ℕ) (u t : Ioo (0 : ℝ) 1)
    (hs : orientablePairSlot p n j side = k) (hc : orientablePairClock p n j side t = u.val) :
    scaledBoundaryPoint (4 * p + 3 * n) ((k : ℝ) + u.val) = orientablePairPhysicalPoint p n j side t := by
  unfold orientablePairPhysicalPoint
  rw [hs, hc]

/-- Exact coverage of every OPEN physical unit cell: a paired side or a
literal h side. Only the finite raw vertices are excluded from this lemma. -/
theorem orientable_open_unit_cell_choice (p n : ℕ) (k : Fin (4 * p + 3 * n)) (u : Ioo (0 : ℝ) 1) :
    (∃ j : OrientablePairIndex p n, ∃ side : Fin 2, ∃ t : Ioo (0 : ℝ) 1,
      scaledBoundaryPoint (4 * p + 3 * n) ((k.val : ℝ) + u.val) = orientablePairPhysicalPoint p n j side t) ∨
    (∃ i : Fin n, ∃ t : Ioo (0 : ℝ) 1,
      scaledBoundaryPoint (4 * p + 3 * n) ((k.val : ℝ) + u.val) = literalBoundaryPoint (4 * p + 3 * n) i.val t) := by
  by_cases hh : k.val < 4 * p
  · let i : Fin p := ⟨k.val / 4, by omega⟩
    have hm : k.val % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : k.val % 4
    · left
      refine ⟨Sum.inl (Sum.inl i), 0, u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i]
        omega
      · simp [orientablePairClock]
    · left
      refine ⟨Sum.inl (Sum.inr i), 0, u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i]
        omega
      · simp [orientablePairClock]
    · left
      refine ⟨Sum.inl (Sum.inl i), 1, flippedUnitParameter u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i]
        omega
      · simp [orientablePairClock, flippedUnitParameter]
    · left
      refine ⟨Sum.inl (Sum.inr i), 1, flippedUnitParameter u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i]
        omega
      · simp [orientablePairClock, flippedUnitParameter]
  · let q : ℕ := 4 * p + 3 * n - k.val - 1
    have hq : q < 3 * n := by dsimp [q]; omega
    let i : Fin n := ⟨q / 3, by omega⟩
    have hm : q % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : q % 3
    · left
      refine ⟨Sum.inr i, 0, flippedUnitParameter u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i, q] at *
        omega
      · simp [orientablePairClock, flippedUnitParameter]
    · right
      refine ⟨i, flippedUnitParameter u, ?_⟩
      have hk : k.val = 4 * p + 3 * n - (3 * i.val + 2) := by dsimp [i, q] at *; omega
      have hn : 3 * i.val + 2 ≤ 4 * p + 3 * n := by dsimp [i, q] at *; omega
      have hdN : 1 ≤ 4 * p + 3 * n := by omega
      have hd1 : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
      have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by linarith
      rw [hk]
      unfold literalBoundaryPoint flippedUnitParameter
      rw [Nat.cast_sub hn]
      push_cast
      calc
        _ = scaledBoundaryPoint (4 * p + 3 * n) (-(3 * (i.val : ℝ) + 1 + (1 - u.val)) + (4 * p + 3 * n)) := by congr 1; ring
        _ = _ := scaledBoundaryPoint_add_period hd _
    · left
      refine ⟨Sum.inr i, 1, u, ?_⟩
      apply orientablePairPhysicalPoint_cell_eq
      · simp only [orientablePairSlot]
        dsimp [i, q] at *
        omega
      · simp [orientablePairClock]

theorem nonOrientablePairPhysicalPoint_cell_eq (p n : ℕ) (j : NonOrientablePairIndex p n) (side : Fin 2)
    (k : ℕ) (u t : Ioo (0 : ℝ) 1)
    (hs : nonOrientablePairSlot p n j side = k) (hc : nonOrientablePairClock p n j side t = u.val) :
    scaledBoundaryPoint (2 * p + 3 * n) ((k : ℝ) + u.val) = nonOrientablePairPhysicalPoint p n j side t := by
  unfold nonOrientablePairPhysicalPoint
  rw [hs, hc]

/-- Exact coverage of every OPEN physical unit cell: a paired side or a
literal h side. Only the finite raw vertices are excluded from this lemma. -/
theorem nonOrientable_open_unit_cell_choice (p n : ℕ) (k : Fin (2 * p + 3 * n)) (u : Ioo (0 : ℝ) 1) :
    (∃ j : NonOrientablePairIndex p n, ∃ side : Fin 2, ∃ t : Ioo (0 : ℝ) 1,
      scaledBoundaryPoint (2 * p + 3 * n) ((k.val : ℝ) + u.val) = nonOrientablePairPhysicalPoint p n j side t) ∨
    (∃ i : Fin n, ∃ t : Ioo (0 : ℝ) 1,
      scaledBoundaryPoint (2 * p + 3 * n) ((k.val : ℝ) + u.val) = literalBoundaryPoint (2 * p + 3 * n) i.val t) := by
  by_cases hh : k.val < 2 * p
  · let i : Fin p := ⟨k.val / 2, by omega⟩
    have hm : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases h : k.val % 2
    · left
      refine ⟨Sum.inl i, 0, u, ?_⟩
      apply nonOrientablePairPhysicalPoint_cell_eq
      · simp only [nonOrientablePairSlot]
        dsimp [i]
        omega
      · simp [nonOrientablePairClock]
    · left
      refine ⟨Sum.inl i, 1, u, ?_⟩
      apply nonOrientablePairPhysicalPoint_cell_eq
      · simp only [nonOrientablePairSlot]
        dsimp [i]
        omega
      · simp [nonOrientablePairClock]
  · let q : ℕ := 2 * p + 3 * n - k.val - 1
    have hq : q < 3 * n := by dsimp [q]; omega
    let i : Fin n := ⟨q / 3, by omega⟩
    have hm : q % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : q % 3
    · left
      refine ⟨Sum.inr i, 0, flippedUnitParameter u, ?_⟩
      apply nonOrientablePairPhysicalPoint_cell_eq
      · simp only [nonOrientablePairSlot]
        dsimp [i, q] at *
        omega
      · simp [nonOrientablePairClock, flippedUnitParameter]
    · right
      refine ⟨i, flippedUnitParameter u, ?_⟩
      have hk : k.val = 2 * p + 3 * n - (3 * i.val + 2) := by dsimp [i, q] at *; omega
      have hn : 3 * i.val + 2 ≤ 2 * p + 3 * n := by dsimp [i, q] at *; omega
      have hdN : 1 ≤ 2 * p + 3 * n := by omega
      have hd1 : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdN
      have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by linarith
      rw [hk]
      unfold literalBoundaryPoint flippedUnitParameter
      rw [Nat.cast_sub hn]
      push_cast
      calc
        _ = scaledBoundaryPoint (2 * p + 3 * n) (-(3 * (i.val : ℝ) + 1 + (1 - u.val)) + (2 * p + 3 * n)) := by congr 1; ring
        _ = _ := scaledBoundaryPoint_add_period hd _
    · left
      refine ⟨Sum.inr i, 1, u, ?_⟩
      apply nonOrientablePairPhysicalPoint_cell_eq
      · simp only [nonOrientablePairSlot]
        dsimp [i, q] at *
        omega
      · simp [nonOrientablePairClock]

/-- The literal boundary has a CLOSED clock representative. Both 0 and d
are retained rather than silently discarding a corner. -/
theorem scaledBoundaryPoint_closed_clock_surjective {d : ℝ} (hd : 0 < d)
    (z : Circle) : ∃ r ∈ Icc (0 : ℝ) d,
      scaledBoundaryPoint d r = rawDiscBoundaryPoint z := by
  have himage : Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) = univ := by
    simpa using (Circle.periodic_exp.image_Icc (by positivity : 0 < 2 * Real.pi) 0).trans
      Circle.exp_surjective.range_eq
  obtain ⟨θ, hθ, hθz⟩ := (show z ∈ Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) by rw [himage]; trivial)
  refine ⟨d * (θ / (2 * Real.pi)), ⟨mul_nonneg hd.le (div_nonneg hθ.1 (by positivity)), ?_⟩, ?_⟩
  · have hdiv : θ / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hθ.2
    nlinarith
  · apply Subtype.ext
    change ((Circle.exp (2 * Real.pi * (d * (θ / (2 * Real.pi)) / d)) : Circle) : ℂ) = (z : ℂ)
    have harg : 2 * Real.pi * (d * (θ / (2 * Real.pi)) / d) = θ := by
      field_simp [hd.ne', Real.pi_ne_zero]
    rw [harg, hθz]

/-- Only the FINITE raw endpoints are left out of the open unit-cell
classification. This decomposition uses a genuine natural floor. -/
theorem closedClock_vertex_or_open_cell (d : ℕ) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) d) :
    (∃ k : Fin (d + 1), r = (k.val : ℝ)) ∨
      ∃ k : Fin d, ∃ v : Ioo (0 : ℝ) 1, r = (k.val : ℝ) + v.val := by
  let k : ℕ := ⌊r⌋₊
  have hkr : (k : ℝ) ≤ r := Nat.floor_le hr.1
  have hkd : k ≤ d := by exact_mod_cast hkr.trans hr.2
  by_cases h : r = (k : ℝ)
  · exact Or.inl ⟨⟨k, by omega⟩, h⟩
  · have hklt : (k : ℝ) < r := lt_of_le_of_ne hkr (Ne.symm h)
    have hkdlt : k < d := by exact_mod_cast hklt.trans_le hr.2
    have hv0 : 0 < r - (k : ℝ) := sub_pos.mpr hklt
    have hv1 : r - (k : ℝ) < 1 := by
      have := Nat.lt_floor_add_one r
      dsimp [k]
      linarith
    exact Or.inr ⟨⟨k, hkdlt⟩, ⟨r - (k : ℝ), hv0, hv1⟩, by simp⟩

/-- Literal closed vertex set, including the identified final endpoint. -/
def rawVertexSet (d : ℕ) : Set Complex.ClosedUnitDisc :=
  Set.range (fun k : Fin (d + 1) => scaledBoundaryPoint (d : ℝ) k.val)

theorem rawVertexSet_finite (d : ℕ) : (rawVertexSet d).Finite :=
  Set.finite_range _

/-- Whole circle coverage by literal vertices, open paired sides and open h.
The validity guard is used only to ensure a nonzero period. -/
theorem orientable_boundaryCircle_raw_choice (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n)
    (z : Circle) :
    rawDiscBoundaryPoint z ∈ rawVertexSet (4 * p + 3 * n) ∨
      (∃ j : OrientablePairIndex p n, ∃ s : Fin 2, ∃ t : Ioo (0 : ℝ) 1,
        rawDiscBoundaryPoint z = orientablePairPhysicalPoint p n j s t.val) ∨
      (∃ i : Fin n, ∃ t : Ioo (0 : ℝ) 1,
        rawDiscBoundaryPoint z = literalBoundaryPoint (4 * p + 3 * n) i.val t.val) := by
  have hdn : 1 ≤ 4 * p + 3 * n := by omega
  have hd : 0 < 4 * (p : ℝ) + 3 * (n : ℝ) := by
    have : (1 : ℝ) ≤ 4 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdn
    linarith
  obtain ⟨r, hr, heq⟩ := scaledBoundaryPoint_closed_clock_surjective hd z
  have hr' : r ∈ Icc (0 : ℝ) ((4 * p + 3 * n : ℕ) : ℝ) := by simpa using hr
  rcases closedClock_vertex_or_open_cell (4 * p + 3 * n) r hr' with ⟨k, hk⟩ | ⟨k, v, hk⟩
  · left
    refine ⟨k, ?_⟩
    simpa [hk] using heq
  · right
    rcases orientable_open_unit_cell_choice p n k v with hpair | hh
    · left
      obtain ⟨j, s, t, ht⟩ := hpair
      refine ⟨j, s, t, ?_⟩
      rw [← heq, hk]
      exact ht
    · right
      obtain ⟨i, t, ht⟩ := hh
      refine ⟨i, t, ?_⟩
      rw [← heq, hk]
      exact ht

theorem nonOrientable_boundaryCircle_raw_choice (p n : ℕ) (hp : 1 ≤ p)
    (z : Circle) :
    rawDiscBoundaryPoint z ∈ rawVertexSet (2 * p + 3 * n) ∨
      (∃ j : NonOrientablePairIndex p n, ∃ s : Fin 2, ∃ t : Ioo (0 : ℝ) 1,
        rawDiscBoundaryPoint z = nonOrientablePairPhysicalPoint p n j s t.val) ∨
      (∃ i : Fin n, ∃ t : Ioo (0 : ℝ) 1,
        rawDiscBoundaryPoint z = literalBoundaryPoint (2 * p + 3 * n) i.val t.val) := by
  have hdn : 1 ≤ 2 * p + 3 * n := by omega
  have hd : 0 < 2 * (p : ℝ) + 3 * (n : ℝ) := by
    have : (1 : ℝ) ≤ 2 * (p : ℝ) + 3 * (n : ℝ) := by exact_mod_cast hdn
    linarith
  obtain ⟨r, hr, heq⟩ := scaledBoundaryPoint_closed_clock_surjective hd z
  have hr' : r ∈ Icc (0 : ℝ) ((2 * p + 3 * n : ℕ) : ℝ) := by simpa using hr
  rcases closedClock_vertex_or_open_cell (2 * p + 3 * n) r hr' with ⟨k, hk⟩ | ⟨k, v, hk⟩
  · left
    refine ⟨k, ?_⟩
    simpa [hk] using heq
  · right
    rcases nonOrientable_open_unit_cell_choice p n k v with hpair | hh
    · left
      obtain ⟨j, s, t, ht⟩ := hpair
      refine ⟨j, s, t, ?_⟩
      rw [← heq, hk]
      exact ht
    · right
      obtain ⟨i, t, ht⟩ := hh
      refine ⟨i, t, ?_⟩
      rw [← heq, hk]
      exact ht

open scoped Manifold ContDiff

/-- The actual tangent line of the native HalfPlane, with normal coordinate
zero and tangent coordinate t. -/
def nativeBoundaryLine (t : ℝ) : SurfaceLocalGeometry.HalfPlane :=
  ⟨nativeFoldCoordinateHomeomorph (t, 0), by change (0 : ℝ) ≤ 0; exact le_rfl⟩

@[simp] theorem nativeBoundaryLine_normal (t : ℝ) :
    (nativeBoundaryLine t).val 0 = 0 := rfl

@[simp] theorem nativeBoundaryLine_tangent (t : ℝ) :
    (nativeBoundaryLine t).val 1 = t := rfl

theorem nativeBoundaryLine_continuous : Continuous nativeBoundaryLine := by
  exact (nativeFoldCoordinateHomeomorph.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem nativeBoundaryLine_injective : Function.Injective nativeBoundaryLine := by
  intro s t h
  exact congrArg (fun x : SurfaceLocalGeometry.HalfPlane => x.val 1) h

/-- Every open neighborhood of an ORIGINAL native boundary point contains
infinitely many ORIGINAL boundary points. No no-isolates certificate is assumed:
the points are constructed on the tangent line of an actual maximal chart. -/
theorem nativeBoundary_open_intersection_infinite {S : Type u} [TopologicalSpace S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    {p : S} (hp : SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint p)
    {U : Set S} (hU : IsOpen U) (hpU : p ∈ U) :
    (U ∩ SurfaceLocalGeometry.boundaryModel.boundary S).Infinite := by
  let c := chartAt SurfaceLocalGeometry.HalfPlane p
  have he : c ∈ IsManifold.maximalAtlas SurfaceLocalGeometry.boundaryModel ∞ S :=
    IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ c.source := mem_chart_source _ p
  have hnormal := (SurfaceLocalGeometry.maximalChart_boundary_iff c he hps).mp hp
  change (c p).val 0 = 0 at hnormal
  have hline : nativeBoundaryLine ((c p).val 1) = c p := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact hnormal.symm
    · rfl
  let K : Set ℝ := nativeBoundaryLine ⁻¹' (c.target ∩ c.symm ⁻¹' U)
  have hK : IsOpen K := (c.isOpen_inter_preimage_symm hU).preimage nativeBoundaryLine_continuous
  have h0 : (c p).val 1 ∈ K := by
    change nativeBoundaryLine ((c p).val 1) ∈ c.target ∩ c.symm ⁻¹' U
    rw [hline]
    exact ⟨c.map_source hps, by simpa only [mem_preimage, c.left_inv hps] using hpU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK _ h0
  have hI : Ioo ((c p).val 1 - ε) ((c p).val 1 + ε) ⊆ K := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hKi : K.Infinite := (Set.Ioo_infinite (by linarith : (c p).val 1 - ε < (c p).val 1 + ε)).mono hI
  let g : ℝ → S := fun t => c.symm (nativeBoundaryLine t)
  have hginj : Set.InjOn g K := by
    intro a ha b hb hab
    apply nativeBoundaryLine_injective
    calc
      nativeBoundaryLine a = c (c.symm (nativeBoundaryLine a)) := (c.right_inv ha.1).symm
      _ = c (c.symm (nativeBoundaryLine b)) := congrArg c hab
      _ = nativeBoundaryLine b := c.right_inv hb.1
  apply (hKi.image hginj).mono
  rintro q ⟨t, ht, rfl⟩
  refine ⟨ht.2, ?_⟩
  apply (SurfaceLocalGeometry.maximalChart_boundary_iff c he (c.map_target ht.1)).mpr
  change (c (c.symm (nativeBoundaryLine t))).val 0 = 0
  rw [c.right_inv ht.1]
  rfl

/-- Actual finite images of all raw closed vertices. -/
def modelVertexSet (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d : ℕ) : Set (Quot r) := Quot.mk r '' rawVertexSet d

theorem modelVertexSet_finite (r : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop)
    (d : ℕ) : (modelVertexSet r d).Finite := (rawVertexSet_finite d).image _

/-- Every original boundary point is literal h or a FINITE exceptional vertex;
all other open paired physical cells are ruled out by actual Plane charts. -/
theorem orientable_native_boundary_subset_written_union_vertices
    {S : Type u} [TopologicalSpace S] [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n) (e : S ≃ₜ Quot (OrientableRel p n)) :
    e '' SurfaceLocalGeometry.boundaryModel.boundary S ⊆
      orientableWrittenBoundary p n ∪ modelVertexSet (OrientableRel p n) (4 * p + 3 * n) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hseam := nativeBoundary_homeomorph_image_subset_actualSeam
    (OrientableRel p n) (orientableRel_outside_discInterior p n) e ⟨x, hx, rfl⟩
  obtain ⟨z, hz⟩ := hseam
  change Quot.mk (OrientableRel p n) (rawDiscBoundaryPoint z) = e x at hz
  rcases orientable_boundaryCircle_raw_choice p n hv z with hvertex | hpair | hh
  · right
    exact ⟨rawDiscBoundaryPoint z, hvertex, hz⟩
  · obtain ⟨j, side, t, ht⟩ := hpair
    have hi := orientable_open_pair_isInteriorPoint p n e j side t
    have hxeq : e.symm (Quot.mk (OrientableRel p n)
        (orientablePairPhysicalPoint p n j side t.val)) = x := by rw [← ht, hz, e.symm_apply_apply]
    rw [hxeq] at hi
    exact False.elim ((SurfaceLocalGeometry.boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hx)
  · left
    obtain ⟨i, t, ht⟩ := hh
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [orientableBoundaryCircle_range]
    refine ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, ?_⟩
    change Quot.mk (OrientableRel p n) (literalBoundaryPoint (4 * p + 3 * n) i.val t.val) = e x
    rw [← ht]
    exact hz

theorem nonOrientable_native_boundary_subset_written_union_vertices
    {S : Type u} [TopologicalSpace S] [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    (p n : ℕ) (hp : 1 ≤ p) (e : S ≃ₜ Quot (NonOrientableRel p n)) :
    e '' SurfaceLocalGeometry.boundaryModel.boundary S ⊆
      nonOrientableWrittenBoundary p n ∪ modelVertexSet (NonOrientableRel p n) (2 * p + 3 * n) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hseam := nativeBoundary_homeomorph_image_subset_actualSeam
    (NonOrientableRel p n) (nonOrientableRel_outside_discInterior p n) e ⟨x, hx, rfl⟩
  obtain ⟨z, hz⟩ := hseam
  change Quot.mk (NonOrientableRel p n) (rawDiscBoundaryPoint z) = e x at hz
  rcases nonOrientable_boundaryCircle_raw_choice p n hp z with hvertex | hpair | hh
  · right
    exact ⟨rawDiscBoundaryPoint z, hvertex, hz⟩
  · obtain ⟨j, side, t, ht⟩ := hpair
    have hi := nonOrientable_open_pair_isInteriorPoint p n e j side t
    have hxeq : e.symm (Quot.mk (NonOrientableRel p n)
        (nonOrientablePairPhysicalPoint p n j side t.val)) = x := by rw [← ht, hz, e.symm_apply_apply]
    rw [hxeq] at hi
    exact False.elim ((SurfaceLocalGeometry.boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hx)
  · left
    obtain ⟨i, t, ht⟩ := hh
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [nonOrientableBoundaryCircle_range]
    refine ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩, ?_⟩
    change Quot.mk (NonOrientableRel p n) (literalBoundaryPoint (2 * p + 3 * n) i.val t.val) = e x
    rw [← ht]
    exact hz

/-- Finite exceptional points cannot add to the original native boundary
outside a closed set. Native tangent-line infinitude supplies the missing guard. -/
theorem nativeBoundary_image_subset_closed_of_finite_exception
    {S : Type u} {Q : Type*} [TopologicalSpace S] [TopologicalSpace Q]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (e : S ≃ₜ Q) {C F : Set Q} (hC : IsClosed C) (hF : F.Finite)
    (hs : e '' SurfaceLocalGeometry.boundaryModel.boundary S ⊆ C ∪ F) :
    e '' SurfaceLocalGeometry.boundaryModel.boundary S ⊆ C := by
  rintro q ⟨x, hx, rfl⟩
  by_contra hnot
  let U : Set S := e ⁻¹' Cᶜ
  have hU : IsOpen U := hC.isOpen_compl.preimage e.continuous
  have hxU : x ∈ U := hnot
  have hi := nativeBoundary_open_intersection_infinite hx hU hxU
  have hf : (e ⁻¹' F).Finite := hF.preimage e.injective.injOn
  apply hi.not_finite
  apply hf.subset
  intro y hy
  have hyCF := hs ⟨y, hy.2, rfl⟩
  exact hyCF.resolve_left hy.1

theorem orientableWrittenBoundary_isClosed (p n : ℕ)
    [T2Space (Quot (OrientableRel p n))] : IsClosed (orientableWrittenBoundary p n) := by
  rw [← orientableBoundaryMap_range]
  exact (isCompact_range (orientableBoundaryMap p n).continuous).isClosed

theorem nonOrientableWrittenBoundary_isClosed (p n : ℕ)
    [T2Space (Quot (NonOrientableRel p n))] : IsClosed (nonOrientableWrittenBoundary p n) := by
  rw [← nonOrientableBoundaryMap_range]
  exact (isCompact_range (nonOrientableBoundaryMap p n).continuous).isClosed

/-- Exact WHOLE intrinsic boundary equality on the literal orientable quotient.
No native boundary, chart or homeomorphism conclusion is an input. -/
theorem orientable_native_boundary_image_eq_written
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n) (e : S ≃ₜ Quot (OrientableRel p n)) :
    e '' SurfaceLocalGeometry.boundaryModel.boundary S = orientableWrittenBoundary p n := by
  let : T2Space (Quot (OrientableRel p n)) := e.symm.isEmbedding.t2Space
  apply Set.Subset.antisymm
  · exact nativeBoundary_image_subset_closed_of_finite_exception e
      (orientableWrittenBoundary_isClosed p n)
      (modelVertexSet_finite (OrientableRel p n) (4 * p + 3 * n))
      (orientable_native_boundary_subset_written_union_vertices p n hv e)
  · exact orientable_writtenBoundary_subset_native_image p n e

theorem nonOrientable_native_boundary_image_eq_written
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hp : 1 ≤ p) (e : S ≃ₜ Quot (NonOrientableRel p n)) :
    e '' SurfaceLocalGeometry.boundaryModel.boundary S = nonOrientableWrittenBoundary p n := by
  let : T2Space (Quot (NonOrientableRel p n)) := e.symm.isEmbedding.t2Space
  apply Set.Subset.antisymm
  · exact nativeBoundary_image_subset_closed_of_finite_exception e
      (nonOrientableWrittenBoundary_isClosed p n)
      (modelVertexSet_finite (NonOrientableRel p n) (2 * p + 3 * n))
      (nonOrientable_native_boundary_subset_written_union_vertices p n hp e)
  · exact nonOrientable_writtenBoundary_subset_native_image p n e

theorem orientable_native_boundary_mem_iff_written
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n) (e : S ≃ₜ Quot (OrientableRel p n)) (x : S) :
    x ∈ SurfaceLocalGeometry.boundaryModel.boundary S ↔ e x ∈ orientableWrittenBoundary p n := by
  rw [← orientable_native_boundary_image_eq_written p n hv e]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact (e.injective hyx) ▸ hy

theorem nonOrientable_native_boundary_mem_iff_written
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hp : 1 ≤ p) (e : S ≃ₜ Quot (NonOrientableRel p n)) (x : S) :
    x ∈ SurfaceLocalGeometry.boundaryModel.boundary S ↔ e x ∈ nonOrientableWrittenBoundary p n := by
  rw [← nonOrientable_native_boundary_image_eq_written p n hp e]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact (e.injective hyx) ▸ hy

/-- Actual all-universe native boundary factory. Its only geometric input is
the actual classifier homeomorphism to the literal quotient. -/
def orientableNativeBoundaryHomeomorph
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n) (e : S ≃ₜ Quot (OrientableRel p n)) :
    (SurfaceLocalGeometry.boundaryModel.boundary S) ≃ₜ (Fin n × Circle) := by
  letI : T2Space (Quot (OrientableRel p n)) := e.symm.isEmbedding.t2Space
  exact (e.subtype (orientable_native_boundary_mem_iff_written p n hv e)).trans
    (orientableWrittenBoundaryHomeomorph p n).symm

def nonOrientableNativeBoundaryHomeomorph
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hp : 1 ≤ p) (e : S ≃ₜ Quot (NonOrientableRel p n)) :
    (SurfaceLocalGeometry.boundaryModel.boundary S) ≃ₜ (Fin n × Circle) := by
  letI : T2Space (Quot (NonOrientableRel p n)) := e.symm.isEmbedding.t2Space
  exact (e.subtype (nonOrientable_native_boundary_mem_iff_written p n hp e)).trans
    (nonOrientableWrittenBoundaryHomeomorph p n).symm

/-- This is the literal h_i, not an unidentified replacement boundary circle. -/
@[simp] theorem orientableNativeBoundaryHomeomorph_symm_literal
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hv : 1 ≤ p ∨ 1 ≤ n) (e : S ≃ₜ Quot (OrientableRel p n))
    (z : Fin n × Circle) :
    e ((orientableNativeBoundaryHomeomorph p n hv e).symm z).val =
      orientableBoundaryCircle p n z.1 z.2 := by
  let : T2Space (Quot (OrientableRel p n)) := e.symm.isEmbedding.t2Space
  change e (e.symm (orientableWrittenBoundaryHomeomorph p n z).val) = _
  rw [e.apply_symm_apply, orientableWrittenBoundaryHomeomorph_apply]

@[simp] theorem nonOrientableNativeBoundaryHomeomorph_symm_literal
    {S : Type u} [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceLocalGeometry.HalfPlane S]
    [IsManifold SurfaceLocalGeometry.boundaryModel ∞ S]
    (p n : ℕ) (hp : 1 ≤ p) (e : S ≃ₜ Quot (NonOrientableRel p n))
    (z : Fin n × Circle) :
    e ((nonOrientableNativeBoundaryHomeomorph p n hp e).symm z).val =
      nonOrientableBoundaryCircle p n z.1 z.2 := by
  let : T2Space (Quot (NonOrientableRel p n)) := e.symm.isEmbedding.t2Space
  change e (e.symm (nonOrientableWrittenBoundaryHomeomorph p n z).val) = _
  rw [e.apply_symm_apply, nonOrientableWrittenBoundaryHomeomorph_apply]

end KnotHolonomy.Geometry.SurfaceClassificationNativeBoundary
