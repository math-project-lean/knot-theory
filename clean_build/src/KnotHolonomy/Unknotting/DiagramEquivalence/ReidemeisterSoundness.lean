import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
import KnotHolonomy.Unknotting.DiagramEquivalence.helperArcGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion

/-!
# Actual spatial geometry of the fixed Reidemeister models

This file constructs the local and global three-dimensional families, proves
smoothness, injectivity and actual immersion regularity, and constructs a
common compatible height by compact source-chart patches. The already proved
isotopy-extension and sphere-chart theorems then establish actual soundness of
all three independent fixed-template Reidemeister generators. No spatial
isotopy or compatible-height existence is assumed as generator data.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace Reidemeister

abbrev LocalSpace := Fin 3 → ℝ

/-- The earlier RI branch is higher exactly when `earlierOver` is true. -/
def riHeight (earlierOver : Bool) (s : ℝ) : ℝ := if earlierOver then -s else s

/-- One constant height for each RII strand, respecting the chosen upper strand. -/
def riiHeight (firstOver : Bool) (i : Fin 2) : ℝ :=
  if firstOver then 1 - (i.val : ℝ) else (i.val : ℝ)

/-- The strict RIII height order is realized by three distinct constant heights. -/
def riiiHeight (rank : Equiv.Perm (Fin 3)) (i : Fin 3) : ℝ := (rank i).val

def riSpatial (b : Bool) (u s : ℝ) : LocalSpace :=
  ![riTemplate u 0 s 0, riTemplate u 0 s 1, riHeight b s]

def riiSpatial (b : Bool) (u : ℝ) (i : Fin 2) (s : ℝ) : LocalSpace :=
  ![riiTemplate u i s 0, riiTemplate u i s 1, riiHeight b i]

def riiiSpatial (rank : Equiv.Perm (Fin 3)) (u : ℝ) (i : Fin 3) (s : ℝ) : LocalSpace :=
  ![riiiTemplate u i s 0, riiiTemplate u i s 1, riiiHeight rank i]

theorem riHeight_injective (b : Bool) : Injective (riHeight b) := by
  cases b
  · exact fun _ _ h => h
  · intro s t h
    change -s = -t at h
    exact neg_injective h

theorem riiHeight_injective (b : Bool) : Injective (riiHeight b) := by
  intro i j h
  apply Fin.ext
  cases b
  · dsimp [riiHeight] at h
    exact_mod_cast h
  · dsimp [riiHeight] at h
    have he : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast he

theorem riiiHeight_injective (rank : Equiv.Perm (Fin 3)) : Injective (riiiHeight rank) := by
  intro i j h
  apply rank.injective
  apply Fin.ext
  dsimp [riiiHeight] at h
  exact_mod_cast h

/-- All RI time slices are injective, even at the planar cusp event. -/
theorem riSpatial_injective (b : Bool) (u : ℝ) : Injective (riSpatial b u) := by
  intro s t h
  exact riHeight_injective b (congrFun h 2)

/-- Both RII strands together stay disjoint and individually injective. -/
theorem riiSpatial_injective (b : Bool) (u : ℝ) :
    Injective (fun p : Fin 2 × ℝ => riiSpatial b u p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hij : i = j := riiHeight_injective b (congrFun h 2)
  subst j
  have hs : s = t := by
    have hx := congrFun h 0
    by_cases hi : i = 0 <;> simpa [riiSpatial, riiTemplate, hi] using hx
  exact Prod.ext rfl hs

/-- All three RIII strands together remain disjoint in three-space. -/
theorem riiiSpatial_injective (rank : Equiv.Perm (Fin 3)) (u : ℝ) :
    Injective (fun p : Fin 3 × ℝ => riiiSpatial rank u p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hij : i = j := riiiHeight_injective rank (congrFun h 2)
  subst j
  have hs : s = t := by
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 0
  exact Prod.ext rfl hs

theorem riSpatial_smooth (b : Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riSpatial b p.1 p.2) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_pi.mp (riTemplate_smooth 0)) 0
  · exact (contDiff_pi.mp (riTemplate_smooth 0)) 1
  · cases b
    · exact contDiff_snd
    · exact contDiff_snd.neg

theorem riiSpatial_smooth (b : Bool) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riiSpatial b p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_pi.mp (riiTemplate_smooth i)) 0
  · exact (contDiff_pi.mp (riiTemplate_smooth i)) 1
  · exact contDiff_const

theorem riiiSpatial_smooth (rank : Equiv.Perm (Fin 3)) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riiiSpatial rank p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_pi.mp (riiiTemplate_smooth i)) 0
  · exact (contDiff_pi.mp (riiiTemplate_smooth i)) 1
  · exact contDiff_const

private theorem coordinate_deriv {f : ℝ → LocalSpace} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (i : Fin 3) : deriv (fun t => f t i) s = deriv f s i := by
  have h := (ContinuousLinearMap.proj i : LocalSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    ((hf.differentiable (by simp) s).hasDerivAt)
  exact h.deriv

/-- The actual vertical derivative resolves the RI cusp. -/
theorem riSpatial_deriv_height (b : Bool) (u s : ℝ) :
    deriv (riSpatial b u) s 2 = if b then -1 else 1 := by
  rw [← coordinate_deriv (f := riSpatial b u) ((riSpatial_smooth b).comp (contDiff_const.prodMk contDiff_id)) s 2]
  cases b <;> simp [riSpatial, riHeight]

theorem riSpatial_deriv_ne_zero (b : Bool) (u s : ℝ) : deriv (riSpatial b u) s ≠ 0 := by
  intro h
  have hz : deriv (riSpatial b u) s 2 = 0 := congrFun h 2
  rw [riSpatial_deriv_height] at hz
  cases b <;> norm_num at hz

/-- The horizontal coordinate gives a nonzero actual RII source derivative. -/
theorem riiSpatial_deriv_first (b : Bool) (u : ℝ) (i : Fin 2) (s : ℝ) :
    deriv (riiSpatial b u i) s 0 = 1 := by
  rw [← coordinate_deriv (f := riiSpatial b u i) ((riiSpatial_smooth b i).comp (contDiff_const.prodMk contDiff_id)) s 0]
  have he : (fun t => riiSpatial b u i t 0) = id := by
    funext t
    by_cases hi : i = 0 <;> simp [riiSpatial, riiTemplate, hi]
  rw [he]
  exact deriv_id s

theorem riiSpatial_deriv_ne_zero (b : Bool) (u : ℝ) (i : Fin 2) (s : ℝ) :
    deriv (riiSpatial b u i) s ≠ 0 := by
  intro h
  have hz : deriv (riiSpatial b u i) s 0 = 0 := congrFun h 0
  rw [riiSpatial_deriv_first] at hz
  norm_num at hz

/-- The vertical strand uses its second coordinate; the other two use the first. -/
theorem riiiSpatial_deriv_coordinate (rank : Equiv.Perm (Fin 3)) (u : ℝ)
    (i : Fin 3) (s : ℝ) : deriv (riiiSpatial rank u i) s (if i = 1 then 1 else 0) = 1 := by
  rw [← coordinate_deriv (f := riiiSpatial rank u i)
    ((riiiSpatial_smooth rank i).comp (contDiff_const.prodMk contDiff_id)) s _]
  have he : (fun t => riiiSpatial rank u i t (if i = 1 then 1 else 0)) = id := by
    funext t
    fin_cases i <;> norm_num [riiiSpatial, riiiTemplate]
  rw [he]
  exact deriv_id s

theorem riiiSpatial_deriv_ne_zero (rank : Equiv.Perm (Fin 3)) (u : ℝ)
    (i : Fin 3) (s : ℝ) : deriv (riiiSpatial rank u i) s ≠ 0 := by
  intro h
  have hz : deriv (riiiSpatial rank u i) s (if i = 1 then 1 else 0) = 0 :=
    congrFun h (if i = 1 then 1 else 0)
  rw [riiiSpatial_deriv_coordinate] at hz
  norm_num at hz

private theorem fderiv_injective_of_deriv_ne_zero {f : ℝ → LocalSpace} {s : ℝ}
    (h : deriv f s ≠ 0) : Injective (fderiv ℝ f s) := by
  intro a b hab
  have hz : (a - b) • deriv f s = 0 := by
    rw [sub_smul, ← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right h)

/-- Actual immersion normal forms, obtained from the injective actual derivative. -/
theorem riSpatial_isImmersionAt (b : Bool) (u s : ℝ) :
    Manifold.IsImmersionAt 𝓘(ℝ, ℝ) 𝓘(ℝ, LocalSpace) ∞ (riSpatial b u) s :=
  isImmersionAt_of_injective_fderiv
    ((riSpatial_smooth b).comp (contDiff_const.prodMk contDiff_id)) s
    (fderiv_injective_of_deriv_ne_zero (riSpatial_deriv_ne_zero b u s))

theorem riiSpatial_isImmersionAt (b : Bool) (u : ℝ) (i : Fin 2) (s : ℝ) :
    Manifold.IsImmersionAt 𝓘(ℝ, ℝ) 𝓘(ℝ, LocalSpace) ∞ (riiSpatial b u i) s :=
  isImmersionAt_of_injective_fderiv
    ((riiSpatial_smooth b i).comp (contDiff_const.prodMk contDiff_id)) s
    (fderiv_injective_of_deriv_ne_zero (riiSpatial_deriv_ne_zero b u i s))

theorem riiiSpatial_isImmersionAt (rank : Equiv.Perm (Fin 3)) (u : ℝ)
    (i : Fin 3) (s : ℝ) :
    Manifold.IsImmersionAt 𝓘(ℝ, ℝ) 𝓘(ℝ, LocalSpace) ∞ (riiiSpatial rank u i) s :=
  isImmersionAt_of_injective_fderiv
    ((riiiSpatial_smooth rank i).comp (contDiff_const.prodMk contDiff_id)) s
    (fderiv_injective_of_deriv_ne_zero (riiiSpatial_deriv_ne_zero rank u i s))



/-- The time-dependent displacement remains uniformly small on every strand. -/
theorem time_cutoff_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) (s : ℝ) :
    |u * cutoff s| ≤ 1 / 4 := by
  rw [abs_mul, abs_of_nonneg (cutoff_nonneg s)]
  calc
    |u| * cutoff s ≤ (1 / 4) * 1 :=
      mul_le_mul hu (cutoff_le_one s) (cutoff_nonneg s) (by norm_num)
    _ = 1 / 4 := by ring

private theorem modelDisk_of_coordinate_bounds {p : Plane}
    (hx : |p 0| ≤ 9 / 4) (hy : |p 1| ≤ 15 / 4) : p ∈ modelDisk := by
  have hx2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hy2 := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  change p 0 ^ 2 + p 1 ^ 2 < 25
  nlinarith

/-- The full moving and height-modified RI core stays strictly inside the disk. -/
theorem riTemplate_mem_disk {u s : ℝ} (hu : |u| ≤ 1 / 4) (hs : |s| ≤ 3 / 2)
    (i : Fin 1) : riTemplate u i s ∈ modelDisk := by
  have hs2 : s ^ 2 ≤ 9 / 4 := by
    have h := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    nlinarith
  have hb := time_cutoff_abs_le hu s
  apply modelDisk_of_coordinate_bounds
  · change |s ^ 2| ≤ 9 / 4
    rw [abs_of_nonneg (sq_nonneg s)]
    exact hs2
  · change |s ^ 3 - u * cutoff s * s| ≤ 15 / 4
    have hinner : |s ^ 2 - u * cutoff s| ≤ 5 / 2 := by
      calc
        |s ^ 2 - u * cutoff s| ≤ |s ^ 2| + |u * cutoff s| := abs_sub _ _
        _ ≤ 9 / 4 + 1 / 4 := add_le_add (by simpa using hs2) hb
        _ = 5 / 2 := by ring
    rw [show s ^ 3 - u * cutoff s * s = s * (s ^ 2 - u * cutoff s) by ring, abs_mul]
    calc
      |s| * |s ^ 2 - u * cutoff s| ≤ (3 / 2) * (5 / 2) :=
        mul_le_mul hs hinner (abs_nonneg _) (by norm_num)
      _ = 15 / 4 := by ring

/-- The moving parabola and the fixed horizontal RII core stay inside the disk. -/
theorem riiTemplate_mem_disk {u s : ℝ} (hu : |u| ≤ 1 / 4) (hs : |s| ≤ 3 / 2)
    (i : Fin 2) : riiTemplate u i s ∈ modelDisk := by
  have hs2 : s ^ 2 ≤ 9 / 4 := by
    have h := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    nlinarith
  have hb := time_cutoff_abs_le hu s
  by_cases hi : i = 0
  · apply modelDisk_of_coordinate_bounds
    · simpa [riiTemplate, hi] using (show |s| ≤ 9 / 4 by linarith)
    · norm_num [riiTemplate, hi]
  · apply modelDisk_of_coordinate_bounds
    · simpa [riiTemplate, hi] using (show |s| ≤ 9 / 4 by linarith)
    · simp only [riiTemplate, hi, ite_false, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h := abs_sub (s ^ 2) (u * cutoff s)
      rw [abs_of_nonneg (sq_nonneg s)] at h
      linarith

/-- All three RIII strand cores stay inside the prescribed disk throughout the move. -/
theorem riiiTemplate_mem_disk {u s : ℝ} (hu : |u| ≤ 1 / 4) (hs : |s| ≤ 3 / 2)
    (i : Fin 3) : riiiTemplate u i s ∈ modelDisk := by
  have hb := time_cutoff_abs_le hu s
  fin_cases i
  · apply modelDisk_of_coordinate_bounds
    · change |s| ≤ 9 / 4
      linarith
    · norm_num [riiiTemplate]
  · apply modelDisk_of_coordinate_bounds
    · norm_num [riiiTemplate]
    · change |s| ≤ 15 / 4
      linarith
  · apply modelDisk_of_coordinate_bounds
    · change |s| ≤ 9 / 4
      linarith
    · change |s + u * cutoff s| ≤ 15 / 4
      have h := abs_add_le s (u * cutoff s)
      linarith

/-- Every nontrivial intermediate RI planar double pair is in the height core. -/
theorem riTemplate_crossing_core (u s t : ℝ) (hu : |u| ≤ 1 / 4) (hne : s ≠ t)
    (h : riTemplate u 0 s = riTemplate u 0 t) : |s| ≤ 1 ∧ |t| ≤ 1 := by
  have hx : s ^ 2 = t ^ 2 := congrFun h 0
  have hst := (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_left hne
  have ht : t = -s := by linarith
  have hs0 : s ≠ 0 := by intro hs; apply hne; rw [hs, ht, hs]; norm_num
  subst t
  have hy := congrFun h 1
  change s ^ 3 - u * cutoff s * s = (-s) ^ 3 - u * cutoff (-s) * (-s) at hy
  rw [cutoff_neg] at hy
  have hf : s * (s ^ 2 - u * cutoff s) = 0 := by nlinarith [hy]
  have he : s ^ 2 = u * cutoff s := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hs0)
  have hb := (abs_le.mp (time_cutoff_abs_le hu s)).2
  have hs : |s| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  exact ⟨hs, by simpa using hs⟩

/-- Every nontrivial intermediate RII planar double pair lies in the height core. -/
theorem riiTemplate_crossing_core (u : ℝ) (i j : Fin 2) (s t : ℝ)
    (hu : |u| ≤ 1 / 4) (hne : (i, s) ≠ (j, t))
    (h : riiTemplate u i s = riiTemplate u j t) : |s| ≤ 1 ∧ |t| ≤ 1 := by
  have hst : s = t := by
    have hx := congrFun h 0
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simpa [riiTemplate, hi, hj] using hx
  subst t
  have hij : i ≠ j := by intro hij; exact hne (Prod.ext hij rfl)
  have hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have he : s ^ 2 = u * cutoff s := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hy : 0 = s ^ 2 - u * cutoff s := congrFun h 1
      linarith
    · have hy : s ^ 2 - u * cutoff s = 0 := congrFun h 1
      linarith
  have hb := (abs_le.mp (time_cutoff_abs_le hu s)).2
  have hs : |s| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  exact ⟨hs, hs⟩

/-- Every intermediate RIII crossing lies in the exact-height core, including
the three coincident planar crossings at the triple event. -/
theorem riiiTemplate_crossing_core (u : ℝ) (i j : Fin 3) (s t : ℝ)
    (hu : |u| ≤ 1 / 4) (hne : (i, s) ≠ (j, t))
    (h : riiiTemplate u i s = riiiTemplate u j t) : |s| ≤ 1 ∧ |t| ≤ 1 := by
  have hu1 : |u| ≤ 1 := by linarith
  fin_cases i <;> fin_cases j
  · exact False.elim (hne (Prod.ext rfl (congrFun h 0)))
  · rcases (riii_zero_one_crossing_iff u s t).mp h with ⟨rfl, rfl⟩
    norm_num
  · rcases (riii_zero_two_crossing_iff u s t hu).mp h with ⟨hst, ht⟩
    rw [hst, ht]
    simpa using And.intro hu1 hu1
  · rcases (riii_zero_one_crossing_iff u t s).mp h.symm with ⟨rfl, rfl⟩
    norm_num
  · exact False.elim (hne (Prod.ext rfl (congrFun h 1)))
  · rcases (riii_one_two_crossing_iff u s t).mp h with ⟨rfl, rfl⟩
    simpa using hu1
  · rcases (riii_zero_two_crossing_iff u t s hu).mp h.symm with ⟨hts, hs⟩
    rw [hts, hs]
    simpa using And.intro hu1 hu1
  · rcases (riii_one_two_crossing_iff u t s).mp h.symm with ⟨rfl, rfl⟩
    simpa using hu1
  · exact False.elim (hne (Prod.ext rfl (congrFun h 0)))
namespace LocalTangleReplacement

variable {n : ℕ} {D E : Diagram}
variable {model : ℝ → Fin n → ℝ → Plane}
variable {orders : Fin n → ℝ → Fin n → ℝ → Bool}
variable (R : LocalTangleReplacement n (model beforeTime) (model afterTime) orders D E)

/-- The exact local displacement relative to the first endpoint. -/
def planarCorrection (i : Fin n) (p : ℝ × ℝ) : Plane :=
  R.planeChart (model p.1 i p.2) - R.planeChart (model beforeTime i p.2)

/-- The actual global planar family, explicitly patched onto the initial curve. -/
def planarFamily (p : ℝ × Circle) : Plane :=
  patchFamily R.arcs D.curve R.planarCorrection p

theorem planarCorrection_smooth
    (hm : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => model p.1 i p.2)) (i : Fin n) :
    ContDiff ℝ ∞ (R.planarCorrection i) := by
  exact (R.planeChart.contMDiff.contDiff.comp (hm i)).sub
    (R.planeChart.contMDiff.contDiff.comp
      ((hm i).comp ((contDiff_const (c := beforeTime)).prodMk contDiff_snd)))

theorem planarCorrection_zero
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (i : Fin n) (u s : ℝ) (hs : 2 ≤ |s|) : R.planarCorrection i (u, s) = 0 := by
  dsimp [planarCorrection]
  rw [hcollar u beforeTime i s (by linarith), sub_self]

theorem planarFamily_contMDiff
    (hm : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => model p.1 i p.2))
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ R.planarFamily :=
  patchFamily_contMDiff R.arcs D.curve R.planarCorrection D.smooth
    (fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (R.planarCorrection_smooth hm i).contMDiff.contMDiffOn)
    (R.planarCorrection_zero hcollar)

/-- Every source chart has exactly the intended local movie at every time. -/
theorem planarFamily_chart (u : ℝ) (i : Fin n) (s : ℝ)
    (hs : s ∈ (R.arcs i).chart.source) :
    R.planarFamily (u, (R.arcs i).chart s) = R.planeChart (model u i s) := by
  rw [planarFamily, patchFamily_chart_apply R.arcs D.curve R.planarCorrection
    R.disjoint_arcs i u s hs]
  have hs' : s ∈ Ioo (-10 : ℝ) 10 := by rwa [← (R.arcs i).source_eq]
  rw [R.before_eq i s hs']
  dsimp [planarCorrection]
  abel

/-- The unchanged part of the source has no patch contribution. -/
theorem planarFamily_off_arcs (u : ℝ) (x : Circle) (hx : ¬ covered R.arcs x) :
    R.planarFamily (u, x) = D.curve x := by
  have htarget : ∀ i, x ∉ (R.arcs i).chart.target := by
    intro i hi
    apply hx
    refine ⟨i, (R.arcs i).chart.symm x, ?_, (R.arcs i).chart.right_inv hi⟩
    rw [← (R.arcs i).source_eq]
    exact (R.arcs i).chart.map_target hi
  have hsum : ∑ i, (R.arcs i).extendFamily (R.planarCorrection i) (u, x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (R.arcs i).extendFamily_eq_zero_off_target _ _ _ (htarget i)
  simp only [planarFamily, patchFamily, hsum, add_zero]

@[simp] theorem planarFamily_before (x : Circle) : R.planarFamily (beforeTime, x) = D.curve x := by
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    rw [R.planarFamily_chart beforeTime i s hs']
    exact (R.before_eq i s hs).symm
  · exact R.planarFamily_off_arcs _ _ hx

@[simp] theorem planarFamily_after (x : Circle) : R.planarFamily (afterTime, x) = E.curve x := by
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    rw [R.planarFamily_chart afterTime i s hs']
    exact (R.after_eq i s hs).symm
  · rw [R.planarFamily_off_arcs _ _ hx, R.exterior_eq x hx]

/-- A concrete common global height, using the initial canonical height only
as a smooth base. Its crossing-core values are the local affine/constant heights. -/
def commonHeight (localHeight : Fin n → ℝ → ℝ) : Circle → ℝ :=
  patchHeight R.arcs D.diagramHeight localHeight

theorem commonHeight_contMDiff (localHeight : Fin n → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (R.commonHeight localHeight) :=
  patchHeight_contMDiff R.arcs D.diagramHeight localHeight D.diagramHeight_contMDiff hh

theorem commonHeight_chart_core (localHeight : Fin n → ℝ → ℝ) (i : Fin n)
    (s : ℝ) (hs : s ∈ (R.arcs i).chart.source) (hcore : |s| ≤ 1) :
    R.commonHeight localHeight ((R.arcs i).chart s) = localHeight i s :=
  patchHeight_chart_core R.arcs D.diagramHeight localHeight R.disjoint_arcs i s hs hcore

/-- The actual global spatial family used below by the proved isotopy extension,
after global injectivity, regularity, and endpoint compatibility are established. -/
def spatialFamily (localHeight : Fin n → ℝ → ℝ) (p : ℝ × Circle) : LocalSpace :=
  ![R.planarFamily p 0, R.planarFamily p 1, R.commonHeight localHeight p.2]

theorem spatialFamily_contMDiff (localHeight : Fin n → ℝ → ℝ)
    (hm : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => model p.1 i p.2))
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, LocalSpace) ∞
      (R.spatialFamily localHeight) := by
  apply contMDiff_pi_space.mpr
  intro j
  fin_cases j
  · exact (contMDiff_pi_space.mp (R.planarFamily_contMDiff hm hcollar)) 0
  · exact (contMDiff_pi_space.mp (R.planarFamily_contMDiff hm hcollar)) 1
  · exact (R.commonHeight_contMDiff localHeight hh).comp contMDiff_snd


/-- On the common collar the concrete height correction is exactly zero. -/
theorem commonHeight_chart_collar (localHeight : Fin n → ℝ → ℝ) (i : Fin n)
    (s : ℝ) (hs : s ∈ (R.arcs i).chart.source) (hcollar : 3 / 2 ≤ |s|) :
    R.commonHeight localHeight ((R.arcs i).chart s) = D.diagramHeight ((R.arcs i).chart s) := by
  rw [commonHeight, patchHeight,
    patchFamily_chart_apply R.arcs D.diagramHeight _ R.disjoint_arcs i 0 s hs]
  simp only [heightCorrection, cutoff_zero hcollar, zero_mul, add_zero]

theorem commonHeight_off_arcs (localHeight : Fin n → ℝ → ℝ) (x : Circle)
    (hx : ¬ covered R.arcs x) : R.commonHeight localHeight x = D.diagramHeight x := by
  apply patchHeight_eq_base_off_cores
  intro i hcore
  have hi := (R.arcs i).compactCore_subset_target hcore
  apply hx
  refine ⟨i, (R.arcs i).chart.symm x, ?_, (R.arcs i).chart.right_inv hi⟩
  rw [← (R.arcs i).source_eq]
  exact (R.arcs i).chart.map_target hi

theorem spatialFamily_off_arcs (localHeight : Fin n → ℝ → ℝ) (u : ℝ) (x : Circle)
    (hx : ¬ covered R.arcs x) : R.spatialFamily localHeight (u, x) = D.spaceCurve x := by
  unfold spatialFamily
  rw [R.planarFamily_off_arcs u x hx, R.commonHeight_off_arcs localHeight x hx]
  rfl

theorem spatialFamily_chart_collar (localHeight : Fin n → ℝ → ℝ)
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (u : ℝ) (i : Fin n) (s : ℝ) (hs : s ∈ (R.arcs i).chart.source)
    (hc : 3 / 2 ≤ |s|) :
    R.spatialFamily localHeight (u, (R.arcs i).chart s) = D.spaceCurve ((R.arcs i).chart s) := by
  have hs' : s ∈ Ioo (-10 : ℝ) 10 := by rwa [← (R.arcs i).source_eq]
  unfold spatialFamily
  rw [R.planarFamily_chart u i s hs, R.commonHeight_chart_collar localHeight i s hs hc,
    hcollar u beforeTime i s hc, ← R.before_eq i s hs']
  rfl

/-- Disk locality excludes collisions of a changed local core with any source
point outside all designated arcs. In the collar both points belong to the
original actual spatial embedding. -/
theorem spatialFamily_mixed_injective (localHeight : Fin n → ℝ → ℝ)
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (u : ℝ) (hu : |u| ≤ 1 / 4) (i : Fin n) (s : ℝ)
    (hs : s ∈ (R.arcs i).chart.source) (y : Circle) (hy : ¬ covered R.arcs y)
    (he : R.spatialFamily localHeight (u, (R.arcs i).chart s) =
      R.spatialFamily localHeight (u, y)) : (R.arcs i).chart s = y := by
  by_cases hc : 3 / 2 ≤ |s|
  · rw [R.spatialFamily_chart_collar localHeight hcollar u i s hs hc,
      R.spatialFamily_off_arcs localHeight u y hy] at he
    exact D.spaceCurve_injective he
  · have hp : R.planarFamily (u, (R.arcs i).chart s) = R.planarFamily (u, y) := by
      ext k
      fin_cases k
      · exact congrFun he 0
      · exact congrFun he 1
    rw [R.planarFamily_chart u i s hs, R.planarFamily_off_arcs u y hy] at hp
    have hym : D.curve y ∈ R.planeChart '' modelDisk :=
      ⟨model u i s, hdisk u i s hu (le_of_lt (lt_of_not_ge hc)), hp⟩
    exact False.elim (hy (R.no_other_strands y (Or.inl hym)))

/-- Actual global injectivity follows from the proved local spatial geometry,
disk locality, and the original embedding outside the local arcs. -/
theorem spatialFamily_injective (localHeight : Fin n → ℝ → ℝ)
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (hcore : ∀ u i j s t, |u| ≤ 1 / 4 → (i, s) ≠ (j, t) →
      model u i s = model u j t → |s| ≤ 1 ∧ |t| ≤ 1)
    (hlocal : ∀ u, Injective (fun p : Fin n × ℝ =>
      (![model u p.1 p.2 0, model u p.1 p.2 1, localHeight p.1 p.2] : LocalSpace)))
    (u : ℝ) (hu : |u| ≤ 1 / 4) : Injective (fun x => R.spatialFamily localHeight (u, x)) := by
  intro x y he
  change R.spatialFamily localHeight (u, x) = R.spatialFamily localHeight (u, y) at he
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    by_cases hy : covered R.arcs y
    · rcases hy with ⟨j, t, ht, rfl⟩
      have ht' : t ∈ (R.arcs j).chart.source := by rwa [(R.arcs j).source_eq]
      by_cases hp : (i, s) = (j, t)
      · exact congrArg (fun p : Fin n × ℝ => (R.arcs p.1).chart p.2) hp
      · have heplane : model u i s = model u j t := by
          apply R.planeChart.injective
          change R.planeChart (model u i s) = R.planeChart (model u j t)
          rw [← R.planarFamily_chart u i s hs', ← R.planarFamily_chart u j t ht']
          ext k
          fin_cases k
          · exact congrFun he 0
          · exact congrFun he 1
        obtain ⟨hsc, htc⟩ := hcore u i j s t hu hp heplane
        have heheight : localHeight i s = localHeight j t := by
          have hh := congrFun he 2
          change R.commonHeight localHeight ((R.arcs i).chart s) =
            R.commonHeight localHeight ((R.arcs j).chart t) at hh
          rwa [R.commonHeight_chart_core localHeight i s hs' hsc,
            R.commonHeight_chart_core localHeight j t ht' htc] at hh
        have hemodel :
            (![model u i s 0, model u i s 1, localHeight i s] : LocalSpace) =
              ![model u j t 0, model u j t 1, localHeight j t] := by
          rw [heplane, heheight]
        exact False.elim (hp (hlocal u hemodel))
    · exact R.spatialFamily_mixed_injective localHeight hcollar hdisk u hu i s hs' y hy he
  · by_cases hy : covered R.arcs y
    · rcases hy with ⟨i, s, hs, rfl⟩
      have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
      exact (R.spatialFamily_mixed_injective localHeight hcollar hdisk u hu i s hs' x hx he.symm).symm
    · rw [R.spatialFamily_off_arcs localHeight u x hx,
        R.spatialFamily_off_arcs localHeight u y hy] at he
      exact D.spaceCurve_injective he

/-- Pull back a coordinate of the plane through the actual local chart. -/
def planeCoordinate (k : Fin 2) (p : LocalSpace) : ℝ :=
  R.planeChart.symm (PlanarLift.projection p) k

theorem planeCoordinate_smooth (k : Fin 2) : ContDiff ℝ ∞ (R.planeCoordinate k) :=
  (ContinuousLinearMap.proj k : Plane →L[ℝ] ℝ).contDiff.comp
    (R.planeChart.symm.contMDiff.contDiff.comp PlanarLift.projection.contDiff)

@[simp] theorem projection_spatialFamily (localHeight : Fin n → ℝ → ℝ) (p : ℝ × Circle) :
    PlanarLift.projection (R.spatialFamily localHeight p) = R.planarFamily p := by
  ext k
  fin_cases k <;> rfl

theorem planeCoordinate_chart (localHeight : Fin n → ℝ → ℝ) (u : ℝ)
    (i : Fin n) (s : ℝ) (hs : s ∈ (R.arcs i).chart.source) (k : Fin 2) :
    R.planeCoordinate k (R.spatialFamily localHeight (u, (R.arcs i).chart s)) = model u i s k := by
  unfold planeCoordinate
  rw [R.projection_spatialFamily, R.planarFamily_chart u i s hs]
  exact congrFun (R.planeChart.symm_apply_apply (model u i s)) k

/-- A genuinely nonzero scalar observation of a source-chart curve certifies
actual differential regularity of the global spatial family. -/
theorem spatialFamily_regular_of_observable (localHeight : Fin n → ℝ → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, LocalSpace) ∞
      (R.spatialFamily localHeight))
    (u : ℝ) (i : Fin n) (s : ℝ) (hs : s ∈ (R.arcs i).chart.source)
    (observable : LocalSpace → ℝ) (ho : ContDiff ℝ ∞ observable)
    (v : ℝ) (hv : v ≠ 0)
    (hderiv : HasDerivAt (fun t => observable
      (R.spatialFamily localHeight (u, (R.arcs i).chart t))) v s) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun x => R.spatialFamily localHeight (u, x)) ((R.arcs i).chart s) := by
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, LocalSpace) ∞
      (fun x => R.spatialFamily localHeight (u, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hchart : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (R.arcs i).chart s :=
    ((R.arcs i).smooth.contMDiffAt ((R.arcs i).chart.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)
  apply IsDiffImmersionAt.of_comp (hf.mdifferentiable (by simp) _)
    (ho.contMDiff.mdifferentiable (by simp) _)
  exact circle_isDiffImmersionAt_of_hasDerivAt_comp
    ((ho.contMDiff.comp hf).mdifferentiable (by simp) _) hchart hderiv hv

/-- A coordinate derivative in the polynomial template is an actual derivative
of the observable global family along the source chart. -/
theorem planeCoordinate_chart_hasDerivAt (localHeight : Fin n → ℝ → ℝ)
    (u : ℝ) (i : Fin n) (s : ℝ) (hs : s ∈ (R.arcs i).chart.source)
    (k : Fin 2) (v : ℝ) (hd : HasDerivAt (fun t => model u i t k) v s) :
    HasDerivAt (fun t => R.planeCoordinate k
      (R.spatialFamily localHeight (u, (R.arcs i).chart t))) v s := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [(R.arcs i).chart.open_source.mem_nhds hs] with t ht
  exact R.planeCoordinate_chart localHeight u i t ht k

/-- Within the open crossing core, the actual height derivative equals the
prescribed local derivative; this resolves the RI cusp without planar immersion. -/
theorem height_chart_hasDerivAt (localHeight : Fin n → ℝ → ℝ)
    (u : ℝ) (i : Fin n) (s : ℝ) (hs : s ∈ (R.arcs i).chart.source)
    (hcore : |s| < 1) (v : ℝ) (hd : HasDerivAt (localHeight i) v s) :
    HasDerivAt (fun t => R.spatialFamily localHeight (u, (R.arcs i).chart t) 2) v s := by
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ t in 𝓝 s, |t| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hcore
  filter_upwards [(R.arcs i).chart.open_source.mem_nhds hs, hn] with t ht htc
  exact R.commonHeight_chart_core localHeight i t ht htc.le

/-- Outside all designated arcs, the global family agrees with the original
spatial embedding on an actual open neighborhood, including arc boundary points. -/
theorem spatialFamily_eventuallyEq_off_arcs (localHeight : Fin n → ℝ → ℝ)
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (u : ℝ) (x : Circle) (hx : ¬ covered R.arcs x) :
    (fun y => R.spatialFamily localHeight (u, y)) =ᶠ[𝓝 x] D.spaceCurve := by
  have hnot : ∀ i, x ∉ (R.arcs i).compactCore := by
    intro i hi
    have ht := (R.arcs i).compactCore_subset_target hi
    apply hx
    refine ⟨i, (R.arcs i).chart.symm x, ?_, (R.arcs i).chart.right_inv ht⟩
    rw [← (R.arcs i).source_eq]
    exact (R.arcs i).chart.map_target ht
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ (R.arcs i).compactCore :=
    eventually_all.mpr (fun i => (R.arcs i).compactCore_isCompact.isClosed.isOpen_compl.mem_nhds
      (hnot i))
  filter_upwards [hn] with y hy
  have hp := patchFamily_eq_base_off_cores R.arcs D.curve R.planarCorrection
    (R.planarCorrection_zero hcollar) u y hy
  have hh := patchHeight_eq_base_off_cores R.arcs D.diagramHeight localHeight y hy
  change R.planarFamily (u, y) = D.curve y at hp
  change R.commonHeight localHeight y = D.diagramHeight y at hh
  unfold spatialFamily
  rw [hp, hh]
  rfl

theorem spatialFamily_regular_off_arcs (localHeight : Fin n → ℝ → ℝ)
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (u : ℝ) (x : Circle) (hx : ¬ covered R.arcs x) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun y => R.spatialFamily localHeight (u, y)) x :=
  (D.spaceCurve_isDiffImmersionAt x).congr
    (R.spatialFamily_eventuallyEq_off_arcs localHeight hcollar u x hx)

/-- Any endpoint whose local curves are the prescribed templates retains the
canonical initial height at every source point drawn outside the local disk. -/
theorem commonHeight_eq_base_outside (localHeight : Fin n → ℝ → ℝ)
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (curve : Circle → Plane) (u : ℝ) (hu : |u| ≤ 1 / 4)
    (hchart : ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
      curve ((R.arcs i).chart s) = R.planeChart (model u i s))
    (x : Circle) (hx : curve x ∉ R.planeChart '' modelDisk) :
    R.commonHeight localHeight x = D.diagramHeight x := by
  by_cases hc : covered R.arcs x
  · rcases hc with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    apply R.commonHeight_chart_collar localHeight i s hs'
    by_contra hn
    apply hx
    rw [hchart i s hs]
    exact ⟨model u i s, hdisk u i s hu (le_of_lt (lt_of_not_ge hn)), rfl⟩
  · exact R.commonHeight_off_arcs localHeight x hc

/-- Compatibility of the explicitly constructed height follows from the actual
endpoint chart equations, exact local orders, and unchanged exterior crossings.
All hypotheses are planar locality or the elementary local-template facts. -/
theorem commonHeight_compatible_endpoint (localHeight : Fin n → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i))
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (hcore : ∀ u i j s t, |u| ≤ 1 / 4 → (i, s) ≠ (j, t) →
      model u i s = model u j t → |s| ≤ 1 ∧ |t| ≤ 1)
    (horder : ∀ u i j s t, (i, s) ≠ (j, t) → model u i s = model u j t →
      (localHeight i s > localHeight j t ↔ orders i s j t = true))
    (F : Diagram) (u : ℝ) (hu : |u| ≤ 1 / 4)
    (hchart : ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
      F.curve ((R.arcs i).chart s) = R.planeChart (model u i s))
    (hcover : ∀ x, F.curve x ∈ R.planeChart '' modelDisk → covered R.arcs x)
    (hlabels : ∀ i j s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
      ∀ c : OrderedDouble F.curve, c.val = ((R.arcs i).chart s, (R.arcs j).chart t) →
        F.over c = orders i s j t)
    (hextcurve : ∀ x, F.curve x ∉ R.planeChart '' modelDisk → D.curve x = F.curve x)
    (hextover : ∀ (c : OrderedDouble D.curve) (d : OrderedDouble F.curve),
      c.val = d.val → D.curve c.val.1 ∉ R.planeChart '' modelDisk → D.over c = F.over d) :
    CompatibleHeight F (R.commonHeight localHeight) := by
  refine ⟨R.commonHeight_contMDiff localHeight hh, ?_⟩
  intro c
  by_cases hx : F.curve c.val.1 ∈ R.planeChart '' modelDisk
  · have hy : F.curve c.val.2 ∈ R.planeChart '' modelDisk := by rwa [← c.property.2]
    obtain ⟨i, s, hs, hsx⟩ := hcover c.val.1 hx
    obtain ⟨j, t, ht, hty⟩ := hcover c.val.2 hy
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    have ht' : t ∈ (R.arcs j).chart.source := by rwa [(R.arcs j).source_eq]
    have hemodel : model u i s = model u j t := by
      apply R.planeChart.injective
      change R.planeChart (model u i s) = R.planeChart (model u j t)
      rw [← hchart i s hs, ← hchart j t ht, hsx, hty]
      exact c.property.2
    have hp : (i, s) ≠ (j, t) := by
      intro hp
      apply c.property.1
      exact hsx.symm.trans ((congrArg (fun p : Fin n × ℝ => (R.arcs p.1).chart p.2) hp).trans hty)
    obtain ⟨hsc, htc⟩ := hcore u i j s t hu hp hemodel
    have hcval : c.val = ((R.arcs i).chart s, (R.arcs j).chart t) :=
      Prod.ext hsx.symm hty.symm
    rw [hlabels i j s t hs ht c hcval, ← hsx, ← hty,
      R.commonHeight_chart_core localHeight i s hs' hsc,
      R.commonHeight_chart_core localHeight j t ht' htc]
    exact horder u i j s t hp hemodel
  · have hy : F.curve c.val.2 ∉ R.planeChart '' modelDisk := by rwa [← c.property.2]
    rw [R.commonHeight_eq_base_outside localHeight hdisk F.curve u hu hchart c.val.1 hx,
      R.commonHeight_eq_base_outside localHeight hdisk F.curve u hu hchart c.val.2 hy]
    have hdx := hextcurve c.val.1 hx
    have hdy := hextcurve c.val.2 hy
    let d : OrderedDouble D.curve := ⟨c.val, c.property.1, hdx.trans (c.property.2.trans hdy.symm)⟩
    have hdout : D.curve d.val.1 ∉ R.planeChart '' modelDisk := by
      change D.curve c.val.1 ∉ _
      rwa [hdx]
    rw [← hextover d c rfl hdout]
    exact D.diagramHeight_gt_iff_over d

/-- The constructed common height is compatible with the actual initial diagram. -/
theorem commonHeight_compatible_before (localHeight : Fin n → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i))
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (hcore : ∀ u i j s t, |u| ≤ 1 / 4 → (i, s) ≠ (j, t) →
      model u i s = model u j t → |s| ≤ 1 ∧ |t| ≤ 1)
    (horder : ∀ u i j s t, (i, s) ≠ (j, t) → model u i s = model u j t →
      (localHeight i s > localHeight j t ↔ orders i s j t = true)) :
    CompatibleHeight D (R.commonHeight localHeight) := by
  apply R.commonHeight_compatible_endpoint localHeight hh hdisk hcore horder D beforeTime
    (by norm_num [beforeTime]) R.before_eq
    (fun x hx => R.no_other_strands x (Or.inl hx)) R.before_over (fun _ _ => rfl)
  intro c d he _
  have hd : c = d := Subtype.ext he
  rw [hd]

/-- The exact outside-over condition in LocalTangleReplacement supplies endpoint
compatibility on the other side as well. -/
theorem commonHeight_compatible_after (localHeight : Fin n → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i))
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (hcore : ∀ u i j s t, |u| ≤ 1 / 4 → (i, s) ≠ (j, t) →
      model u i s = model u j t → |s| ≤ 1 ∧ |t| ≤ 1)
    (horder : ∀ u i j s t, (i, s) ≠ (j, t) → model u i s = model u j t →
      (localHeight i s > localHeight j t ↔ orders i s j t = true)) :
    CompatibleHeight E (R.commonHeight localHeight) := by
  apply R.commonHeight_compatible_endpoint localHeight hh hdisk hcore horder E afterTime
    (by norm_num [afterTime]) R.after_eq
    (fun x hx => R.no_other_strands x (Or.inr hx)) R.after_over _ R.exterior_over
  intro x hx
  by_contra he
  exact hx (R.change_in_disk x he).2

/-- Rescale the closed isotopy interval to the two fixed template endpoints. -/
def moveTime (t : ℝ) : ℝ := (2 * t - 1) / 4

@[simp] theorem moveTime_zero : moveTime 0 = beforeTime := by norm_num [moveTime, beforeTime]
@[simp] theorem moveTime_one : moveTime 1 = afterTime := by norm_num [moveTime, afterTime]

theorem moveTime_smooth : ContDiff ℝ ∞ moveTime :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 4

theorem moveTime_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |moveTime t| ≤ 1 / 4 := by
  apply abs_le.mpr
  dsimp [moveTime]
  constructor <;> linarith [ht.1, ht.2]

/-- Apply the proved isotopy-extension theorem to the explicitly constructed
family. Every premise here is a local calculation or the previously proved
actual global regularity; no spatial isotopy is assumed. -/
theorem sound_of_geometry (localHeight : Fin n → ℝ → ℝ)
    (hm : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => model p.1 i p.2))
    (hcollar : ∀ u v i s, 3 / 2 ≤ |s| → model u i s = model v i s)
    (hh : ∀ i, ContDiff ℝ ∞ (localHeight i))
    (hdisk : ∀ u i s, |u| ≤ 1 / 4 → |s| ≤ 3 / 2 → model u i s ∈ modelDisk)
    (hcore : ∀ u i j s t, |u| ≤ 1 / 4 → (i, s) ≠ (j, t) →
      model u i s = model u j t → |s| ≤ 1 ∧ |t| ≤ 1)
    (horder : ∀ u i j s t, (i, s) ≠ (j, t) → model u i s = model u j t →
      (localHeight i s > localHeight j t ↔ orders i s j t = true))
    (hlocal : ∀ u, Injective (fun p : Fin n × ℝ =>
      (![model u p.1 p.2 0, model u p.1 p.2 1, localHeight p.1 p.2] : LocalSpace)))
    (hregular : ∀ u x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun y => R.spatialFamily localHeight (u, y)) x) : D.realize = E.realize := by
  have hD := R.commonHeight_compatible_before localHeight hh hdisk hcore horder
  have hE := R.commonHeight_compatible_after localHeight hh hdisk hcore horder
  let F : ℝ × Circle → LocalSpace := fun p => R.spatialFamily localHeight (moveTime p.1, p.2)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, LocalSpace) ∞ F :=
    (R.spatialFamily_contMDiff localHeight hm hcollar hh).comp
      ((moveTime_smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, LocalSpace) ∞ (fun x => F (t, x)) := by
    intro t ht
    have hs : ContMDiff (𝓡 1) 𝓘(ℝ, LocalSpace) ∞ (fun x => F (t, x)) :=
      hF.comp (contMDiff_const.prodMk contMDiff_id)
    have hi := R.spatialFamily_injective localHeight hcollar hdisk hcore hlocal
      (moveTime t) (moveTime_bound ht)
    exact ⟨circle_isImmersion_of_isDiffImmersionAt hs (hregular (moveTime t)),
      (hs.continuous.isClosedEmbedding hi).isEmbedding⟩
  have ha : KnotType.AmbientEquiv (D.realizationWithHeight (R.commonHeight localHeight) hD)
      (E.realizationWithHeight (R.commonHeight localHeight) hE) := by
    apply ambientEquiv_of_chartIsotopy F hF hemb
    · intro x
      rw [Diagram.realizationWithHeight_apply]
      apply congrArg SphereChart.embedding
      change PlanarLift.lift D.curve (R.commonHeight localHeight) x =
        R.spatialFamily localHeight (moveTime 0, x)
      rw [moveTime_zero]
      unfold spatialFamily
      rw [R.planarFamily_before]
      rfl
    · intro x
      rw [Diagram.realizationWithHeight_apply]
      apply congrArg SphereChart.embedding
      change PlanarLift.lift E.curve (R.commonHeight localHeight) x =
        R.spatialFamily localHeight (moveTime 1, x)
      rw [moveTime_one]
      unfold spatialFamily
      rw [R.planarFamily_after]
      rfl
  calc
    D.realize = KnotType.mk (D.realizationWithHeight (R.commonHeight localHeight) hD) :=
      (height_realization_eq_canonical hD).symm
    _ = KnotType.mk (E.realizationWithHeight (R.commonHeight localHeight) hE) :=
      (KnotType.mk_eq_mk_iff _ _).mpr ha
    _ = E.realize := height_realization_eq_canonical hE
end LocalTangleReplacement

/-- The actual affine RI heights are smooth. -/
theorem riHeight_smooth (b : Bool) : ContDiff ℝ ∞ (riHeight b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_id.neg

theorem ri_global_injective {D E : Diagram} (b : Bool)
    (R : LocalTangleReplacement 1 (riTemplate beforeTime) (riTemplate afterTime) (riOver b) D E)
    (u : ℝ) (hu : |u| ≤ 1 / 4) :
    Injective (fun x => R.spatialFamily (fun _ => riHeight b) (u, x)) := by
  apply R.spatialFamily_injective (fun _ => riHeight b)
    (fun u v i _s hs => ri_collar u v i hs)
    (fun _u i _s hu hs => riTemplate_mem_disk hu hs i) _ _ u hu
  · intro u i j s t hu hne he
    apply riTemplate_crossing_core u s t hu _ he
    intro hst
    exact hne (Prod.ext (Subsingleton.elim _ _) hst)
  · intro u p q he
    apply Prod.ext (Subsingleton.elim _ _)
    exact riHeight_injective b (congrFun he 2)

theorem rii_global_injective {D E : Diagram} (b : Bool)
    (R : LocalTangleReplacement 2 (riiTemplate beforeTime) (riiTemplate afterTime) (riiOver b) D E)
    (u : ℝ) (hu : |u| ≤ 1 / 4) :
    Injective (fun x => R.spatialFamily (fun i _ => riiHeight b i) (u, x)) :=
  R.spatialFamily_injective (fun i _ => riiHeight b i)
    (fun u v i _s hs => rii_collar u v i hs)
    (fun _u i _s hu hs => riiTemplate_mem_disk hu hs i)
    riiTemplate_crossing_core (riiSpatial_injective b) u hu

theorem riii_global_injective {D E : Diagram} (rank : Equiv.Perm (Fin 3))
    (R : LocalTangleReplacement 3 (riiiTemplate beforeTime) (riiiTemplate afterTime)
      (riiiOver rank) D E) (u : ℝ) (hu : |u| ≤ 1 / 4) :
    Injective (fun x => R.spatialFamily (fun i _ => riiiHeight rank i) (u, x)) :=
  R.spatialFamily_injective (fun i _ => riiiHeight rank i)
    (fun u v i _s hs => riii_collar u v i hs)
    (fun _u i _s hu hs => riiiTemplate_mem_disk hu hs i)
    riiiTemplate_crossing_core (riiiSpatial_injective rank) u hu

/-- Actual global RI regularity, including its cusp and every attachment boundary. -/
theorem ri_global_regular {D E : Diagram} (b : Bool)
    (R : LocalTangleReplacement 1 (riTemplate beforeTime) (riTemplate afterTime) (riOver b) D E)
    (u : ℝ) (x : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun y => R.spatialFamily (fun _ => riHeight b) (u, y)) x := by
  have hF := R.spatialFamily_contMDiff (fun _ => riHeight b) riTemplate_smooth
    (fun u v i _s hs => ri_collar u v i hs) (fun _ => riHeight_smooth b)
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    by_cases hsmall : |s| < 1
    · apply R.spatialFamily_regular_of_observable (fun _ => riHeight b) hF u i s hs'
        (fun p => p 2) (ContinuousLinearMap.proj 2 : LocalSpace →L[ℝ] ℝ).contDiff
        (if b then -1 else 1)
      · cases b <;> norm_num
      · apply R.height_chart_hasDerivAt (fun _ => riHeight b) u i s hs' hsmall
          (if b then -1 else 1)
        cases b
        · exact hasDerivAt_id s
        · exact (hasDerivAt_id s).neg
    · apply R.spatialFamily_regular_of_observable (fun _ => riHeight b) hF u i s hs'
        (R.planeCoordinate 0) (R.planeCoordinate_smooth 0) (2 * s)
      · intro he
        have hs0 : s = 0 := by linarith
        apply hsmall
        simp [hs0]
      · apply R.planeCoordinate_chart_hasDerivAt (fun _ => riHeight b) u i s hs' 0 (2 * s)
        change HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s
        convert (hasDerivAt_id s).pow 2 using 1 <;> first | rfl | simp
  · exact R.spatialFamily_regular_off_arcs (fun _ => riHeight b)
      (fun u v i _s hs => ri_collar u v i hs) u x hx

/-- Actual global RII regularity comes from the horizontal parameter coordinate. -/
theorem rii_global_regular {D E : Diagram} (b : Bool)
    (R : LocalTangleReplacement 2 (riiTemplate beforeTime) (riiTemplate afterTime) (riiOver b) D E)
    (u : ℝ) (x : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun y => R.spatialFamily (fun i _ => riiHeight b i) (u, y)) x := by
  have hF := R.spatialFamily_contMDiff (fun i _ => riiHeight b i) riiTemplate_smooth
    (fun u v i _s hs => rii_collar u v i hs) (fun _ => contDiff_const)
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    apply R.spatialFamily_regular_of_observable (fun i _ => riiHeight b i) hF u i s hs'
      (R.planeCoordinate 0) (R.planeCoordinate_smooth 0) 1 (by norm_num)
    apply R.planeCoordinate_chart_hasDerivAt (fun i _ => riiHeight b i) u i s hs' 0 1
    have he : (fun t => riiTemplate u i t 0) = id := by
      funext t
      by_cases hi : i = 0 <;> simp [riiTemplate, hi]
    rw [he]
    exact hasDerivAt_id s
  · exact R.spatialFamily_regular_off_arcs (fun i _ => riiHeight b i)
      (fun u v i _s hs => rii_collar u v i hs) u x hx

/-- Actual global RIII regularity uses one unaltered parameter coordinate on each strand. -/
theorem riii_global_regular {D E : Diagram} (rank : Equiv.Perm (Fin 3))
    (R : LocalTangleReplacement 3 (riiiTemplate beforeTime) (riiiTemplate afterTime)
      (riiiOver rank) D E) (u : ℝ) (x : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, LocalSpace)
      (fun y => R.spatialFamily (fun i _ => riiiHeight rank i) (u, y)) x := by
  have hF := R.spatialFamily_contMDiff (fun i _ => riiiHeight rank i) riiiTemplate_smooth
    (fun u v i _s hs => riii_collar u v i hs) (fun _ => contDiff_const)
  by_cases hx : covered R.arcs x
  · rcases hx with ⟨i, s, hs, rfl⟩
    have hs' : s ∈ (R.arcs i).chart.source := by rwa [(R.arcs i).source_eq]
    let k : Fin 2 := if i = 1 then 1 else 0
    apply R.spatialFamily_regular_of_observable (fun i _ => riiiHeight rank i) hF u i s hs'
      (R.planeCoordinate k) (R.planeCoordinate_smooth k) 1 (by norm_num)
    apply R.planeCoordinate_chart_hasDerivAt (fun i _ => riiiHeight rank i) u i s hs' k 1
    have he : (fun t => riiiTemplate u i t k) = id := by
      funext t
      fin_cases i <;> norm_num [riiiTemplate, k]
    rw [he]
    exact hasDerivAt_id s
  · exact R.spatialFamily_regular_off_arcs (fun i _ => riiiHeight rank i)
      (fun u v i _s hs => riii_collar u v i hs) u x hx

/-- The affine RI height realizes precisely either prescribed kink ordering. -/
theorem riHeight_order (b : Bool) (s t : ℝ) (hne : s ≠ t) :
    riHeight b s > riHeight b t ↔ riOver b 0 s 0 t = true := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · have hn : ¬ t < s := not_lt_of_ge hst.le
    cases b <;> simp [riHeight, riOver, hst, hn]
  · have hn : ¬ s < t := not_lt_of_ge hts.le
    cases b <;> simp [riHeight, riOver, hn, hts]

/-- The two constant RII heights realize the same upper strand at both crossings. -/
theorem riiHeight_order (b : Bool) (i j : Fin 2) (s t : ℝ) (hne : i ≠ j) :
    riiHeight b i > riiHeight b j ↔ riiOver b i s j t = true := by
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hne rfl) | (cases b <;> norm_num [riiHeight, riiOver])

/-- The RIII permutation heights realize precisely its three coherent comparisons. -/
theorem riiiHeight_order (rank : Equiv.Perm (Fin 3)) (i j : Fin 3) (s t : ℝ) :
    riiiHeight rank i > riiiHeight rank j ↔ riiiOver rank i s j t = true := by
  simp only [riiiHeight, riiiOver, decide_eq_true_eq, Fin.lt_def]
  exact_mod_cast Iff.rfl

/-- RI crossing localization in the finite-strand parameter space. -/
theorem riTemplate_pair_crossing_core (u : ℝ) (i j : Fin 1) (s t : ℝ)
    (hu : |u| ≤ 1 / 4) (hne : (i, s) ≠ (j, t))
    (he : riTemplate u i s = riTemplate u j t) : |s| ≤ 1 ∧ |t| ≤ 1 := by
  apply riTemplate_crossing_core u s t hu _ he
  intro hst
  exact hne (Prod.ext (Subsingleton.elim _ _) hst)

theorem riHeight_order_at_crossing (b : Bool) (u : ℝ) (i j : Fin 1) (s t : ℝ)
    (hne : (i, s) ≠ (j, t)) (_ : riTemplate u i s = riTemplate u j t) :
    riHeight b s > riHeight b t ↔ riOver b i s j t = true := by
  apply riHeight_order b s t
  intro hst
  exact hne (Prod.ext (Subsingleton.elim _ _) hst)

theorem riiHeight_order_at_crossing (b : Bool) (u : ℝ) (i j : Fin 2) (s t : ℝ)
    (hne : (i, s) ≠ (j, t)) (he : riiTemplate u i s = riiTemplate u j t) :
    riiHeight b i > riiHeight b j ↔ riiOver b i s j t = true := by
  apply riiHeight_order b i j s t
  intro hij
  subst j
  apply hne
  have hst : s = t := by
    have hx := congrFun he 0
    by_cases hi : i = 0 <;> simpa [riiTemplate, hi] using hx
  exact congrArg (fun r : ℝ => (i, r)) hst

/-- The actual independent RI generator preserves the existing smooth S³ knot type. -/
theorem ri_sound {D E : Diagram} (h : I D E) : D.realize = E.realize := by
  rcases h with ⟨b, ⟨R⟩⟩
  apply R.sound_of_geometry (fun _ => riHeight b) riTemplate_smooth
    (fun u v i _s hs => ri_collar u v i hs) (fun _ => riHeight_smooth b)
    (fun _u i _s hu hs => riTemplate_mem_disk hu hs i)
    riTemplate_pair_crossing_core (riHeight_order_at_crossing b) _ (ri_global_regular b R)
  intro u p q he
  apply Prod.ext (Subsingleton.elim _ _)
  exact riHeight_injective b (congrFun he 2)

/-- The actual independent RII generator preserves the existing smooth S³ knot type. -/
theorem rii_sound {D E : Diagram} (h : II D E) : D.realize = E.realize := by
  rcases h with ⟨b, ⟨R⟩⟩
  exact R.sound_of_geometry (fun i _ => riiHeight b i) riiTemplate_smooth
    (fun u v i _s hs => rii_collar u v i hs) (fun _ => contDiff_const)
    (fun _u i _s hu hs => riiTemplate_mem_disk hu hs i)
    riiTemplate_crossing_core (riiHeight_order_at_crossing b) (riiSpatial_injective b)
    (rii_global_regular b R)

/-- The actual independent RIII generator preserves the existing smooth S³ knot type. -/
theorem riii_sound {D E : Diagram} (h : III D E) : D.realize = E.realize := by
  rcases h with ⟨rank, ⟨R⟩⟩
  exact R.sound_of_geometry (fun i _ => riiiHeight rank i) riiiTemplate_smooth
    (fun u v i _s hs => riii_collar u v i hs) (fun _ => contDiff_const)
    (fun _u i _s hu hs => riiiTemplate_mem_disk hu hs i)
    riiiTemplate_crossing_core (fun _u i j s t _hne _he => riiiHeight_order rank i j s t)
    (riiiSpatial_injective rank) (riii_global_regular rank R)
end Reidemeister
end KnotHolonomy.Unknotting.DiagramEquivalence














