import DR01CartanWithinIntegral

/-!
# Localizing the coefficient homotopy to a chart target

A boundary chart target is an open subset of its closed model domain, hence
need not itself be convex.  The following results retain the target `s ∩ u`
in both the conclusion and the exterior derivative.  Small convex balls are
used only to prove the local assertion, and their derivatives are identified
with the original target derivatives by equality of neighborhood filters.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Local

open Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem extDerivWithin_inter_open {k : ℕ} {s u : Set E}
    (a : E → E [⋀^Fin k]→L[ℝ] F) (hu : IsOpen u) {x : E} (hx : x ∈ u) :
    extDerivWithin a (s ∩ u) x = extDerivWithin a s x := by
  rw [extDerivWithin, extDerivWithin, fderivWithin_inter (hu.mem_nhds hx)]

theorem extDerivWithin_timeProduct_inter_open {k : ℕ} {s u : Set E}
    (a : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] F)
    (hu : IsOpen u) (t : ℝ) {x : E} (hx : x ∈ u) :
    extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ (s ∩ u)) (t, x) =
      extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ s) (t, x) := by
  have heq : Icc (0 : ℝ) 1 ×ˢ (s ∩ u) =
      (Icc (0 : ℝ) 1 ×ˢ s) ∩ (univ ×ˢ u) := by
    ext p
    simp only [mem_prod, mem_inter_iff, mem_univ, true_and, and_assoc]
  rw [heq, extDerivWithin, extDerivWithin,
    fderivWithin_inter ((isOpen_univ.prod hu).mem_nhds ⟨mem_univ t, hx⟩)]

/-- Cartan's integral identity on the original open portion of the model
domain; neither its spatial domain nor its exterior derivative is changed. -/
theorem cartan_integral_inter_open [CompleteSpace F] {s u : Set E}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (hu : IsOpen u) {k : ℕ}
    (a : ℝ × E → (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ (s ∩ u))) {x : E} (hx : x ∈ s ∩ u) :
    extDerivWithin (fun y => ∫ t in (0 : ℝ)..1, timeComponent k (a (t, y))) (s ∩ u) x +
      (∫ t in (0 : ℝ)..1,
        timeComponent (k + 1) (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ (s ∩ u)) (t, x))) =
      spatialComponent (k + 1) (a (1, x)) - spatialComponent (k + 1) (a (0, x)) := by
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx.2)
  have hsub : s ∩ ball x r ⊆ s ∩ u := fun _ hy => ⟨hy.1, hru hy.2⟩
  have hal : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ (s ∩ ball x r)) :=
    ha.mono (prod_mono subset_rfl hsub)
  have hlocal := Within.cartan_integral (hs.inter (convex_ball x r))
    (hus.inter isOpen_ball) a hal (x := x) ⟨hx.1, mem_ball_self hr⟩
  simp_rw [extDerivWithin_timeProduct_inter_open a isOpen_ball _ (mem_ball_self hr)] at hlocal
  rw [extDerivWithin_inter_open _ isOpen_ball (mem_ball_self hr)] at hlocal
  simp_rw [extDerivWithin_timeProduct_inter_open a hu _ hx.2]
  rw [extDerivWithin_inter_open _ hu hx.2]
  exact hlocal

theorem cartan_integral_zero_inter_open [CompleteSpace F] {s u : Set E}
    (hus : UniqueDiffOn ℝ s) (hu : IsOpen u)
    (a : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] F)
    (ha : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1 ×ˢ (s ∩ u))) {x : E} (hx : x ∈ s ∩ u) :
    (∫ t in (0 : ℝ)..1,
      timeComponent 0 (extDerivWithin a (Icc (0 : ℝ) 1 ×ˢ (s ∩ u)) (t, x))) =
      spatialComponent 0 (a (1, x)) - spatialComponent 0 (a (0, x)) :=
  Within.cartan_integral_zero (hus.inter hu) a ha hx

section Smoothness

universe v
variable {X Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiffOn_timeIntegral_inter_open {s u : Set X}
    (hs : Convex ℝ s) (hus : UniqueDiffOn ℝ s) (hu : IsOpen u) (h : X → ℝ → Y)
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) ((s ∩ u) ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (timeIntegral h) (s ∩ u) := by
  intro x hx
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx.2)
  have hsub : s ∩ ball x r ⊆ s ∩ u := fun _ hy => ⟨hy.1, hru hy.2⟩
  have hhl : ContDiffOn ℝ ∞ (Function.uncurry h) ((s ∩ ball x r) ×ˢ Icc (0 : ℝ) 1) :=
    hh.mono (prod_mono hsub subset_rfl)
  have hlocal := contDiffOn_timeIntegral_infty (hs.inter (convex_ball x r))
    (hus.inter isOpen_ball) h hhl x ⟨hx.1, mem_ball_self hr⟩
  apply hlocal.mono_of_mem_nhdsWithin
  exact inter_mem (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr))

end Smoothness

#print axioms cartan_integral_inter_open
#print axioms cartan_integral_zero_inter_open
#print axioms contDiffOn_timeIntegral_inter_open

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Local
