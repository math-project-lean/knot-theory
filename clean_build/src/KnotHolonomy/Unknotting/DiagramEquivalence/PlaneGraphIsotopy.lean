import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Actual ambient motion of planar immersed graphs with fixed fibres

A genuine inverse-function-theorem chart extends the velocities of two moving transverse
branches simultaneously. Actual single-branch charts and closed-track neighborhood control
cover all fibres. A smooth partition of unity and compact cutoff construct the ambient field;
its actual ODE flow carries the whole stationary family pointwise with the original time.

Fixed fibre incidence is geometric input, not a Reidemeister or ambient-motion conclusion.
Over/under preservation is not claimed here; it is a separate endpoint condition when
turning the resulting curve motion into a full diagram PlanarMotion.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlaneGraphIsotopy

/-- Actual time derivative of a smooth two-variable planar branch. -/
def branchVelocity (a : ℝ × ℝ → Plane) (p : ℝ × ℝ) : Plane :=
  fderiv ℝ a p (1, 0)

theorem branchVelocity_contDiff {a : ℝ × ℝ → Plane} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (branchVelocity a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem branchVelocity_hasDerivAt {a : ℝ × ℝ → Plane} (ha : ContDiff ℝ ∞ a)
    (t u : ℝ) : HasDerivAt (fun s ↦ a (s, u)) (branchVelocity a (t, u)) t := by
  exact (ha.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))

/-- Equality of the actual branch centres for all time forces equality of their velocities. -/
theorem branchVelocity_base_eq {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (heq : ∀ t, a (t, 0) = b (t, 0)) (t : ℝ) :
    branchVelocity a (t, 0) = branchVelocity b (t, 0) := by
  have hfun : (fun s ↦ a (s, 0)) = (fun s ↦ b (s, 0)) := funext heq
  have hda := branchVelocity_hasDerivAt ha t 0
  rw [hfun] at hda
  exact hda.unique (branchVelocity_hasDerivAt hb t 0)

/-- Actual coordinates adapted to the two moving branches. -/
def doubleBranchMap (a b : ℝ × ℝ → Plane) (p : ℝ × (ℝ × ℝ)) : ℝ × Plane :=
  (p.1, a (p.1, p.2.1) + b (p.1, p.2.2) - a (p.1, 0))

theorem doubleBranchMap_contDiff {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (doubleBranchMap a b) :=
  contDiff_fst.prodMk (((ha.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
    (hb.comp (contDiff_fst.prodMk contDiff_snd.snd))).sub
      (ha.comp (contDiff_fst.prodMk contDiff_const)))

@[simp]
theorem doubleBranchMap_first (a b : ℝ × ℝ → Plane) (heq : ∀ t, a (t, 0) = b (t, 0))
    (t u : ℝ) : doubleBranchMap a b (t, (u, 0)) = (t, a (t, u)) := by
  simp [doubleBranchMap, heq]

@[simp]
theorem doubleBranchMap_second (a b : ℝ × ℝ → Plane) (t u : ℝ) :
    doubleBranchMap a b (t, (0, u)) = (t, b (t, u)) := by
  simp [doubleBranchMap, add_sub_cancel_left]

private theorem independent_pair_smul_eq_zero {a b : Plane}
    (hi : LinearIndependent ℝ ![a, b]) {u v : ℝ} (h : u • a + v • b = 0) : u = 0 ∧ v = 0 := by
  have hc : (![u, v] : Fin 2 → ℝ) = 0 := hi.fintypeLinearCombination_injective (by
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using h)
  exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1⟩

/-- Transverse branch tangents make the full time-preserving derivative invertible. -/
theorem doubleBranchMap_fderiv_injective {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (heq : ∀ t, a (t, 0) = b (t, 0))
    (t : ℝ) (htrans : LinearIndependent ℝ
      ![deriv (fun u ↦ a (t, u)) 0, deriv (fun u ↦ b (t, u)) 0]) :
    Injective (fderiv ℝ (doubleBranchMap a b) (t, (0, 0))) := by
  let D := fderiv ℝ (doubleBranchMap a b) (t, (0, 0))
  have hs := doubleBranchMap_contDiff ha hb
  have hd := (hs.differentiable (by simp) (t, (0, 0))).hasFDerivAt
  have hclock : ∀ p : ℝ × (ℝ × ℝ), (D p).1 = p.1 := by
    have hh := hd.fst.unique (hasFDerivAt_fst (p := (t, (0, 0))))
    intro p
    exact congrArg (fun L ↦ L p) hh
  have hfirst : D (0, (1, 0)) = (0, deriv (fun u ↦ a (t, u)) 0) := by
    have hh := hd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
    have hh' : HasDerivAt (fun u ↦ (t, a (t, u))) (D (0, (1, 0))) 0 := by
      simpa only [D, Function.comp_def, id_eq, doubleBranchMap_first a b heq] using hh
    exact hh'.unique ((hasDerivAt_const (0 : ℝ) t).prodMk
      ((ha.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasDerivAt)
  have hsecond : D (0, (0, 1)) = (0, deriv (fun u ↦ b (t, u)) 0) := by
    have hh := hd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))))
    have hh' : HasDerivAt (fun u ↦ (t, b (t, u))) (D (0, (0, 1))) 0 := by
      simpa only [D, Function.comp_def, id_eq, doubleBranchMap_second] using hh
    exact hh'.unique ((hasDerivAt_const (0 : ℝ) t).prodMk
      ((hb.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasDerivAt)
  have hkernel : ∀ p, D p = 0 → p = 0 := by
    rintro ⟨s, u, v⟩ hp
    have hs0 : s = 0 := by
      have hc := hclock (s, (u, v))
      rw [hp] at hc
      exact hc.symm
    subst s
    have hpv : D (0, (u, v)) = u • D (0, (1, 0)) + v • D (0, (0, 1)) := by
      have hv : ((0 : ℝ), (u, v)) = u • (0, (1, (0 : ℝ))) + v • (0, (0, (1 : ℝ))) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul]
    rw [hpv, hfirst, hsecond] at hp
    have hplane : u • deriv (fun u ↦ a (t, u)) 0 + v • deriv (fun u ↦ b (t, u)) 0 = 0 :=
      congrArg Prod.snd hp
    obtain ⟨hu, hv⟩ := independent_pair_smul_eq_zero htrans hplane
    simp [hu, hv]
  intro p q hpq
  apply sub_eq_zero.mp
  apply hkernel
  rw [map_sub, hpq, sub_self]

/-- The two-branch chart is constructed from actual transversality by the inverse function theorem. -/
theorem exists_doubleBranch_chart {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (heq : ∀ t, a (t, 0) = b (t, 0))
    (t : ℝ) (htrans : LinearIndependent ℝ
      ![deriv (fun u ↦ a (t, u)) 0, deriv (fun u ↦ b (t, u)) 0]) :
    ∃ e : OpenPartialHomeomorph (ℝ × (ℝ × ℝ)) (ℝ × Plane),
      (∀ p, e p = doubleBranchMap a b p) ∧ (t, (0, 0)) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ (doubleBranchMap a b) (t, (0, 0))
  have hi : Injective D := doubleBranchMap_fderiv_injective ha hb heq t htrans
  have hdim : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ (ℝ × Plane) := by
    simp [Plane, Module.finrank_prod]
  let L : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × Plane) :=
    (LinearMap.linearEquivOfInjective D.toLinearMap hi hdim).toContinuousLinearEquiv
  have hD : HasFDerivAt (doubleBranchMap a b) (L : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × Plane))
      (t, (0, 0)) := by
    change HasFDerivAt (doubleBranchMap a b) D (t, (0, 0))
    exact ((doubleBranchMap_contDiff ha hb).differentiable (by simp) _).hasFDerivAt
  exact exists_smooth_inverse_chart (doubleBranchMap_contDiff ha hb) L hD

/-- Coordinate formula for the genuine simultaneous velocity extension. -/
def doubleBranchVelocity (a b : ℝ × ℝ → Plane) (p : ℝ × (ℝ × ℝ)) : Plane :=
  branchVelocity a (p.1, p.2.1) + branchVelocity b (p.1, p.2.2) - branchVelocity a (p.1, 0)

theorem doubleBranchVelocity_contDiff {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (doubleBranchVelocity a b) :=
  (((branchVelocity_contDiff ha).comp (contDiff_fst.prodMk contDiff_snd.fst)).add
    ((branchVelocity_contDiff hb).comp (contDiff_fst.prodMk contDiff_snd.snd))).sub
      ((branchVelocity_contDiff ha).comp (contDiff_fst.prodMk contDiff_const))

/-- Two transverse moving branches with the same centre for all time admit one actual
smooth ambient velocity field on a common neighborhood, agreeing with both derivatives. -/
theorem exists_doubleBranch_velocity_extension {a b : ℝ × ℝ → Plane}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (heq : ∀ t, a (t, 0) = b (t, 0))
    (t : ℝ) (htrans : LinearIndependent ℝ
      ![deriv (fun u ↦ a (t, u)) 0, deriv (fun u ↦ b (t, u)) 0]) :
    ∃ Ua Ub : Set (ℝ × ℝ), IsOpen Ua ∧ IsOpen Ub ∧ (t, 0) ∈ Ua ∧ (t, 0) ∈ Ub ∧
      ∃ U : Set (ℝ × Plane), IsOpen U ∧ (t, a (t, 0)) ∈ U ∧ ∃ Z : ℝ × Plane → Plane,
        ContDiffOn ℝ ∞ Z U ∧
        (∀ p ∈ Ua, (p.1, a p) ∈ U ∧ Z (p.1, a p) = branchVelocity a p) ∧
        (∀ p ∈ Ub, (p.1, b p) ∈ U ∧ Z (p.1, b p) = branchVelocity b p) := by
  obtain ⟨e, he, het, hes, hei⟩ := exists_doubleBranch_chart ha hb heq t htrans
  let Ua : Set (ℝ × ℝ) := (fun p ↦ (p.1, (p.2, (0 : ℝ)))) ⁻¹' e.source
  let Ub : Set (ℝ × ℝ) := (fun p ↦ (p.1, ((0 : ℝ), p.2))) ⁻¹' e.source
  let Z : ℝ × Plane → Plane := doubleBranchVelocity a b ∘ e.symm
  refine ⟨Ua, Ub, e.open_source.preimage (by fun_prop), e.open_source.preimage (by fun_prop),
    het, het, e.target, e.open_target, ?_, Z,
    (doubleBranchVelocity_contDiff ha hb).comp_contDiffOn hei, ?_, ?_⟩
  · simpa only [he, doubleBranchMap_first a b heq] using e.map_source het
  · rintro ⟨s, u⟩ hp
    have hep : e (s, (u, 0)) = (s, a (s, u)) := (he _).trans (doubleBranchMap_first a b heq s u)
    have hinv : e.symm (s, a (s, u)) = (s, (u, 0)) := by rw [← hep]; exact e.left_inv hp
    refine ⟨hep ▸ e.map_source hp, ?_⟩
    simp [Z, Function.comp_apply, hinv, doubleBranchVelocity, branchVelocity_base_eq ha hb heq s]
  · rintro ⟨s, u⟩ hp
    have hep : e (s, (0, u)) = (s, b (s, u)) := (he _).trans (doubleBranchMap_second a b s u)
    have hinv : e.symm (s, b (s, u)) = (s, (0, u)) := by rw [← hep]; exact e.left_inv hp
    refine ⟨hep ▸ e.map_source hp, ?_⟩
    simp [Z, Function.comp_apply, hinv, doubleBranchVelocity, add_sub_cancel_left]

/-- The track of a continuous compact-source family is a closed map even at double points. -/
theorem isClosedMap_compactTrack
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {F : P × X → Y} (hF : Continuous F) :
    IsClosedMap (fun p : P × X ↦ (p.1, F p)) := by
  intro C hC
  let S : Set ((P × Y) × X) := {q | (q.1.1, q.2) ∈ C ∧ F (q.1.1, q.2) = q.1.2}
  have hS : IsClosed S :=
    (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (isClosed_eq (hF.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd)
  have heq : (fun p : P × X ↦ (p.1, F p)) '' C = Prod.fst '' S := by
    ext q
    constructor
    · rintro ⟨⟨p, x⟩, hx, rfl⟩
      exact ⟨((p, F (p, x)), x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨p, y⟩, x⟩, ⟨hx, hxy⟩, rfl⟩
      exact ⟨(p, x), hx, Prod.ext rfl hxy⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

/-- A neighborhood of a whole fibre of a closed map controls every nearby preimage. -/
theorem exists_neighborhood_preimage_subset_of_closedMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedMap f) (y : Y) (V : Set X) (hV : IsOpen V)
    (hfibre : ∀ x, f x = y → x ∈ V) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ f ⁻¹' U ⊆ V := by
  refine ⟨(f '' Vᶜ)ᶜ, (hf _ hV.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (hfibre x hxy)
  · intro x hx
    by_contra hnot
    exact hx ⟨x, hnot, rfl⟩

/-- Fixed geometric fibres force the actual time velocity to be single-valued at crossings. -/
theorem circleVelocity_eq_of_fixed_fibres
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    {t : ℝ} {x y : Circle} (hxy : F (t, x) = F (t, y)) :
    circleFamilyVelocity F (t, x) = circleFamilyVelocity F (t, y) := by
  have hfun : (fun s ↦ F (s, x)) = (fun s ↦ F (s, y)) :=
    funext fun s ↦ (hfibre t s x y).mp hxy
  have hx := hasDerivAt_circleFamilyVelocity hF t x
  rw [hfun] at hx
  exact hx.unique (hasDerivAt_circleFamilyVelocity hF t y)

/-- One actual immersion chart extends a prescribed smooth velocity along its source branch. -/
theorem exists_local_immersion_velocity_extension
    {A E V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → E} (hf : ContDiff ℝ ∞ f) (u : A → V) (hu : ContDiff ℝ ∞ u) (a : A)
    (h : Manifold.IsImmersionAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ f a) :
    ∃ W : Set A, IsOpen W ∧ a ∈ W ∧ ∃ U : Set E, IsOpen U ∧ f a ∈ U ∧ ∃ Z : E → V,
      ContDiffOn ℝ ∞ Z U ∧ ∀ x ∈ W, f x ∈ U ∧ Z (f x) = u x := by
  let d := h.domChart.extend 𝓘(ℝ, A)
  let c := h.codChart
  let r : E → A := fun y ↦ (h.equiv.symm (c y)).1
  have ha : a ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have hnormal (x : A) (hx : x ∈ h.domChart.source) : c (f x) = h.equiv (d x, 0) := by
    have hx' : x ∈ d.source := by simpa only [d, OpenPartialHomeomorph.extend_source] using hx
    have hw := h.writtenInCharts (d.map_source hx')
    change (h.codChart.extend 𝓘(ℝ, E)) (f (d.symm (d x))) = h.equiv (d x, 0) at hw
    rw [d.left_inv hx'] at hw
    exact hw
  have hr_image (x : A) (hx : x ∈ h.domChart.source) : r (f x) = d x := by
    dsimp only [r]
    rw [hnormal x hx, h.equiv.symm_apply_apply]
  have hc : ContDiffOn ℝ ∞ c c.source :=
    (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contDiffOn
  have hr : ContDiffOn ℝ ∞ r c.source := (h.equiv.symm.contDiff.comp_contDiffOn hc).fst
  have hds : ContDiffOn ℝ ∞ d.symm d.target := by
    have hs := contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
    have hs' : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ d.symm d.target := by
      simpa only [d, OpenPartialHomeomorph.extend_target'] using hs
    exact hs'.contDiffOn
  have hfaC : f a ∈ c.source := h.mem_codChart_source
  have hrtarget : r ⁻¹' d.target ∈ 𝓝 (f a) := by
    apply (hr.continuousOn.continuousAt (c.open_source.mem_nhds hfaC)).preimage_mem_nhds
    apply h.domChart.isOpen_extend_target.mem_nhds
    rw [hr_image a h.mem_domChart_source]
    exact d.map_source ha
  obtain ⟨U, hUN, hU, haU⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_source.mem_nhds hfaC) hrtarget)
  let W : Set A := d.source ∩ f ⁻¹' U
  let Z : E → V := u ∘ d.symm ∘ r
  refine ⟨W, h.domChart.isOpen_extend_source.inter (hU.preimage hf.continuous), ⟨ha, haU⟩,
    U, hU, haU, Z, ?_, ?_⟩
  · exact (hu.comp_contDiffOn hds).comp (hr.mono (fun _ hy ↦ (hUN hy).1))
      (fun _ hy ↦ (hUN hy).2)
  · intro x hx
    refine ⟨hx.2, ?_⟩
    have hx' : x ∈ h.domChart.source := by
      simpa only [d, OpenPartialHomeomorph.extend_source] using hx.1
    change u (d.symm (r (f x))) = u x
    rw [hr_image x hx']
    exact congrArg u (d.left_inv hx.1)

/-- The actual time-preserving planar track. -/
def circleTrack (F : ℝ × Circle → Plane) (p : ℝ × Circle) : ℝ × Plane := (p.1, F p)

/-- An angular source chart, used only on neighborhoods selected by actual inverse charts. -/
def angularTrack (a : Circle) (p : ℝ × ℝ) : ℝ × Circle := (p.1, a * Circle.exp p.2)

theorem angularTrack_contMDiff (a : Circle) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (angularTrack a) :=
  contDiff_fst.contMDiff.prodMk
    (contMDiff_const.mul (contMDiff_circleExp.comp contDiff_snd.contMDiff))

theorem angularTrack_isOpenMap (a : Circle) : IsOpenMap (angularTrack a) := by
  have ha : IsOpenMap (fun u : ℝ ↦ a * Circle.exp u) :=
    (Homeomorph.mulLeft a).isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap
  exact IsOpenMap.id.prodMap ha

def angularBranch (F : ℝ × Circle → Plane) (a : Circle) : ℝ × ℝ → Plane := F ∘ angularTrack a

theorem angularBranch_contDiff {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) (a : Circle) :
    ContDiff ℝ ∞ (angularBranch F a) := (hF.comp (angularTrack_contMDiff a)).contDiff

theorem branchVelocity_angular {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) (a : Circle) (p : ℝ × ℝ) :
    branchVelocity (angularBranch F a) p = circleFamilyVelocity F (angularTrack a p) :=
  (branchVelocity_hasDerivAt (angularBranch_contDiff hF a) p.1 p.2).unique
    (hasDerivAt_circleFamilyVelocity hF p.1 (a * Circle.exp p.2))

/-- A real transverse double point admits a local ambient velocity extension accounting for
all nearby source points. Closedness of the actual compact-source track rules out extra branches. -/
theorem exists_local_velocity_at_double
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (t : ℝ) (a b : Circle) (hab : a ≠ b) (heq : F (t, a) = F (t, b))
    (hno : ∀ x y z, F (t, x) = F (t, y) → F (t, x) = F (t, z) → x = y ∨ x = z ∨ y = z)
    (htrans : LinearIndependent ℝ
      ![angularTangent (fun x ↦ F (t, x)) a, angularTangent (fun x ↦ F (t, x)) b]) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ circleTrack F (t, a) ∈ U ∧ ∃ Z : ℝ × Plane → Plane,
      ContDiffOn ℝ ∞ Z U ∧
      ∀ p, circleTrack F p ∈ U → Z (circleTrack F p) = circleFamilyVelocity F p := by
  let α := angularBranch F a
  let β := angularBranch F b
  have hα := angularBranch_contDiff hF a
  have hβ := angularBranch_contDiff hF b
  have hc : ∀ s, α (s, 0) = β (s, 0) := by
    intro s
    simpa [α, β, angularBranch, angularTrack] using (hfibre t s a b).mp heq
  have htr : LinearIndependent ℝ ![deriv (fun u ↦ α (t, u)) 0, deriv (fun u ↦ β (t, u)) 0] := by
    simpa only [α, β, angularBranch, angularTrack, Function.comp_def, angularTangent] using htrans
  obtain ⟨Ua, Ub, hUa, hUb, hta, htb, U, hU, hcentre, Z, hZ, hZa, hZb⟩ :=
    exists_doubleBranch_velocity_extension hα hβ hc t htr
  let Va : Set (ℝ × Circle) := angularTrack a '' Ua
  let Vb : Set (ℝ × Circle) := angularTrack b '' Ub
  have hVa : IsOpen Va := angularTrack_isOpenMap a Ua hUa
  have hVb : IsOpen Vb := angularTrack_isOpenMap b Ub hUb
  have hat : (t, a) ∈ Va := ⟨(t, 0), hta, by simp [angularTrack]⟩
  have hbt : (t, b) ∈ Vb := ⟨(t, 0), htb, by simp [angularTrack]⟩
  have hcover : ∀ p, circleTrack F p = circleTrack F (t, a) → p ∈ Va ∪ Vb := by
    rintro ⟨s, x⟩ hp
    have hs : s = t := congrArg Prod.fst hp
    subst s
    have hx : F (t, x) = F (t, a) := congrArg Prod.snd hp
    rcases hno a b x heq hx.symm with hbad | hax | hbx
    · exact False.elim (hab hbad)
    · subst x
      exact Or.inl hat
    · subst x
      exact Or.inr hbt
  obtain ⟨W, hW, htW, hpre⟩ := exists_neighborhood_preimage_subset_of_closedMap
    (isClosedMap_compactTrack hF.continuous) (circleTrack F (t, a)) (Va ∪ Vb) (hVa.union hVb) hcover
  have htU : circleTrack F (t, a) ∈ U := by
    simpa [circleTrack, α, angularBranch, angularTrack] using hcentre
  refine ⟨U ∩ W, hU.inter hW, ⟨htU, htW⟩, Z, hZ.mono inter_subset_left, ?_⟩
  intro p hp
  rcases hpre hp.2 with hpa | hpb
  · obtain ⟨q, hq, rfl⟩ := hpa
    exact (hZa q hq).2.trans (branchVelocity_angular hF a q)
  · obtain ⟨q, hq, rfl⟩ := hpb
    exact (hZb q hq).2.trans (branchVelocity_angular hF b q)

/-- A regular point with a unique planar preimage has a local ambient velocity extension
accounting for every nearby source point, using a genuine source stereographic chart. -/
theorem exists_local_velocity_at_single
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (t : ℝ) (a : Circle)
    (hreg : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun x ↦ F (t, x)) a)
    (hunique : ∀ x, F (t, x) = F (t, a) → x = a) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ circleTrack F (t, a) ∈ U ∧ ∃ Z : ℝ × Plane → Plane,
      ContDiffOn ℝ ∞ Z U ∧
      ∀ p, circleTrack F p ∈ U → Z (circleTrack F p) = circleFamilyVelocity F p := by
  let A := EuclideanSpace ℝ (Fin 1)
  let c : OpenPartialHomeomorph Circle A := chartAt A a
  have ha : a ∈ c.source := mem_chart_source A a
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hct : c.target = univ := by
    change (stereographic' (E := ℂ) 1 (-a)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  let κ : ℝ × A → ℝ × Circle := fun p ↦ (p.1, c.symm p.2)
  have hκ : ContMDiff 𝓘(ℝ, ℝ × A) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ κ :=
    contDiff_fst.contMDiff.prodMk (hcs.comp contDiff_snd.contMDiff)
  let g : ℝ × A → Plane := F ∘ κ
  have hg : ContDiff ℝ ∞ g := (hF.comp hκ).contDiff
  have hbase : Injective (fderiv ℝ (fun u ↦ g (t, u)) (c a)) := by
    have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c a) :=
      IsDiffImmersionAt.of_injective_of_finiteDimensional
        ((mdifferentiable_chart (I := 𝓡 1) a).symm.mfderiv_injective (c.map_source ha))
    have hb : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun x ↦ F (t, x)) (c.symm (c a)) := by
      simpa only [c.left_inv ha] using hreg
    have hd := hb.comp hci
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c a)).symm.injective
    apply hd.mfderiv_injective
    simpa only [g, κ, Function.comp_def, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g (t, c a))).symm huv
  let u : ℝ × A → Plane := circleFamilyVelocity F ∘ κ
  have hu : ContDiff ℝ ∞ u := ((contMDiff_circleFamilyVelocity hF).comp hκ).contDiff
  have himm := parameterTrack_isImmersionAt_of_injective_slice_fderiv hg t (c a) hbase
  obtain ⟨V, hV, htp, U, hU, htpU, Z, hZ, hZu⟩ :=
    exists_local_immersion_velocity_extension (contDiff_fst.prodMk hg) u hu (t, c a) himm
  have hcOpen : IsOpenMap c.symm := by
    intro S hS
    exact c.isOpen_image_symm_of_subset_target hS (by rw [hct]; exact subset_univ _)
  have hκOpen : IsOpenMap κ := IsOpenMap.id.prodMap hcOpen
  have hVa : (t, a) ∈ κ '' V := ⟨(t, c a), htp, by simp [κ, c.left_inv ha]⟩
  have hcover : ∀ p, circleTrack F p = circleTrack F (t, a) → p ∈ κ '' V := by
    rintro ⟨s, x⟩ hp
    have hs : s = t := congrArg Prod.fst hp
    subst s
    have hx : x = a := hunique x (congrArg Prod.snd hp)
    subst x
    exact hVa
  obtain ⟨W, hW, htW, hpre⟩ := exists_neighborhood_preimage_subset_of_closedMap
    (isClosedMap_compactTrack hF.continuous) (circleTrack F (t, a)) (κ '' V) (hκOpen V hV) hcover
  have htU : circleTrack F (t, a) ∈ U := by
    simpa [circleTrack, g, κ, c.left_inv ha] using htpU
  refine ⟨U ∩ W, hU.inter hW, ⟨htU, htW⟩, Z, hZ.mono inter_subset_left, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hpre hp.2
  exact (hZu q hq).2

/-- Stationarity of the actual source family makes its actual velocity vanish outside time I. -/
theorem circleVelocity_eq_zero_of_stationary
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x))
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (x : Circle) : circleFamilyVelocity F (t, x) = 0 := by
  have hd := hasDerivAt_circleFamilyVelocity hF t x
  rcases not_and_or.mp ht with hneg | hpos
  · have ht0 : t < 0 := lt_of_not_ge hneg
    have heq : (fun s ↦ F (s, x)) =ᶠ[𝓝 t] (fun _ ↦ F (0, x)) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact hleft s hs.le x
    exact hd.unique ((hasDerivAt_const t (F (0, x))).congr_of_eventuallyEq heq)
  · have ht1 : 1 < t := lt_of_not_ge hpos
    have heq : (fun s ↦ F (s, x)) =ᶠ[𝓝 t] (fun _ ↦ F (1, x)) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      exact hright s hs.le x
    exact hd.unique ((hasDerivAt_const t (F (1, x))).congr_of_eventuallyEq heq)

/-- Actual regular diagram geometry and fixed fibres construct a local ambient velocity
at every point of the immersed track, including its double-point locus. -/
theorem exists_local_fixed_fibre_velocity
    (D : ℝ → Diagram)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle ↦ (D p.1).curve p.2))
    (hfibre : ∀ t s x y, (D t).curve x = (D t).curve y ↔ (D s).curve x = (D s).curve y)
    (p : ℝ × Circle) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ (p.1, (D p.1).curve p.2) ∈ U ∧
      ∃ Z : ℝ × Plane → Plane, ContDiffOn ℝ ∞ Z U ∧
        ∀ q, (q.1, (D q.1).curve q.2) ∈ U →
          Z (q.1, (D q.1).curve q.2) = circleFamilyVelocity (fun r ↦ (D r.1).curve r.2) q := by
  rcases p with ⟨t, a⟩
  let F : ℝ × Circle → Plane := fun p ↦ (D p.1).curve p.2
  by_cases hb : ∃ b, a ≠ b ∧ (D t).curve a = (D t).curve b
  · obtain ⟨b, hab, heq⟩ := hb
    exact exists_local_velocity_at_double hF hfibre t a b hab heq (D t).noTriple
      ((D t).transverse ⟨(a, b), hab, heq⟩)
  · have hunique : ∀ x, F (t, x) = F (t, a) → x = a := by
      intro x hx
      by_contra hxa
      exact hb ⟨x, Ne.symm hxa, hx.symm⟩
    exact exists_local_velocity_at_single hF t a ((D t).regular a) hunique

/-- The complete immersed track has a genuinely constructed compactly supported smooth
ambient time-dependent field. Fixed fibre incidence is geometric input, not ambient motion. -/
theorem exists_compactlySupported_fixed_fibre_velocity
    (D : ℝ → Diagram)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle ↦ (D p.1).curve p.2))
    (hfibre : ∀ t s x y, (D t).curve x = (D t).curve y ↔ (D s).curve x = (D s).curve y)
    (hleft : ∀ t, t ≤ 0 → (D t).curve = (D 0).curve)
    (hright : ∀ t, 1 ≤ t → (D t).curve = (D 1).curve) :
    ∃ Z : ℝ × Plane → Plane, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      ∀ (t : ℝ) (x : Circle),
        HasDerivAt (fun s ↦ (D s).curve x) (Z (t, (D t).curve x)) t := by
  let F : ℝ × Circle → Plane := fun p ↦ (D p.1).curve p.2
  let G := circleTrack F
  let u := circleFamilyVelocity F
  have hclosed : IsClosed (range G) := (isClosedMap_compactTrack hF.continuous).isClosed_range
  let T : (ℝ × Plane) → Set Plane := fun y ↦ {z | ∀ x, G x = y → z = u x}
  have hconv : ∀ y, Convex ℝ (T y) := by
    intro y z hz w hw a b ha hb hab x hx
    rw [hz x hx, hw x hx, ← add_smul, hab, one_smul]
  have hlocal : ∀ y : ℝ × Plane, ∃ U ∈ 𝓝 y, ∃ Z : ℝ × Plane → Plane,
      ContMDiffOn 𝓘(ℝ, ℝ × Plane) 𝓘(ℝ, Plane) ∞ Z U ∧ ∀ z ∈ U, Z z ∈ T z := by
    intro y
    by_cases hy : y ∈ range G
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨U, hU, hpU, Z, hZ, hZu⟩ := exists_local_fixed_fibre_velocity D hF hfibre p
      refine ⟨U, hU.mem_nhds hpU, Z, hZ.contMDiffOn, ?_⟩
      intro z hz x hx
      rw [← hx]
      exact hZu x (by change G x ∈ U; rw [hx]; exact hz)
    · refine ⟨(range G)ᶜ, hclosed.isOpen_compl.mem_nhds hy,
        (fun _ ↦ 0), contMDiffOn_const, ?_⟩
      intro z hz x hx
      exact False.elim (hz ⟨x, hx⟩)
  obtain ⟨Y, hYu⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × Plane)) (n := (⊤ : ℕ∞)) hconv hlocal
  have hY : ContDiff ℝ ∞ (Y : (ℝ × Plane) → Plane) := Y.contMDiff.contDiff
  have hmatch : ∀ p, Y (G p) = u p := fun p ↦ hYu (G p) p rfl
  let K : Set (ℝ × Circle) := Icc (0 : ℝ) 1 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have hC : IsCompact (G '' K) := hK.image hG
  obtain ⟨L, hL, hLclosed, hCL, _⟩ :=
    exists_compact_closed_between hC isOpen_univ (subset_univ (G '' K))
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × Plane)
      hC.isClosed hCL (n := (⊤ : ℕ∞))
  let Z : ℝ × Plane → Plane := fun y ↦ ψ y • Y y
  have hZ : ContDiff ℝ ∞ Z := ψ.contMDiff.contDiff.smul hY
  have hsupp : support Z ⊆ L := by
    intro y hy
    by_contra hyL
    apply hy
    change ψ y • Y y = 0
    rw [hψzero y hyL, zero_smul]
  have hZu : ∀ p, Z (G p) = u p := by
    intro p
    change ψ (G p) • Y (G p) = u p
    rw [hmatch p]
    by_cases hp : p ∈ K
    · have hψ : ψ (G p) = 1 := hψone.self_of_nhdsSet _ (mem_image_of_mem G hp)
      rw [hψ, one_smul]
    · have hu0 : u p = 0 := circleVelocity_eq_zero_of_stationary hF
        (fun t ht x ↦ congrFun (hleft t ht) x) (fun t ht x ↦ congrFun (hright t ht) x)
        (by simpa [K] using hp) p.2
      rw [hu0, smul_zero]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp, ?_⟩
  intro t x
  have heq : Z (t, (D t).curve x) = u (t, x) := hZu (t, x)
  rw [heq]
  exact hasDerivAt_circleFamilyVelocity hF t x

/-- A stationary smooth family of actual regular diagrams with time-independent fibres is
carried pointwise by a genuine compactly supported ambient plane diffeotopy. No Reidemeister
conclusion or ambient extension field occurs among the assumptions. -/
theorem exists_planeDiffeotopy_of_fixed_fibres
    (D : ℝ → Diagram)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle ↦ (D p.1).curve p.2))
    (hfibre : ∀ t s x y, (D t).curve x = (D t).curve y ↔ (D s).curve x = (D s).curve y)
    (hleft : ∀ t, t ≤ 0 → (D t).curve = (D 0).curve)
    (hright : ∀ t, 1 ≤ t → (D t).curve = (D 1).curve) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧ (∀ (t : unitInterval) (y : Plane), y ∉ K → Φ (t, y) = y) ∧
        ∀ (t : unitInterval) (x : Circle), Φ (t, (D 0).curve x) = (D (t : ℝ)).curve x := by
  obtain ⟨Z, hZ, hc, htraj⟩ := exists_compactlySupported_fixed_fibre_velocity D hF hfibre hleft hright
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hc, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hc, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hc hy (t : ℝ)
  · intro t x
    exact normedTimeDependentFlow_eq_solution Z hZ hc (fun s ↦ htraj s x) rfl (t : ℝ)

/-- In particular, the final actual plane diffeomorphism carries the original diagram curve
to the final diagram curve with the source parametrization unchanged. -/
theorem exists_plane_endpoint_diffeotopy_of_fixed_fibres
    (D : ℝ → Diagram)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle ↦ (D p.1).curve p.2))
    (hfibre : ∀ t s x y, (D t).curve x = (D t).curve y ↔ (D s).curve x = (D s).curve y)
    (hleft : ∀ t, t ≤ 0 → (D t).curve = (D 0).curve)
    (hright : ∀ t, 1 ≤ t → (D t).curve = (D 1).curve) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∀ x : Circle,
      Φ.final ((D 0).curve x) = (D 1).curve x := by
  obtain ⟨Φ, K, hK, hfix, hmove⟩ := exists_planeDiffeotopy_of_fixed_fibres D hF hfibre hleft hright
  refine ⟨Φ, ?_⟩
  intro x
  simpa [TauCeti.Diffeotopy.final_apply] using hmove 1 x

end KnotHolonomy.Unknotting.DiagramEquivalence.PlaneGraphIsotopy






