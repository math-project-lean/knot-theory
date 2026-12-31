import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneGraphIsotopy

/-!
# Actual relative motion of a regular exterior around a singular core

The planar family is allowed to have arbitrary singularities in an excluded
region. On a compact part of the source, each actual image fibre is either one
regular branch or two transverse branches whose source partners have already
been fixed. Actual inverse charts construct the local velocities.

A smooth partition of unity extends these velocities while vanishing on a
specified disjoint closed planar core. A compact cutoff and the actual ODE flow
produce an ambient diffeotopy which follows the exterior and fixes the core.
No global Diagram, local normal form, ambient extension, or Reidemeister
equivalence is an assumption.

Fixing moving source partners and obtaining the geometric hypotheses from an
arbitrary isolated movie event remain separate tasks.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RelativeTangleStability

open PlaneGraphIsotopy

/-- Actual one- or two-branch geometry at one image fibre. For two branches the
source partners are fixed throughout time. This does not constrain other
image fibres, so an unrelated cusp, tangency or triple point is permitted. -/
def RegularFibreGeometry (F : ℝ × Circle → Plane) (t : ℝ) (a : Circle) : Prop :=
  (IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun x => F (t, x)) a ∧
    ∀ x, F (t, x) = F (t, a) → x = a) ∨
  ∃ b : Circle, a ≠ b ∧ (∀ s, F (s, a) = F (s, b)) ∧
    (∀ x, F (t, x) = F (t, a) → x = a ∨ x = b) ∧
    LinearIndependent ℝ ![angularTangent (fun x => F (t, x)) a,
      angularTangent (fun x => F (t, x)) b]

/-- Local double-branch extension needs only the actual selected fibre, not
global no-triple or fixed-fibre assumptions elsewhere in the movie. -/
theorem exists_local_velocity_at_selected_double
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (t : ℝ) (a b : Circle)
    (heq : ∀ s, F (s, a) = F (s, b))
    (hfibre : ∀ x, F (t, x) = F (t, a) → x = a ∨ x = b)
    (htrans : LinearIndependent ℝ
      ![angularTangent (fun x => F (t, x)) a, angularTangent (fun x => F (t, x)) b]) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ circleTrack F (t, a) ∈ U ∧
      ∃ Z : ℝ × Plane → Plane, ContDiffOn ℝ ∞ Z U ∧
        ∀ p, circleTrack F p ∈ U → Z (circleTrack F p) = circleFamilyVelocity F p := by
  let α := angularBranch F a
  let β := angularBranch F b
  have hα := angularBranch_contDiff hF a
  have hβ := angularBranch_contDiff hF b
  have hc : ∀ s, α (s, 0) = β (s, 0) := by
    intro s
    simpa [α, β, angularBranch, angularTrack] using heq s
  have htr : LinearIndependent ℝ
      ![deriv (fun u => α (t, u)) 0, deriv (fun u => β (t, u)) 0] := by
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
    rcases hfibre x hx with rfl | rfl
    · exact Or.inl hat
    · exact Or.inr hbt
  obtain ⟨W, hW, htW, hpre⟩ := exists_neighborhood_preimage_subset_of_closedMap
    (isClosedMap_compactTrack hF.continuous) (circleTrack F (t, a))
    (Va ∪ Vb) (hVa.union hVb) hcover
  have htU : circleTrack F (t, a) ∈ U := by
    simpa [circleTrack, α, angularBranch, angularTrack] using hcentre
  refine ⟨U ∩ W, hU.inter hW, ⟨htU, htW⟩, Z, hZ.mono inter_subset_left, ?_⟩
  intro p hp
  rcases hpre hp.2 with hpa | hpb
  · obtain ⟨q, hq, rfl⟩ := hpa
    exact (hZa q hq).2.trans (branchVelocity_angular hF a q)
  · obtain ⟨q, hq, rfl⟩ := hpb
    exact (hZb q hq).2.trans (branchVelocity_angular hF b q)

theorem exists_local_velocity_of_regular_fibre
    {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (t : ℝ) (a : Circle) (h : RegularFibreGeometry F t a) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ circleTrack F (t, a) ∈ U ∧
      ∃ Z : ℝ × Plane → Plane, ContDiffOn ℝ ∞ Z U ∧
        ∀ p, circleTrack F p ∈ U → Z (circleTrack F p) = circleFamilyVelocity F p := by
  rcases h with ⟨hreg, huniq⟩ | ⟨b, -, heq, hfibre, htrans⟩
  · exact exists_local_velocity_at_single hF t a hreg huniq
  · exact exists_local_velocity_at_selected_double hF t a b heq hfibre htrans

/-- The exterior track is closed even when the omitted part of the source
contains singularities. The source subset is compact and may have boundary. -/
theorem relative_track_isClosed {F : ℝ × Circle → Plane}
    (hF : Continuous F) {C : Set Circle} (hC : IsCompact C) :
    IsClosed (circleTrack F '' ((univ : Set ℝ) ×ˢ C)) :=
  isClosedMap_compactTrack hF _ (isClosed_univ.prod hC.isClosed)

/-- Construct a smooth compactly supported ambient field which agrees with
the actual exterior velocity and vanishes exactly on the protected core. -/
theorem exists_relative_compact_velocity
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (havoid : ∀ t x, x ∈ C → F (t, x) ∉ B)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Z : ℝ × Plane → Plane, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      (∀ t y, y ∈ B → Z (t, y) = 0) ∧
      ∀ t x, x ∈ C → HasDerivAt (fun s => F (s, x)) (Z (t, F (t, x))) t := by
  let G := circleTrack F
  let u := circleFamilyVelocity F
  let S : Set (ℝ × Plane) := G '' ((univ : Set ℝ) ×ˢ C)
  have hS : IsClosed S := relative_track_isClosed hF.continuous hC
  let T : (ℝ × Plane) → Set Plane := fun y =>
    {z | (∀ p, p.2 ∈ C → G p = y → z = u p) ∧ (y.2 ∈ B → z = 0)}
  have hconv : ∀ y, Convex ℝ (T y) := by
    intro y z hz w hw a b ha hb hab
    constructor
    · intro p hp he
      rw [hz.1 p hp he, hw.1 p hp he, ← add_smul, hab, one_smul]
    · intro hy
      simp only [hz.2 hy, hw.2 hy, smul_zero, add_zero]
  have hlocal : ∀ y : ℝ × Plane, ∃ U ∈ 𝓝 y, ∃ Z : ℝ × Plane → Plane,
      ContMDiffOn 𝓘(ℝ, ℝ × Plane) 𝓘(ℝ, Plane) ∞ Z U ∧ ∀ z ∈ U, Z z ∈ T z := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨U, hU, hpU, Z, hZ, hZu⟩ :=
        exists_local_velocity_of_regular_fibre hF p.1 p.2 (hgeom p.1 p.2 hp.2)
      let V : Set (ℝ × Plane) := U ∩ Prod.snd ⁻¹' Bᶜ
      have hV : IsOpen V := hU.inter (hB.isOpen_compl.preimage continuous_snd)
      have hpV : G p ∈ V := ⟨hpU, havoid p.1 p.2 hp.2⟩
      refine ⟨V, hV.mem_nhds hpV, Z, (hZ.mono inter_subset_left).contMDiffOn, ?_⟩
      intro z hz
      constructor
      · intro q hq hqz
        rw [← hqz]
        exact hZu q (by change G q ∈ U; rw [hqz]; exact hz.1)
      · intro hzB
        exact False.elim (hz.2 hzB)
    · refine ⟨Sᶜ, hS.isOpen_compl.mem_nhds hy, (fun _ => 0), contMDiffOn_const, ?_⟩
      intro z hz
      constructor
      · intro p hp hpz
        exact False.elim (hz ⟨p, ⟨mem_univ _, hp⟩, hpz⟩)
      · intro _
        rfl
  obtain ⟨Y, hYu⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × Plane)) (n := (⊤ : ℕ∞)) hconv hlocal
  have hY : ContDiff ℝ ∞ (Y : (ℝ × Plane) → Plane) := Y.contMDiff.contDiff
  have hmatch : ∀ p, p.2 ∈ C → Y (G p) = u p :=
    fun p hp => (hYu (G p)).1 p hp rfl
  have hcore : ∀ t y, y ∈ B → Y (t, y) = 0 := fun t y hy => (hYu (t, y)).2 hy
  let K : Set (ℝ × Circle) := Icc (0 : ℝ) 1 ×ˢ C
  have hK : IsCompact K := isCompact_Icc.prod hC
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have htrack : IsCompact (G '' K) := hK.image hG
  obtain ⟨L, hL, hLclosed, hCL, _⟩ :=
    exists_compact_closed_between htrack isOpen_univ (subset_univ (G '' K))
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × Plane)
      htrack.isClosed hCL (n := (⊤ : ℕ∞))
  let Z : ℝ × Plane → Plane := fun y => ψ y • Y y
  have hZ : ContDiff ℝ ∞ Z := ψ.contMDiff.contDiff.smul hY
  have hsupp : support Z ⊆ L := by
    intro y hy
    by_contra hyL
    apply hy
    change ψ y • Y y = 0
    rw [hψzero y hyL, zero_smul]
  have hZu : ∀ p, p.2 ∈ C → Z (G p) = u p := by
    intro p hp
    change ψ (G p) • Y (G p) = u p
    rw [hmatch p hp]
    by_cases ht : p.1 ∈ Icc (0 : ℝ) 1
    · have hψ : ψ (G p) = 1 :=
        hψone.self_of_nhdsSet _ (mem_image_of_mem G ⟨ht, hp⟩)
      rw [hψ, one_smul]
    · have hz : u p = 0 := circleVelocity_eq_zero_of_stationary hF hleft hright ht p.2
      rw [hz, smul_zero]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp, ?_, ?_⟩
  · intro t y hy
    change ψ (t, y) • Y (t, y) = 0
    rw [hcore t y hy, smul_zero]
  · intro t x hx
    rw [show Z (t, F (t, x)) = u (t, x) from hZu (t, x) hx]
    exact hasDerivAt_circleFamilyVelocity hF t x

/-- A genuine ambient motion follows the regular exterior while fixing the
entire protected closed core. Singularities inside that core are permitted. -/
theorem exists_relative_planeDiffeotopy
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (havoid : ∀ t x, x ∈ C → F (t, x) ∉ B)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧
      (∀ t : unitInterval, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y ∈ B, Φ (t, y) = y) ∧
      ∀ t : unitInterval, ∀ x ∈ C, Φ (t, F (0, x)) = F ((t : ℝ), x) := by
  obtain ⟨Z, hZ, hcompact, hcore, htraj⟩ :=
    exists_relative_compact_velocity F hF C hC B hB hgeom havoid hleft hright
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hcompact, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hcompact, ?_, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hcompact hy (t : ℝ)
  · intro t y hy
    apply normedTimeDependentFlow_eq_solution Z hZ hcompact (γ := fun _ => y)
    · intro s
      rw [hcore s y hy]
      exact hasDerivAt_const s y
    · rfl
  · intro t x hx
    exact normedTimeDependentFlow_eq_solution Z hZ hcompact (fun s => htraj s x hx) rfl (t : ℝ)

/-- Pulling the original family back by the constructed motion makes the
entire chosen exterior exactly stationary, while retaining the original
curve at every point whose image is inside the protected core. -/
theorem exists_exterior_freezing
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (havoid : ∀ t x, x ∈ C → F (t, x) ∉ B)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
      (∀ t : unitInterval, ∀ x ∈ C,
        (Φ.timeSlice t).symm (F ((t : ℝ), x)) = F (0, x)) ∧
      (∀ t : unitInterval, ∀ x, F ((t : ℝ), x) ∈ B →
        (Φ.timeSlice t).symm (F ((t : ℝ), x)) = F ((t : ℝ), x)) := by
  obtain ⟨Φ, K, hK, hfixed, hcore, hfollow⟩ :=
    exists_relative_planeDiffeotopy F hF C hC B hB hgeom havoid hleft hright
  refine ⟨Φ, ?_, ?_⟩
  · intro t x hx
    rw [← hfollow t x hx, ← TauCeti.Diffeotopy.timeSlice_apply]
    exact (Φ.timeSlice t).symm_apply_apply _
  · intro t x hx
    apply (Φ.timeSlice t).injective
    change Φ.timeSlice t ((Φ.timeSlice t).symm (F ((t : ℝ), x))) =
      Φ.timeSlice t (F ((t : ℝ), x))
    rw [(Φ.timeSlice t).apply_symm_apply]
    exact (hcore t (F ((t : ℝ), x)) hx).symm

end KnotHolonomy.Unknotting.DiagramEquivalence.RelativeTangleStability

