import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneGraphIsotopy
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Ambient motion of proper real immersed arcs with fixed fibres

The polynomial tails prove properness of the actual time-preserving track. Actual single
and transverse double branch charts then extend the time velocity. The final cutoff is
chosen inside a prescribed open target set, so the constructed ambient flow fixes its
complement. No compact source, global Diagram, or ambient extension is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RealArcGraphIsotopy
open PlaneGraphIsotopy

/-- The actual time-preserving track of a real-source planar family. -/
def track (F : ℝ × ℝ → Plane) (p : ℝ × ℝ) : ℝ × Plane := (p.1, F p)

/-- The fixed cusp polynomial outside the source region where changes occur. -/
def polynomialTail (s : ℝ) : Plane := ![s ^ 2, s ^ 3]

/-- Polynomial tails make the full real-source track proper, although neither its source
nor the real time axis is compact. -/
theorem isProperMap_track {F : ℝ × ℝ → Plane} (hF : Continuous F)
    (htail : ∀ t s, 2 ≤ |s| → F (t, s) = polynomialTail s) : IsProperMap (track F) := by
  have hG : Continuous (track F) := continuous_fst.prodMk hF
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hG, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := |B| + 2
  have hsub : track F ⁻¹' K ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro ⟨t, s⟩ hp
    have hb : ‖track F (t, s)‖ ≤ B := hB _ hp
    have ht : |t| ≤ B := (norm_fst_le (track F (t, s))).trans hb
    have hs : |s| ≤ R := by
      by_cases hsmall : |s| < 2
      · dsimp [R]
        linarith [abs_nonneg B]
      · have heval : ‖F (t, s) 0‖ ≤ B :=
          (norm_le_pi_norm (F (t, s)) 0).trans ((norm_snd_le (track F (t, s))).trans hb)
        rw [htail t s (le_of_not_gt hsmall)] at heval
        simp only [polynomialTail, Matrix.cons_val_zero, Real.norm_eq_abs, abs_sq] at heval
        dsimp [R]
        nlinarith [sq_abs s, abs_nonneg s, le_abs_self B]
    exact ⟨abs_le.mp (ht.trans (by dsimp [R]; linarith [le_abs_self B])), abs_le.mp hs⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hK.isClosed.preimage hG) hsub

theorem isClosedMap_track {F : ℝ × ℝ → Plane} (hF : Continuous F)
    (htail : ∀ t s, 2 ≤ |s| → F (t, s) = polynomialTail s) : IsClosedMap (track F) :=
  (isProperMap_track hF htail).isClosedMap

/-- Actual geometric regularity of all real-source branches and fibres. -/
structure RegularFamily (F : ℝ × ℝ → Plane) : Prop where
  regular : ∀ t s, deriv (fun u ↦ F (t, u)) s ≠ 0
  noTriple : ∀ t x y z, F (t, x) = F (t, y) → F (t, x) = F (t, z) →
    x = y ∨ x = z ∨ y = z
  transverse : ∀ t x y, x ≠ y → F (t, x) = F (t, y) →
    LinearIndependent ℝ ![deriv (fun u ↦ F (t, u)) x, deriv (fun u ↦ F (t, u)) y]

/-- Translation into a source chart centred at an actual real point. -/
def sourceShift (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + a)
def shiftedBranch (F : ℝ × ℝ → Plane) (a : ℝ) := F ∘ sourceShift a

theorem sourceShift_isOpenMap (a : ℝ) : IsOpenMap (sourceShift a) :=
  IsOpenMap.id.prodMap (Homeomorph.addRight a).isOpenMap

theorem shiftedBranch_contDiff {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    ContDiff ℝ ∞ (shiftedBranch F a) := hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

theorem branchVelocity_shifted {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F)
    (a : ℝ) (p : ℝ × ℝ) :
    branchVelocity (shiftedBranch F a) p = branchVelocity F (sourceShift a p) :=
  (branchVelocity_hasDerivAt (shiftedBranch_contDiff hF a) p.1 p.2).unique
    (branchVelocity_hasDerivAt hF p.1 (p.2 + a))

theorem shiftedBranch_deriv {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F) (t a : ℝ) :
    deriv (fun u ↦ shiftedBranch F a (t, u)) 0 = deriv (fun u ↦ F (t, u)) a := by
  have hs : ContDiff ℝ ∞ (fun u ↦ F (t, u)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hd := (hs.differentiable (by simp) a).hasDerivAt
  have hd' : HasDerivAt (fun u ↦ F (t, u)) (deriv (fun u ↦ F (t, u)) a) (id (0 : ℝ) + a) := by
    simpa only [id_eq, zero_add] using hd
  have hh := hd'.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const a)
  simpa only [shiftedBranch, sourceShift, Function.comp_def, id_eq, one_smul] using hh.deriv

/-- The proper track excludes all additional nearby source preimages at a double fibre. -/
theorem exists_local_velocity_at_double {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F) (hclosed : IsClosedMap (track F))
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (hreg : RegularFamily F) (t a b : ℝ) (hab : a ≠ b) (heq : F (t, a) = F (t, b)) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ track F (t, a) ∈ U ∧ ∃ Z : ℝ × Plane → Plane,
      ContDiffOn ℝ ∞ Z U ∧ ∀ p, track F p ∈ U → Z (track F p) = branchVelocity F p := by
  let α := shiftedBranch F a
  let β := shiftedBranch F b
  have hα := shiftedBranch_contDiff hF a
  have hβ := shiftedBranch_contDiff hF b
  have hc : ∀ s, α (s, 0) = β (s, 0) := by
    intro s
    simpa [α, β, shiftedBranch, sourceShift] using (hfibre t s a b).mp heq
  have htr : LinearIndependent ℝ ![deriv (fun u ↦ α (t, u)) 0, deriv (fun u ↦ β (t, u)) 0] := by
    simpa only [α, β, shiftedBranch_deriv hF] using hreg.transverse t a b hab heq
  obtain ⟨Ua, Ub, hUa, hUb, hta, htb, U, hU, hcentre, Z, hZ, hZa, hZb⟩ :=
    exists_doubleBranch_velocity_extension hα hβ hc t htr
  let Va := sourceShift a '' Ua
  let Vb := sourceShift b '' Ub
  have hVa : IsOpen Va := sourceShift_isOpenMap a Ua hUa
  have hVb : IsOpen Vb := sourceShift_isOpenMap b Ub hUb
  have hat : (t, a) ∈ Va := ⟨(t, 0), hta, by simp [sourceShift]⟩
  have hbt : (t, b) ∈ Vb := ⟨(t, 0), htb, by simp [sourceShift]⟩
  have hcover : ∀ p, track F p = track F (t, a) → p ∈ Va ∪ Vb := by
    rintro ⟨s, x⟩ hp
    have hs : s = t := congrArg Prod.fst hp
    subst s
    have hx : F (t, x) = F (t, a) := congrArg Prod.snd hp
    rcases hreg.noTriple t a b x heq hx.symm with hbad | hax | hbx
    · exact (hab hbad).elim
    · subst x
      exact Or.inl hat
    · subst x
      exact Or.inr hbt
  obtain ⟨W, hW, htW, hpre⟩ := exists_neighborhood_preimage_subset_of_closedMap
    hclosed (track F (t, a)) (Va ∪ Vb) (hVa.union hVb) hcover
  have htU : track F (t, a) ∈ U := by
    simpa [track, α, shiftedBranch, sourceShift] using hcentre
  refine ⟨U ∩ W, hU.inter hW, ⟨htU, htW⟩, Z, hZ.mono inter_subset_left, ?_⟩
  intro p hp
  rcases hpre hp.2 with hpa | hpb
  · obtain ⟨q, hq, rfl⟩ := hpa
    exact (hZa q hq).2.trans (branchVelocity_shifted hF a q)
  · obtain ⟨q, hq, rfl⟩ := hpb
    exact (hZb q hq).2.trans (branchVelocity_shifted hF b q)

/-- A unique regular source point is handled by a genuine immersion chart of the track. -/
theorem exists_local_velocity_at_single {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F) (hclosed : IsClosedMap (track F))
    (hreg : RegularFamily F) (t a : ℝ)
    (hunique : ∀ x, F (t, x) = F (t, a) → x = a) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧ track F (t, a) ∈ U ∧ ∃ Z : ℝ × Plane → Plane,
      ContDiffOn ℝ ∞ Z U ∧ ∀ p, track F p ∈ U → Z (track F p) = branchVelocity F p := by
  have hi : Injective (fderiv ℝ (fun u ↦ F (t, u)) a) := by
    intro u v huv
    apply sub_eq_zero.mp
    have hs : (u - v) • deriv (fun s ↦ F (t, s)) a = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (by simpa only [fderiv_eq_smul_deriv] using huv)
    exact (smul_eq_zero.mp hs).resolve_right (hreg.regular t a)
  have himm := parameterTrack_isImmersionAt_of_injective_slice_fderiv hF t a hi
  obtain ⟨V, hV, htp, U, hU, htpU, Z, hZ, hZu⟩ :=
    exists_local_immersion_velocity_extension (contDiff_fst.prodMk hF)
      (branchVelocity F) (branchVelocity_contDiff hF) (t, a) himm
  have hcover : ∀ p, track F p = track F (t, a) → p ∈ V := by
    rintro ⟨s, x⟩ hp
    have hs : s = t := congrArg Prod.fst hp
    subst s
    have hx : x = a := hunique x (congrArg Prod.snd hp)
    subst x
    exact htp
  obtain ⟨W, hW, htW, hpre⟩ := exists_neighborhood_preimage_subset_of_closedMap
    hclosed (track F (t, a)) V hV hcover
  exact ⟨U ∩ W, hU.inter hW, ⟨htpU, htW⟩, Z, hZ.mono inter_subset_left,
    fun p hp ↦ (hZu p (hpre hp.2)).2⟩

/-- The actual closed immersed graph has a globally smooth velocity extension, constructed
from its single and transverse double charts by a smooth partition of unity. -/
theorem exists_velocity_extension_of_closed_track {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F) (hclosed : IsClosedMap (track F)) (hreg : RegularFamily F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y)) :
    ∃ Y : ℝ × Plane → Plane, ContDiff ℝ ∞ Y ∧ ∀ p, Y (track F p) = branchVelocity F p := by
  let G := track F
  let u := branchVelocity F
  let T : (ℝ × Plane) → Set Plane := fun y ↦ {z | ∀ x, G x = y → z = u x}
  have hconv : ∀ y, Convex ℝ (T y) := by
    intro y z hz w hw a b ha hb hab x hx
    rw [hz x hx, hw x hx, ← add_smul, hab, one_smul]
  have hlocal : ∀ y : ℝ × Plane, ∃ U ∈ 𝓝 y, ∃ Z : ℝ × Plane → Plane,
      ContMDiffOn 𝓘(ℝ, ℝ × Plane) 𝓘(ℝ, Plane) ∞ Z U ∧ ∀ z ∈ U, Z z ∈ T z := by
    intro y
    by_cases hy : y ∈ range G
    · obtain ⟨⟨t, a⟩, rfl⟩ := hy
      have hloc : ∃ U : Set (ℝ × Plane), IsOpen U ∧ track F (t, a) ∈ U ∧
          ∃ Z : ℝ × Plane → Plane, ContDiffOn ℝ ∞ Z U ∧
            ∀ p, track F p ∈ U → Z (track F p) = branchVelocity F p := by
        by_cases hb : ∃ b, a ≠ b ∧ F (t, a) = F (t, b)
        · obtain ⟨b, hab, heq⟩ := hb
          exact exists_local_velocity_at_double hF hclosed hfibre hreg t a b hab heq
        · have hunique : ∀ x, F (t, x) = F (t, a) → x = a := by
            intro x hx
            by_contra hxa
            exact hb ⟨x, Ne.symm hxa, hx.symm⟩
          exact exists_local_velocity_at_single hF hclosed hreg t a hunique
      obtain ⟨U, hU, hpU, Z, hZ, hZu⟩ := hloc
      refine ⟨U, hU.mem_nhds hpU, Z, hZ.contMDiffOn, ?_⟩
      intro z hz x hx
      rw [← hx]
      exact hZu x (by change G x ∈ U; rw [hx]; exact hz)
    · refine ⟨(range G)ᶜ, hclosed.isClosed_range.isOpen_compl.mem_nhds hy,
        (fun _ ↦ 0), contMDiffOn_const, ?_⟩
      intro z hz x hx
      exact False.elim (hz ⟨x, hx⟩)
  obtain ⟨Y, hYu⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × Plane)) (n := (⊤ : ℕ∞)) hconv hlocal
  exact ⟨Y, Y.contMDiff.contDiff, fun p ↦ hYu (G p) p rfl⟩

/-- Time stationarity makes the actual time derivative vanish outside the closed movie interval. -/
theorem branchVelocity_eq_zero_of_stationary {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F)
    (hleft : ∀ t, t ≤ 0 → ∀ s, F (t, s) = F (0, s))
    (hright : ∀ t, 1 ≤ t → ∀ s, F (t, s) = F (1, s))
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (s : ℝ) : branchVelocity F (t, s) = 0 := by
  have hd := branchVelocity_hasDerivAt hF t s
  rcases not_and_or.mp ht with hneg | hpos
  · have ht0 : t < 0 := lt_of_not_ge hneg
    have heq : (fun u ↦ F (u, s)) =ᶠ[𝓝 t] (fun _ ↦ F (0, s)) := by
      filter_upwards [Iio_mem_nhds ht0] with u hu
      exact hleft u hu.le s
    exact hd.unique ((hasDerivAt_const t (F (0, s))).congr_of_eventuallyEq heq)
  · have ht1 : 1 < t := lt_of_not_ge hpos
    have heq : (fun u ↦ F (u, s)) =ᶠ[𝓝 t] (fun _ ↦ F (1, s)) := by
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      exact hright u hu.le s
    exact hd.unique ((hasDerivAt_const t (F (1, s))).congr_of_eventuallyEq heq)

/-- A stationary source point has zero actual time derivative at every time. -/
theorem branchVelocity_eq_zero_of_fixed_source {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F) (s : ℝ) (hfixed : ∀ t, F (t, s) = F (0, s)) (t : ℝ) :
    branchVelocity F (t, s) = 0 := by
  have hd := branchVelocity_hasDerivAt hF t s
  have heq : (fun u ↦ F (u, s)) = (fun _ ↦ F (0, s)) := funext hfixed
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const t (F (0, s)))

/-- Actual source and time stationarity permit a compact ambient cutoff inside any prescribed
open set containing the complete active track. The resulting field still agrees with the
actual time derivative at every source point and every real time. -/
theorem exists_supported_fixed_fibre_velocity {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F)
    (htail : ∀ t s, 2 ≤ |s| → F (t, s) = polynomialTail s)
    (hreg : RegularFamily F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (hleft : ∀ t, t ≤ 0 → ∀ s, F (t, s) = F (0, s))
    (hright : ∀ t, 1 ≤ t → ∀ s, F (t, s) = F (1, s))
    (r : ℝ) (U : Set Plane) (hU : IsOpen U)
    (hfixed : ∀ t s, r ≤ |s| → F (t, s) = F (0, s))
    (hactive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, F (t, s) ∈ U) :
    ∃ Z : ℝ × Plane → Plane, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      tsupport Z ⊆ (univ : Set ℝ) ×ˢ U ∧
      ∀ t s, HasDerivAt (fun u ↦ F (u, s)) (Z (t, F (t, s))) t := by
  obtain ⟨Y, hY, hmatch⟩ := exists_velocity_extension_of_closed_track hF
    (isClosedMap_track hF.continuous htail) hreg hfibre
  let G := track F
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have hC : IsCompact (G '' K) := hK.image hG
  have hCU : G '' K ⊆ (univ : Set ℝ) ×ˢ U := by
    rintro _ ⟨⟨t, s⟩, hp, rfl⟩
    exact ⟨mem_univ _, hactive t hp.1 s hp.2⟩
  obtain ⟨L, hL, hLclosed, hCL, hLU⟩ :=
    exists_compact_closed_between hC (isOpen_univ.prod hU) hCU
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
  have htsupp : tsupport Z ⊆ L := closure_minimal hsupp hLclosed
  have hZu : ∀ p, Z (G p) = branchVelocity F p := by
    intro p
    change ψ (G p) • Y (G p) = branchVelocity F p
    rw [hmatch p]
    by_cases hp : p ∈ K
    · have hψ : ψ (G p) = 1 := hψone.self_of_nhdsSet _ (mem_image_of_mem G hp)
      rw [hψ, one_smul]
    · have hu0 : branchVelocity F p = 0 := by
        by_cases ht : p.1 ∈ Icc (0 : ℝ) 1
        · have hs : r ≤ |p.2| := le_of_not_gt (fun hh ↦ hp ⟨ht, abs_le.mp hh.le⟩)
          exact branchVelocity_eq_zero_of_fixed_source hF p.2 (fun t ↦ hfixed t p.2 hs) p.1
        · exact branchVelocity_eq_zero_of_stationary hF hleft hright ht p.2
      rw [hu0, smul_zero]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp,
    htsupp.trans hLU, ?_⟩
  intro t s
  rw [show Z (t, F (t, s)) = branchVelocity F (t, s) from hZu (t, s)]
  exact branchVelocity_hasDerivAt hF t s

/-- Actual compactly supported plane motion, supported inside the chosen open target set,
carrying the whole real-source family at its original time. -/
theorem exists_planeDiffeotopy_of_fixed_fibres {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F)
    (htail : ∀ t s, 2 ≤ |s| → F (t, s) = polynomialTail s)
    (hreg : RegularFamily F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (hleft : ∀ t, t ≤ 0 → ∀ s, F (t, s) = F (0, s))
    (hright : ∀ t, 1 ≤ t → ∀ s, F (t, s) = F (1, s))
    (r : ℝ) (U : Set Plane) (hU : IsOpen U)
    (hfixed : ∀ t s, r ≤ |s| → F (t, s) = F (0, s))
    (hactive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, F (t, s) ∈ U) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ K → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ U → Φ (t, y) = y) ∧
      ∀ (t : unitInterval) (s : ℝ), Φ (t, F (0, s)) = F ((t : ℝ), s) := by
  obtain ⟨Z, hZ, hc, hsupp, htraj⟩ :=
    exists_supported_fixed_fibre_velocity hF htail hreg hfibre hleft hright r U hU hfixed hactive
  have hKU : normedTimeFlowSupport Z ⊆ U := by
    rintro y ⟨p, hp, rfl⟩
    exact (hsupp hp).2
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hc, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hc, hKU, ?_, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hc hy (t : ℝ)
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hc (fun hm ↦ hy (hKU hm)) (t : ℝ)
  · intro t s
    exact normedTimeDependentFlow_eq_solution Z hZ hc (fun u ↦ htraj u s) rfl (t : ℝ)
end KnotHolonomy.Unknotting.DiagramEquivalence.RealArcGraphIsotopy