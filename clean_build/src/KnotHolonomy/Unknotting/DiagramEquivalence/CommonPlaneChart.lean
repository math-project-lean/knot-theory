import KnotHolonomy.Unknotting.DiagramEquivalence.DiffeomorphismGermExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneChartCore

/-!
# One common global plane chart and actual supported parameter motions

The zero-time raw chart germ extends to a single global coordinate chart.
The actual spacetime core supplies one jointly smooth supported motion in its
output coordinates. Conjugating that actual motion by the fixed chart gives
identity-starting ambient motions of the original plane. The common chart
itself is never asserted to be an ambient isotopy or a free diagram move.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CommonPlaneChart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convert only the spatial input of a genuine spacetime chart by one fixed CLE. -/
def spacetimeInput (J : E ≃L[ℝ] F) : (ℝ × F) ≃L[ℝ] (ℝ × E) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr J.symm

@[simp] theorem spacetimeInput_apply (J : E ≃L[ℝ] F) (p : ℝ × F) :
    spacetimeInput J p = (p.1, J.symm p.2) := rfl

/-- Conjugation by a fixed global chart, applied to the actual parameter family. -/
def conjugateFamily (g : E ≃ₘ[ℝ] F) (ρ : ℝ → F ≃ₘ[ℝ] F) (t : ℝ) : E ≃ₘ[ℝ] E :=
  (g.trans (ρ t)).trans g.symm

@[simp] theorem conjugateFamily_apply (g : E ≃ₘ[ℝ] F) (ρ : ℝ → F ≃ₘ[ℝ] F) (t : ℝ) (x : E) :
    conjugateFamily g ρ t x = g.symm (ρ t (g x)) := rfl

theorem conjugateFamily_contDiff (g : E ≃ₘ[ℝ] F) (ρ : ℝ → F ≃ₘ[ℝ] F)
    (hρ : ContDiff ℝ ∞ (fun p : ℝ × F => ρ p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × E => conjugateFamily g ρ p.1 p.2) :=
  g.symm.contDiff.comp (hρ.comp (contDiff_fst.prodMk (g.contDiff.comp contDiff_snd)))

theorem conjugateFamily_inverse_contDiff (g : E ≃ₘ[ℝ] F) (ρ : ℝ → F ≃ₘ[ℝ] F)
    (hρi : ContDiff ℝ ∞ (fun p : ℝ × F => (ρ p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × E => (conjugateFamily g ρ p.1).symm p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × E => g.symm ((ρ p.1).symm (g p.2)))
  exact g.symm.contDiff.comp (hρi.comp (contDiff_fst.prodMk (g.contDiff.comp contDiff_snd)))

/-- Conjugating an actual ambient diffeotopy across possibly different model
spaces is an actual identity-starting ambient diffeotopy. -/
def conjugateDiffeotopy (g : E ≃ₘ[ℝ] F) (Φ : TauCeti.Diffeotopy 𝓘(ℝ, F) ∞ F) :
    TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E := by
  let G : (unitInterval × E) ≃ₘ⟮(𝓡∂ 1).prod 𝓘(ℝ, E), (𝓡∂ 1).prod 𝓘(ℝ, F)⟯ (unitInterval × F) := {
    toEquiv := (Equiv.refl unitInterval).prodCongr g.toEquiv
    contMDiff_toFun := contMDiff_fst.prodMk (g.contMDiff.comp contMDiff_snd)
    contMDiff_invFun := contMDiff_fst.prodMk (g.symm.contMDiff.comp contMDiff_snd) }
  refine {
    toDiffeomorph := G.trans (Φ.toDiffeomorph.trans G.symm)
    fst_apply := ?_
    snd_apply_zero' := ?_ }
  · intro p
    change (Φ.toDiffeomorph (p.1, g p.2)).1 = p.1
    exact Φ.fst_apply _
  · intro x
    change g.symm (Φ (0, g x)) = x
    rw [Φ.apply_zero, g.symm_apply_apply]

@[simp] theorem conjugateDiffeotopy_apply (g : E ≃ₘ[ℝ] F)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, F) ∞ F) (s : unitInterval) (x : E) :
    conjugateDiffeotopy g Φ (s, x) = g.symm (Φ (s, g x)) := rfl

@[simp] theorem conjugateDiffeotopy_final (g : E ≃ₘ[ℝ] F)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, F) ∞ F) (x : E) :
    (conjugateDiffeotopy g Φ).final x = g.symm (Φ.final (g x)) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A genuine smooth local chart between different finite-dimensional normed
spaces extends to a global chart using an exact fixed linear conversion. -/
theorem exists_global_germ_between (P : OpenPartialHomeomorph E F)
    (hP : ContDiffOn ℝ ∞ P P.source) (hPi : ContDiffOn ℝ ∞ P.symm P.target)
    (h0 : (0 : E) ∈ P.source) (J : E ≃L[ℝ] F) :
    ∃ g : E ≃ₘ[ℝ] F, (g : E → F) =ᶠ[𝓝 (0 : E)] P := by
  let B := J.symm.toHomeomorph.toOpenPartialHomeomorph.trans P
  have hB : ContDiffOn ℝ ∞ B B.source :=
    hP.comp J.symm.contDiff.contDiffOn (fun x hx => hx.2)
  have hBi : ContDiffOn ℝ ∞ B.symm B.target := by
    change ContDiffOn ℝ ∞ (fun y => J (P.symm y)) B.target
    exact J.contDiff.comp_contDiffOn (hPi.mono (fun y hy => hy.1))
  have hB0 : (0 : F) ∈ B.source := by
    change (0 : F) ∈ (univ : Set F) ∧ J.symm 0 ∈ P.source
    simpa using h0
  obtain ⟨gF, hgF⟩ := DiffeomorphismGermExtension.exists_global_diffeomorph_germ B hB hBi hB0
  refine ⟨J.toDiffeomorph.trans gF, ?_⟩
  have hJ : Tendsto J (𝓝 (0 : E)) (𝓝 (0 : F)) := by simpa using J.continuous.tendsto 0
  filter_upwards [hJ.eventually hgF] with x hx
  change gF (J x) = P (J.symm (J x)) at hx
  change gF (J x) = P x
  simpa only [J.symm_apply_apply] using hx

omit [FiniteDimensional ℝ E] in
/-- One common global coordinate chart and one actual supported parameter
family normalize a genuine raw chart family on a uniform small source ball.
All raw source guards are retained; no common chart or desired move is assumed. -/
theorem exists_common_chart_from_core
    (P : ℝ → OpenPartialHomeomorph E F)
    (hP0 : ContDiffOn ℝ ∞ (P 0) (P 0).source)
    (hPi0 : ContDiffOn ℝ ∞ (P 0).symm (P 0).target)
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ p ∈ A.source, (A p).1 = p.1)
    (hsource0 : (0, 0) ∈ A.source) (hA0 : A (0, 0) = (0, 0))
    (hraw : ∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ (A p).2 = P p.1 p.2)
    (U : Set E) (hU : IsOpen U) (hU0 : (0 : E) ∈ U) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∃ (e : F ≃ₘ[ℝ] E) (Ψ : ℝ → E ≃ₘ[ℝ] E) (K : Set E),
      e 0 = 0 ∧ IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Ψ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (Ψ p.1).symm p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t x, x ∉ K → Ψ t x = x) ∧
      (∀ t, |t| < ε → ∀ x, ‖x‖ ≤ r →
        (t, x) ∈ A.source ∧ x ∈ (P t).source ∧ Ψ t x = e (P t x)) ∧
      (∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E,
        (∀ s : unitInterval, ∀ x, x ∉ K → Φ (s, x) = x) ∧ ∀ x, Φ.final x = Ψ t x) := by
  have hraw0 := hraw (0, 0) hsource0
  have hz : P 0 0 = 0 := hraw0.2.symm.trans (congrArg Prod.snd hA0)
  have htarget0 : (0 : F) ∈ (P 0).target := hz ▸ (P 0).map_source hraw0.1
  have hPf : ContDiffAt ℝ ∞ (P 0) 0 :=
    (hP0 0 hraw0.1).contDiffAt ((P 0).open_source.mem_nhds hraw0.1)
  have hPfi : ContDiffAt ℝ ∞ (P 0).symm 0 :=
    (hPi0 0 htarget0).contDiffAt ((P 0).open_target.mem_nhds htarget0)
  obtain ⟨J, -⟩ := PlaneChartCore.exists_slice_derivative_equiv (P 0) hraw0.1 hz hPf hPfi
  obtain ⟨g, hgeq⟩ := exists_global_germ_between (P 0) hP0 hPi0 hraw0.1 J
  have hg0 : g 0 = 0 := hgeq.eq_of_nhds.trans hz
  let B := (spacetimeInput J).toHomeomorph.toOpenPartialHomeomorph.trans A
  have hB : ContDiffOn ℝ ∞ B B.source :=
    hA.comp (spacetimeInput J).contDiff.contDiffOn (fun p hp => hp.2)
  have hBi : ContDiffOn ℝ ∞ B.symm B.target := by
    change ContDiffOn ℝ ∞ (fun p => (spacetimeInput J).symm (A.symm p)) B.target
    exact (spacetimeInput J).symm.contDiff.comp_contDiffOn (hAi.mono (fun p hp => hp.1))
  have hBtime : ∀ p ∈ B.source, (B p).1 = p.1 :=
    fun p hp => htime (spacetimeInput J p) hp.2
  have hB0 : (0, 0) ∈ B.source := by
    change ((0, 0) : ℝ × F) ∈ univ ∧ spacetimeInput J (0, 0) ∈ A.source
    simpa using hsource0
  have hBzero : B (0, 0) = (0, 0) := by
    change A (spacetimeInput J (0, 0)) = (0, 0)
    simpa using hA0
  have hGU : IsOpen (g '' U) := g.toHomeomorph.isOpenMap U hU
  have hGU0 : (0 : F) ∈ g '' U := ⟨0, hU0, hg0⟩
  obtain ⟨ε, rF, hε, hrF, ρ, L, hLc, hLU, hρ, hρi, hρ0, hfix, htrack, hendpoint⟩ :=
    ParametricLocalMotion.exists_uniform_parametric_local_motion B hB hBi hBtime hB0 hBzero
      (g '' U) hGU hGU0
  have hJnear : ∀ᶠ x in 𝓝 (0 : E), ‖J x‖ ≤ rF := by
    have hJ : Tendsto J (𝓝 (0 : E)) (𝓝 (0 : F)) := by simpa using J.continuous.tendsto 0
    simpa using hJ.eventually (Metric.closedBall_mem_nhds (0 : F) hrF)
  obtain ⟨r0, hr0, hrball⟩ := Metric.mem_nhds_iff.mp (hJnear.and hgeq)
  let r : ℝ := r0 / 2
  have hr : 0 < r := half_pos hr0
  have hsmall : ∀ x : E, ‖x‖ ≤ r → ‖J x‖ ≤ rF ∧ g x = P 0 x := by
    intro x hx
    apply hrball
    change dist x (0 : E) < r0
    rw [dist_zero_right]
    dsimp [r] at hx
    linarith
  let Ψ := conjugateFamily g ρ
  let K := g.symm '' L
  have hKc : IsCompact K := hLc.image g.symm.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hzU, hzy⟩ := hLU hy
    rw [← hzy, g.symm_apply_apply]
    exact hzU
  have houtside : ∀ x, x ∉ K → g x ∉ L := by
    intro x hx hgx
    exact hx ⟨g x, hgx, g.symm_apply_apply x⟩
  refine ⟨ε, r, hε, hr, g.symm, Ψ, K, ?_, hKc, hKU,
    conjugateFamily_contDiff g ρ hρ, conjugateFamily_inverse_contDiff g ρ hρi, ?_, ?_, ?_, ?_⟩
  · exact (congrArg g.symm hg0).symm.trans (g.symm_apply_apply 0)
  · intro x
    change g.symm (ρ 0 (g x)) = x
    rw [hρ0, g.symm_apply_apply]
  · intro t x hx
    change g.symm (ρ t (g x)) = x
    rw [hfix t (g x) (houtside x hx), g.symm_apply_apply]
  · intro t ht x hx
    have hxs := hsmall x hx
    have hb := htrack t ht (J x) hxs.1
    have hAs : (t, x) ∈ A.source := by
      have hh : spacetimeInput J (t, J x) ∈ A.source := hb.1.2
      simpa using hh
    have h0b := htrack 0 (by simpa using hε) (J x) hxs.1
    have hA0x : (0, x) ∈ A.source := by
      have hh : spacetimeInput J (0, J x) ∈ A.source := h0b.1.2
      simpa using hh
    have hbEq : ρ t (A (0, x)).2 = (A (t, x)).2 := by
      have hh := hb.2
      change ρ t (A (spacetimeInput J (0, J x))).2 = (A (spacetimeInput J (t, J x))).2 at hh
      simpa using hh
    refine ⟨hAs, (hraw (t, x) hAs).1, ?_⟩
    change g.symm (ρ t (g x)) = g.symm (P t x)
    rw [hxs.2, ← (hraw (0, x) hA0x).2, hbEq, (hraw (t, x) hAs).2]
  · intro t
    obtain ⟨Φ, hΦfix, hΦend⟩ := hendpoint t
    refine ⟨conjugateDiffeotopy g Φ, ?_, ?_⟩
    · intro s x hx
      change g.symm (Φ (s, g x)) = x
      rw [hΦfix s (g x) (houtside x hx), g.symm_apply_apply]
    · intro x
      change g.symm (Φ.final (g x)) = g.symm (ρ t (g x))
      rw [hΦend]


open TripleNormalForms TripleBranchNormalForm PlanarMovieJets GenericPlanarMovie
open TripleMoveLocalization

/-- Actual GoodTests RIII data admit one common global plane chart and one
actual jointly smooth supported ambient family. After a single uniform shrink,
the whole local branch images have the polynomial model in that same chart;
the original source guards of both P and S remain explicit. -/
theorem generic_triple_common_chart {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0)
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hU0 : (0 : PlanarMovieJets.Plane) ∈ U) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ)
      (e : (ℝ × ℝ) ≃ₘ[ℝ] PlanarMovieJets.Plane)
      (Ψ : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
      (K : Set PlanarMovieJets.Plane) (δ : ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      0 < δ ∧ e 0 = 0 ∧ IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => Ψ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => (Ψ p.1).symm p.2) ∧
      (∀ z, Ψ 0 z = z) ∧ (∀ t z, z ∉ K → Ψ t z = z) ∧
      (∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, PlanarMovieJets.Plane) ∞ PlanarMovieJets.Plane,
        (∀ s : unitInterval, ∀ z, z ∉ K → Φ (s, z) = z) ∧ ∀ z, Φ.final z = Ψ t z) ∧
      (∀ t, |t| < δ → ∀ s, |s| ≤ δ → ∀ i : Fin 3,
        s ∈ (S i t).source ∧ eventBranch H a x i (t, s) ∈ (P t).source ∧
        tripleModel t i (S i t s) ∈ (P t).target ∧
        P t (eventBranch H a x i (t, s)) = tripleModel t i (S i t s) ∧
        Ψ t (eventBranch H a x i (t, s)) = e (tripleModel t i (S i t s))) := by
  obtain ⟨P, S, f, A, hP, hS, hf, hf0, hAf, hA0, hA, hAi, hraw, hrawi, hevent⟩ :=
    PlaneChartCore.generic_triple_plane_core hH hg x hx hz
  have htime : ∀ p ∈ A.source, (A p).1 = p.1 := by
    intro p hp
    rw [hAf]
  have hAzero : A (0, 0) = (0, 0) := by rw [hAf, hf0]
  have hraw' : ∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ (A p).2 = P p.1 p.2 := by
    intro p hp
    exact ⟨(hraw p hp).1, (congrArg Prod.snd (hAf p)).trans (hraw p hp).2⟩
  obtain ⟨ε, r, hε, hr, e, Ψ, K, he0, hKc, hKU, hΨ, hΨi, hΨ0, hfix, htrack, hendpoint⟩ :=
    exists_common_chart_from_core P (hP.1 0).1 (hP.1 0).2 A hA hAi htime hA0 hAzero hraw' U hU hU0
  have hbranches : ∀ i : Fin 3, ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ‖eventBranch H a x i p‖ ≤ r := by
    intro i
    have ht : Tendsto (eventBranch H a x i) (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0 : PlanarMovieJets.Plane)) := by
      simpa only [eventBranch_zero hz i] using (eventBranch_smooth hH a x i).continuous.tendsto (0, 0)
    simpa using ht.eventually (Metric.closedBall_mem_nhds (0 : PlanarMovieJets.Plane) hr)
  have hbranchesAll : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3, ‖eventBranch H a x i p‖ ≤ r :=
    Filter.eventually_all.mpr hbranches
  have hsmallTime : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), |p.1| < ε := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)] with p hp
    exact abs_lt.mpr hp
  have hmodel : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
      p.2 ∈ (S i p.1).source ∧ eventBranch H a x i p ∈ (P p.1).source ∧
        tripleModel p.1 i (S i p.1 p.2) ∈ (P p.1).target ∧
        P p.1 (eventBranch H a x i p) = tripleModel p.1 i (S i p.1 p.2) ∧
        Ψ p.1 (eventBranch H a x i p) = e (tripleModel p.1 i (S i p.1 p.2)) := by
    filter_upwards [hevent, hbranchesAll, hsmallTime] with p hp hb ht
    intro i
    have hs := htrack p.1 ht (eventBranch H a x i p) (hb i)
    have hm : P p.1 (eventBranch H a x i p) = tripleModel p.1 i (S i p.1 p.2) :=
      ((hraw' (p.1, eventBranch H a x i p) (hp i).2.1).2).symm.trans
        (congrArg Prod.snd (hp i).2.2)
    have hmt : tripleModel p.1 i (S i p.1 p.2) ∈ (P p.1).target :=
      hm ▸ (P p.1).map_source hs.2.1
    exact ⟨(hp i).1, hs.2.1, hmt, hm, hs.2.2.trans (congrArg e hm)⟩
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hmodel
  let δ : ℝ := δ0 / 2
  have hδ : 0 < δ := half_pos hδ0
  refine ⟨P, S, e, Ψ, K, δ, hP, hS, hδ, he0, hKc, hKU, hΨ, hΨi, hΨ0, hfix, hendpoint, ?_⟩
  intro t ht s hs
  have hmem : (t, s) ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ0 := by
    change dist (t, s) ((0, 0) : ℝ × ℝ) < δ0
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    constructor <;> dsimp [δ] at * <;> linarith
  exact hball hmem
end KnotHolonomy.Unknotting.DiagramEquivalence.CommonPlaneChart
