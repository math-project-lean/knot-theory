import KnotHolonomy.Unknotting.DiagramEquivalence.TripleMoveLocalization
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actual smooth source arcs for fixed local moves

The angular chart is obtained from the genuine covering map `Circle.exp`.
Its inverse is proved smooth using the actual complex logarithm on the slit
plane. Scaling and restricting then construct the literal `(-10,10)` source
required by `Reidemeister.SourceArc`; no source arc is an input certificate.
-/

noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)

/-- The actual argument of a circle point is smooth away from the logarithm cut. -/
theorem circle_arg_contMDiffAt {z : Circle} (hz : (z : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => Complex.arg (w : ℂ)) z := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (z : ℂ) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have him := Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) hlog
  have hval : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Circle → ℂ) z :=
    by
      apply ContMDiff.contMDiffAt
      exact contMDiff_coe_sphere
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using him.comp_contMDiffAt hval

/-- A genuine angular local chart at one, smooth in both directions. -/
theorem exists_exp_chart :
    ∃ e : OpenPartialHomeomorph ℝ Circle, (0 : ℝ) ∈ e.source ∧
      (∀ s, e s = Circle.exp s) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ e e.source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm e.target := by
  obtain ⟨e₀, he₀, hexp⟩ := isLocalHomeomorph_circleExp (0 : ℝ)
  let e := e₀.restrOpen (Ioo (-Real.pi) Real.pi) isOpen_Ioo
  have he0 : (0 : ℝ) ∈ e.source := ⟨he₀, by constructor <;> linarith [Real.pi_pos]⟩
  have he : ∀ s, e s = Circle.exp s := fun s => congrFun hexp.symm s
  have harg : ∀ z ∈ e.target, Complex.arg (z : ℂ) = e.symm z := by
    intro z hz
    have hb : e.symm z ∈ Ioo (-Real.pi) Real.pi := (e.map_target hz).2
    have hez : Circle.exp (e.symm z) = z := (he _).symm.trans (e.right_inv hz)
    calc Complex.arg (z : ℂ) = Complex.arg (Circle.exp (e.symm z) : ℂ) :=
           congrArg (fun w : Circle => Complex.arg (w : ℂ)) hez.symm
         _ = e.symm z := Circle.arg_exp hb.1 hb.2.le
  have hslit : ∀ z ∈ e.target, (z : ℂ) ∈ Complex.slitPlane := by
    intro z hz
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_, z.coe_ne_zero⟩
    rw [harg z hz]
    exact ne_of_lt (e.map_target hz).2.2
  refine ⟨e, he0, he, ?_, ?_⟩
  · have hef : (e : ℝ → Circle) = Circle.exp := funext he
    rw [hef]
    exact contMDiff_circleExp.contMDiffOn
  · have ha : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => Complex.arg (w : ℂ)) e.target :=
      fun z hz => (circle_arg_contMDiffAt (hslit z hz)).contMDiffWithinAt
    exact ha.congr (fun z hz => (harg z hz).symm)

/-- Rotation of the actual source circle is a genuine smooth diffeomorphism. -/
def circleRotation (z : Circle) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun w := z * w
  invFun w := z⁻¹ * w
  left_inv w := by simp
  right_inv w := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- An actual angular chart through any source-circle point. -/
theorem exists_angular_chart (z : Circle) :
    ∃ e : OpenPartialHomeomorph ℝ Circle, (0 : ℝ) ∈ e.source ∧
      e 0 = z ∧ (∀ s, e s = z * Circle.exp s) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ e e.source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm e.target := by
  obtain ⟨c, hc0, hc, hcs, hci⟩ := exists_exp_chart
  let e := c.trans (circleRotation z).toHomeomorph.toOpenPartialHomeomorph
  have he : ∀ s, e s = z * Circle.exp s := by
    intro s
    change z * c s = z * Circle.exp s
    rw [hc]
  refine ⟨e, ⟨hc0, Set.mem_univ _⟩, by simp [he], he, ?_, ?_⟩
  · exact contMDiffOn_const.mul (hcs.mono inter_subset_left)
  · exact hci.comp (contMDiff_const.mul contMDiff_id).contMDiffOn inter_subset_right

/-- Positive scalar multiplication as an actual global smooth source change. -/
def sourceDilation (r : ℝ) (hr : r ≠ 0) : ℝ ≃ₘ[ℝ] ℝ where
  toFun s := r * s
  invFun s := s / r
  left_inv s := by simp [hr]
  right_inv s := by field_simp [hr]
  contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_id.div_const r).contMDiff

/-- An actual smooth local source coordinate becomes a literal fixed-domain
`SourceArc` when a proved positive scale fits its source neighbourhood. -/
def scaledSourceArc (c : OpenPartialHomeomorph ℝ Circle)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target)
    (r : ℝ) (hr : 0 < r)
    (hinside : ∀ s ∈ Ioo (-10 : ℝ) 10, r * s ∈ c.source) : Reidemeister.SourceArc := by
  let d := (sourceDilation r (ne_of_gt hr)).toHomeomorph.toOpenPartialHomeomorph.trans c
  let a := d.restrOpen (Ioo (-10 : ℝ) 10) isOpen_Ioo
  have hsource : a.source = Ioo (-10 : ℝ) 10 := by
    ext s
    change (s ∈ d.source ∧ s ∈ Ioo (-10 : ℝ) 10) ↔ s ∈ Ioo (-10 : ℝ) 10
    exact ⟨And.right, fun hs => ⟨⟨Set.mem_univ _, hinside s hs⟩, hs⟩⟩
  have hds : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ d d.source :=
    hc.comp ((contDiff_const.mul contDiff_id).contMDiff.contMDiffOn.mono inter_subset_left)
      inter_subset_right
  have hinv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s / r) :=
    (contDiff_id.div_const r).contMDiff
  have hdi : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ d.symm d.target :=
    hinv.comp_contMDiffOn (hci.mono inter_subset_left)
  exact ⟨a, hsource, hds.mono inter_subset_left, hdi.mono inter_subset_left⟩

@[simp] theorem scaledSourceArc_apply (c : OpenPartialHomeomorph ℝ Circle)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target)
    (r : ℝ) (hr : 0 < r) (hinside : ∀ s ∈ Ioo (-10 : ℝ) 10, r * s ∈ c.source) (s : ℝ) :
    (scaledSourceArc c hc hci r hr hinside).chart s = c (r * s) := rfl

/-- The constructed arc never leaves the original coordinate image. -/
theorem scaledSourceArc_target_subset (c : OpenPartialHomeomorph ℝ Circle)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target)
    (r : ℝ) (hr : 0 < r) (hinside : ∀ s ∈ Ioo (-10 : ℝ) 10, r * s ∈ c.source) :
    (scaledSourceArc c hc hci r hr hinside).chart.target ⊆ c.target := by
  intro y hy
  exact hy.1.1

/-- A positive scale fitting the fixed source interval is obtained from the
actual open source neighbourhood. -/
theorem exists_scaled_sourceArc (c : OpenPartialHomeomorph ℝ Circle) (h0 : (0 : ℝ) ∈ c.source)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target) :
    ∃ r > 0, ∃ a : Reidemeister.SourceArc,
      (∀ s, a.chart s = c (r * s)) ∧ a.chart.target ⊆ c.target := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds h0)
  let r : ℝ := ε / 20
  have hr : 0 < r := by dsimp [r]; positivity
  have hinside : ∀ s ∈ Ioo (-10 : ℝ) 10, r * s ∈ c.source := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
    have hs' : |s| < 10 := abs_lt.mpr hs
    have hh : r * |s| < r * 10 := mul_lt_mul_of_pos_left hs' hr
    dsimp [r] at hh ⊢
    linarith
  exact ⟨r, hr, scaledSourceArc c hc hci r hr hinside,
    scaledSourceArc_apply c hc hci r hr hinside,
    scaledSourceArc_target_subset c hc hci r hr hinside⟩


/-- Strict nearest-point neighborhoods separate a finite list of actual
source-circle points. This supplies disjointness, rather than assuming it. -/
theorem exists_disjoint_angular_charts {n : ℕ} (z : Fin n → Circle) (hz : Injective z) :
    ∃ c : Fin n → OpenPartialHomeomorph ℝ Circle,
      (∀ i, (0 : ℝ) ∈ (c i).source) ∧
      (∀ i, c i 0 = z i) ∧
      (∀ i s, c i s = z i * Circle.exp s) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (c i) (c i).source) ∧
      (∀ i, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (c i).symm (c i).target) ∧
      (∀ i j, i ≠ j → Disjoint (c i).target (c j).target) := by
  classical
  let U : Fin n → Set Circle := fun i => {w | ∀ j, i ≠ j → dist w (z i) < dist w (z j)}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    simp only [U, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hzU : ∀ i, z i ∈ U i := by
    intro i j hij
    simpa using dist_pos.mpr (fun h => hij (hz h))
  have hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    exact (not_lt_of_ge (le_of_lt (hwi j hij))) (hwj i hij.symm)
  have hex : ∀ i, ∃ c : OpenPartialHomeomorph ℝ Circle,
      (0 : ℝ) ∈ c.source ∧ c 0 = z i ∧ (∀ s, c s = z i * Circle.exp s) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target ∧ c.target ⊆ U i := by
    intro i
    obtain ⟨e, he0, hez, he, hes, hei⟩ := exists_angular_chart (z i)
    have hec : Continuous e := by
      have hfun : (e : ℝ → Circle) = fun s => z i * Circle.exp s := funext he
      rw [hfun]
      exact continuous_const.mul Circle.exp.continuous
    let c := e.restrOpen (e ⁻¹' U i) ((hU i).preimage hec)
    refine ⟨c, ⟨he0, by change e 0 ∈ U i; rw [hez]; exact hzU i⟩,
      hez, he, hes.mono inter_subset_left, hei.mono inter_subset_left, ?_⟩
    intro w hw
    have hm : e (e.symm w) ∈ U i := hw.2
    rw [e.right_inv hw.1] at hm
    exact hm
  choose c hc0 hcz hc hcs hci hct using hex
  exact ⟨c, hc0, hcz, hc, hcs, hci,
    fun i j hij => (hdisj i j hij).mono (hct i) (hct j)⟩

/-- One positive scale fits all three actual source neighborhoods. -/
theorem exists_common_source_scale {n : ℕ} (c : Fin n → OpenPartialHomeomorph ℝ Circle)
    (h0 : ∀ i, (0 : ℝ) ∈ (c i).source) :
    ∃ r > 0, ∀ i s, s ∈ Ioo (-10 : ℝ) 10 → r * s ∈ (c i).source := by
  let U : Set ℝ := ⋂ i, (c i).source
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => (c i).open_source)
  have hU0 : (0 : ℝ) ∈ U := Set.mem_iInter.mpr h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  let r : ℝ := ε / 20
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro i s hs
  apply Set.mem_iInter.mp (hball ?_) i
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
  have hs' : |s| < 10 := abs_lt.mpr hs
  have hh : r * |s| < r * 10 := mul_lt_mul_of_pos_left hs' hr
  dsimp [r] at hh ⊢
  linarith

/-- Compose an actual raw real inverse coordinate with an actual angular
coordinate. Both manifold smoothness assertions follow from the proved maps. -/
def inverseSourceChart (S : OpenPartialHomeomorph ℝ ℝ)
    (c : OpenPartialHomeomorph ℝ Circle) : OpenPartialHomeomorph ℝ Circle :=
  S.symm.trans c

theorem inverseSourceChart_smooth (S : OpenPartialHomeomorph ℝ ℝ)
    (c : OpenPartialHomeomorph ℝ Circle)
    (hS : ContDiffOn ℝ ∞ S S.source) (hSi : ContDiffOn ℝ ∞ S.symm S.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (inverseSourceChart S c) (inverseSourceChart S c).source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (inverseSourceChart S c).symm
        (inverseSourceChart S c).target :=
  ⟨hc.comp (hSi.contMDiffOn.mono inter_subset_left) inter_subset_right,
    hS.contMDiffOn.comp (hci.mono inter_subset_left) inter_subset_right⟩

/-- Shrinking three genuine raw real source coordinates and the actual
exponential charts produces disjoint literal `(-10,10)` arcs, with one common
positive scale and exact identities on the whole interval. -/
theorem exists_raw_source_arcs (θ : Fin 3 → ℝ)
    (hθ : Injective (fun i => Circle.exp (θ i)))
    (S : Fin 3 → OpenPartialHomeomorph ℝ ℝ)
    (hS : ∀ i, ContDiffOn ℝ ∞ (S i) (S i).source ∧
      ContDiffOn ℝ ∞ (S i).symm (S i).target)
    (hS0 : ∀ i, (0 : ℝ) ∈ (S i).source) (hSz : ∀ i, S i 0 = 0)
    (γ : Fin 3 → ℝ → PlanarMovieJets.Plane)
    (P : OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
    (M : Fin 3 → ℝ → ℝ × ℝ)
    (hevent : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i,
      u ∈ (S i).source ∧ γ i u ∈ P.source ∧ P (γ i u) = M i (S i u)) :
    ∃ r > 0, ∃ arcs : Fin 3 → Reidemeister.SourceArc,
      (∀ i, (arcs i).chart 0 = Circle.exp (θ i)) ∧
      (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
      ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
        let u := (S i).symm (r * s)
        (arcs i).chart s = Circle.exp (θ i + u) ∧
        r * s ∈ (S i).target ∧ u ∈ (S i).source ∧
        S i u = r * s ∧ γ i u ∈ P.source ∧ P (γ i u) = M i (r * s) := by
  classical
  obtain ⟨c, hc0, hcz, hc, hcs, hci, hdisj⟩ :=
    exists_disjoint_angular_charts (fun i => Circle.exp (θ i)) hθ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let c' : Fin 3 → OpenPartialHomeomorph ℝ Circle := fun i =>
    (c i).restrOpen (Ioo (-ε) ε) isOpen_Ioo
  have hc'0 : ∀ i, (0 : ℝ) ∈ (c' i).source := by
    intro i
    exact ⟨hc0 i, by constructor <;> linarith⟩
  have hSiz : ∀ i, (S i).symm 0 = 0 := by
    intro i
    calc (S i).symm 0 = (S i).symm (S i 0) := congrArg (S i).symm (hSz i).symm
         _ = 0 := (S i).left_inv (hS0 i)
  let d : Fin 3 → OpenPartialHomeomorph ℝ Circle := fun i => inverseSourceChart (S i) (c' i)
  have hd0 : ∀ i, (0 : ℝ) ∈ (d i).source := by
    intro i
    refine ⟨?_, ?_⟩
    · exact (hSz i) ▸ (S i).map_source (hS0 i)
    · change (S i).symm 0 ∈ (c' i).source
      rw [hSiz]
      exact hc'0 i
  have hds : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (d i) (d i).source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (d i).symm (d i).target := by
    intro i
    exact inverseSourceChart_smooth (S i) (c' i) (hS i).1 (hS i).2
      ((hcs i).mono inter_subset_left) ((hci i).mono inter_subset_left)
  obtain ⟨r, hr, hinside⟩ := exists_common_source_scale d hd0
  let arcs : Fin 3 → Reidemeister.SourceArc := fun i =>
    scaledSourceArc (d i) (hds i).1 (hds i).2 r hr (hinside i)
  have happly : ∀ i s, (arcs i).chart s = c i ((S i).symm (r * s)) := fun _ _ => rfl
  have htarget : ∀ i, (arcs i).chart.target ⊆ (c i).target := by
    intro i w hw
    have hd := scaledSourceArc_target_subset (d i) (hds i).1 (hds i).2 r hr (hinside i) hw
    exact hd.1.1
  refine ⟨r, hr, arcs, ?_, ?_, ?_⟩
  · intro i
    rw [happly, mul_zero, hSiz, hcz]
  · intro i j hij
    exact (hdisj i j hij).mono (htarget i) (htarget j)
  · intro i s hs
    dsimp only
    have hd := hinside i s hs
    have hb : (S i).symm (r * s) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_lt.mpr hd.2.2
    obtain ⟨hsource, hplane, heq⟩ := hball hb i
    have hinv : S i ((S i).symm (r * s)) = r * s := (S i).right_inv hd.1
    refine ⟨?_, hd.1, hsource, hinv, hplane, ?_⟩
    · rw [happly, hc, Circle.exp_add]
    · simpa only [hinv] using heq

open PlanarMovieJets GenericPlanarMovie TripleBranchNormalForm TripleMoveLocalization

/-- An actual GoodTests triple supplies three disjoint smooth Circle arcs on
literal `(-10,10)` whose actual projected values have the proved polynomial
coordinates, at the event time. No SourceArc or model identity is an input. -/
theorem generic_triple_source_arcs {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ)
      (r : ℝ) (arcs : Fin 3 → Reidemeister.SourceArc),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧ 0 < r ∧
      (∀ i, (arcs i).chart 0 = Circle.exp (x.2 i)) ∧
      (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
      ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
        (arcs i).chart s = Circle.exp (x.2 i + (S i 0).symm (r * s)) ∧
        r * s ∈ (S i 0).target ∧
        S i 0 ((S i 0).symm (r * s)) = r * s ∧
        planeFamily H a x.1 ((arcs i).chart s) -
          planeFamily H a x.1 (Circle.exp (x.2 0)) ∈ (P 0).source ∧
        P 0 (planeFamily H a x.1 ((arcs i).chart s) -
          planeFamily H a x.1 (Circle.exp (x.2 0))) = tripleModel 0 i (r * s) := by
  obtain ⟨P, S, hP, hS, hS0, _, hSz, _, hevent⟩ :=
    generic_triple_normal_form hH hg x hx hz
  have hslice : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i,
      u ∈ (S i 0).source ∧ eventBranch H a x i (0, u) ∈ (P 0).source ∧
        P 0 (eventBranch H a x i (0, u)) = tripleModel 0 i (S i 0 u) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hevent
  obtain ⟨r, hr, arcs, hbase, hdisj, heq⟩ := exists_raw_source_arcs x.2 hx.2
    (fun i => S i 0) (fun i => (hS i).1 0) hS0 hSz
    (fun i u => eventBranch H a x i (0, u)) (P 0) (tripleModel 0) hslice
  refine ⟨P, S, r, arcs, hP, hS, hr, hbase, hdisj, ?_⟩
  intro i s hs
  obtain ⟨hchart, htarget, _, hinv, hplane, hmodel⟩ := heq i s hs
  have hactual : eventBranch H a x i (0, (S i 0).symm (r * s)) =
      planeFamily H a x.1 ((arcs i).chart s) -
        planeFamily H a x.1 (Circle.exp (x.2 0)) := by
    rw [hchart]
    simp only [eventBranch, add_zero]
  exact ⟨hchart, htarget, hinv, hactual ▸ hplane, hactual ▸ hmodel⟩

/-- A smooth real coordinate with a smooth actual inverse has nonzero actual
derivative. The proof differentiates its genuine local inverse identity. -/
theorem source_coordinate_deriv_ne_zero (S : OpenPartialHomeomorph ℝ ℝ)
    (hS : ContDiffOn ℝ ∞ S S.source) (hSi : ContDiffOn ℝ ∞ S.symm S.target)
    (h0 : (0 : ℝ) ∈ S.source) (hz : S 0 = 0) : deriv S 0 ≠ 0 := by
  have ht0 : (0 : ℝ) ∈ S.target := hz ▸ S.map_source h0
  have hs := ((hS 0 h0).contDiffAt (S.open_source.mem_nhds h0)).differentiableAt (by simp)
  have hi := ((hSi 0 ht0).contDiffAt (S.open_target.mem_nhds ht0)).differentiableAt (by simp)
  have hc : HasDerivAt (S.symm ∘ S) (deriv S.symm 0 * deriv S 0) 0 := by
    have hi' : HasDerivAt S.symm (deriv S.symm 0) (S 0) := by rw [hz]; exact hi.hasDerivAt
    exact hi'.comp 0 hs.hasDerivAt
  have heq : (fun u : ℝ => u) =ᶠ[𝓝 0] S.symm ∘ S :=
    by
      filter_upwards [S.eventually_left_inverse h0] with u hu
      exact hu.symm
  have hmul : deriv S.symm 0 * deriv S 0 = 1 :=
    (hc.congr_of_eventuallyEq heq).unique (hasDerivAt_id 0)
  intro hd
  simp [hd] at hmul

/-- A genuine open spacetime inverse chart can be constructed locally from a
raw smooth family once its actual source guard holds on a neighborhood. This
does not assert openness of all raw source or target fibers. -/
theorem exists_source_spacetime_core (S : ℝ → OpenPartialHomeomorph ℝ ℝ)
    (hS : SmoothChartFamily S)
    (hsource : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p.2 ∈ (S p.1).source)
    (hz : S 0 0 = 0) :
    ∃ (g : ℝ × ℝ → ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ g ∧ g (0, 0) = 0 ∧
      (∀ p, e p = (p.1, g p)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, p.2 ∈ (S p.1).source ∧ g p = S p.1 p.2) ∧
      ∀ q ∈ e.target,
        q.2 ∈ (S q.1).target ∧ e.symm q = (q.1, (S q.1).symm q.2) := by
  let U : Set (ℝ × ℝ) := interior {p | p.2 ∈ (S p.1).source}
  have hU0 : ((0, 0) : ℝ × ℝ) ∈ U := mem_interior_iff_mem_nhds.mpr hsource
  have hGU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S p.1 p.2) U := by
    intro p hp
    exact (hS.2.1 p (interior_subset (s := {q : ℝ × ℝ | q.2 ∈ (S q.1).source}) hp)).contDiffWithinAt
  obtain ⟨g, hg, hgeq⟩ := exists_global_representative isOpen_interior hU0 hGU
  have hg0 : g (0, 0) = 0 := hgeq.self_of_nhds.trans hz
  have hS0 : (0 : ℝ) ∈ (S 0).source := hsource.self_of_nhds
  have hderiv := source_coordinate_deriv_ne_zero (S 0) (hS.1 0).1 (hS.1 0).2 hS0 hz
  have hslice : (fun u : ℝ => g (0, u)) =ᶠ[𝓝 0] (S 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hgeq
  have hs : HasDerivAt (S 0) (deriv (S 0) 0) 0 :=
    (((hS.1 0).1 0 hS0).contDiffAt ((S 0).open_source.mem_nhds hS0)).differentiableAt
      (by simp) |>.hasDerivAt
  have hdg : HasDerivAt (fun u : ℝ => g (0, u)) (fderiv ℝ g (0, 0) (0, 1)) 0 :=
    ((hg.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))
  have hdx : fderiv ℝ g (0, 0) (0, 1) ≠ 0 := by
    rw [hdg.unique (hs.congr_of_eventuallyEq hslice)]
    exact hderiv
  obtain ⟨e₀, he₀, he₀0, he₀s, he₀i⟩ := TripleNormalForms.exists_spaceLevel_chart hg hdx
  let V : Set (ℝ × ℝ) := interior {p | p ∈ U ∧ g p = S p.1 p.2}
  have hVnear : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ U ∧ g p = S p.1 p.2 := by
    filter_upwards [isOpen_interior.mem_nhds hU0, hgeq] with p hp heq
    exact ⟨hp, heq⟩
  have hV0 : ((0, 0) : ℝ × ℝ) ∈ V := mem_interior_iff_mem_nhds.mpr hVnear
  let e := e₀.restrOpen V isOpen_interior
  have he : ∀ p, e p = (p.1, g p) := he₀
  have hsrc : ∀ p ∈ e.source, p.2 ∈ (S p.1).source ∧ g p = S p.1 p.2 := by
    intro p hp
    have hv := interior_subset hp.2
    exact ⟨interior_subset (s := {q : ℝ × ℝ | q.2 ∈ (S q.1).source}) hv.1, hv.2⟩
  refine ⟨g, e, hg, hg0, he, ⟨he₀0, hV0⟩,
    he₀s.mono inter_subset_left, he₀i.mono inter_subset_left, hsrc, ?_⟩
  intro q hq
  have hp := e.map_target hq
  have ht : (e.symm q).1 = q.1 := TripleNormalForms.inverse_preserves_time e
    (fun p => by rw [he]) hq
  obtain ⟨hguard, hraw⟩ := hsrc (e.symm q) hp
  have hsnd : g (e.symm q) = q.2 := by
    simpa only [he] using congrArg Prod.snd (e.right_inv hq)
  have hval : S q.1 (e.symm q).2 = q.2 := by
    rw [ht] at hraw
    exact hraw.symm.trans hsnd
  have hguard' : (e.symm q).2 ∈ (S q.1).source := ht ▸ hguard
  refine ⟨hval ▸ (S q.1).map_source hguard', Prod.ext ht ?_⟩
  exact ((S q.1).left_inv hguard').symm.trans (congrArg (S q.1).symm hval)

/-- The actual open spacetime cores give one uniform time window and one
uniform positive scale. At every time in that window, the whole literal
source interval has actual disjoint Circle arcs and exact raw model values. -/
theorem exists_raw_source_arcs_nearby {n : ℕ} (θ : Fin n → ℝ)
    (hθ : Injective (fun i => Circle.exp (θ i)))
    (S : Fin n → ℝ → OpenPartialHomeomorph ℝ ℝ)
    (hS : ∀ i, SmoothChartFamily (S i)) (hSz : ∀ i, S i 0 0 = 0)
    (γ : Fin n → ℝ × ℝ → PlanarMovieJets.Plane)
    (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
    (M : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hevent : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i,
      p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
        P p.1 (γ i p) = M p.1 i (S i p.1 p.2)) :
    ∃ ε > 0, ∃ r > 0, ∀ t : ℝ, |t| < ε →
      ∃ arcs : Fin n → Reidemeister.SourceArc,
        (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
        ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
          let u := (S i t).symm (r * s)
          (arcs i).chart s = Circle.exp (θ i + u) ∧
          r * s ∈ (S i t).target ∧ u ∈ (S i t).source ∧
          S i t u = r * s ∧ γ i (t, u) ∈ (P t).source ∧
          P t (γ i (t, u)) = M t i (r * s) := by
  classical
  obtain ⟨c, hc0, _, hc, hcs, hci, hdisj⟩ :=
    exists_disjoint_angular_charts (fun i => Circle.exp (θ i)) hθ
  have hcores : ∀ i, ∃ (g : ℝ × ℝ → ℝ)
      (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ g ∧ g (0, 0) = 0 ∧
      (∀ p, e p = (p.1, g p)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, p.2 ∈ (S i p.1).source ∧ g p = S i p.1 p.2) ∧
      ∀ q ∈ e.target, q.2 ∈ (S i q.1).target ∧
        e.symm q = (q.1, (S i q.1).symm q.2) := by
    intro i
    apply exists_source_spacetime_core (S i) (hS i) ?_ (hSz i)
    filter_upwards [hevent] with p hp
    exact (hp i).1
  choose g e hg hg0 he he0 hes hei hraw hinv using hcores
  let W : Set (ℝ × ℝ) := interior {p | ∀ i,
    p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
      P p.1 (γ i p) = M p.1 i (S i p.1 p.2)}
  have hW0 : ((0, 0) : ℝ × ℝ) ∈ W := mem_interior_iff_mem_nhds.mpr hevent
  let e' : Fin n → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := fun i =>
    (e i).restrOpen (W ∩ Prod.snd ⁻¹' (c i).source)
      (isOpen_interior.inter ((c i).open_source.preimage continuous_snd))
  have he' : ∀ i p, e' i p = (p.1, g i p) := he
  have he'0 : ∀ i, ((0, 0) : ℝ × ℝ) ∈ (e' i).source :=
    fun i => ⟨he0 i, hW0, hc0 i⟩
  have htarget0 : ∀ i, ((0, 0) : ℝ × ℝ) ∈ (e' i).target := by
    intro i
    have hv : e' i (0, 0) = (0, 0) := by rw [he', hg0]
    exact hv ▸ (e' i).map_source (he'0 i)
  let T : Set (ℝ × ℝ) := ⋂ i, (e' i).target
  have hT : IsOpen T := isOpen_iInter_of_finite (fun i => (e' i).open_target)
  have hT0 : ((0, 0) : ℝ × ℝ) ∈ T := Set.mem_iInter.mpr htarget0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hT0)
  let ε : ℝ := δ / 2
  let r : ℝ := δ / 20
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have htarget : ∀ t : ℝ, |t| < ε → ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
      (t, r * s) ∈ (e' i).target := by
    intro t ht i s hs
    apply Set.mem_iInter.mp (hball ?_) i
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      max_lt_iff]
    constructor
    · dsimp [ε] at ht
      linarith
    · rw [abs_mul, abs_of_pos hr]
      have hs' : |s| < 10 := abs_lt.mpr hs
      have hh : r * |s| < r * 10 := mul_lt_mul_of_pos_left hs' hr
      dsimp [r] at hh ⊢
      linarith
  refine ⟨ε, hε, r, hr, ?_⟩
  intro t ht
  let b : Fin n → OpenPartialHomeomorph ℝ ℝ := fun i =>
    TripleNormalForms.sliceChart (e' i) (fun p => by rw [he']) t
  have hb : ∀ i, ContDiffOn ℝ ∞ (b i) (b i).source ∧
      ContDiffOn ℝ ∞ (b i).symm (b i).target := by
    intro i
    exact TripleNormalForms.sliceChart_smooth (e' i) (fun p => by rw [he'])
      ((hes i).mono inter_subset_left) ((hei i).mono inter_subset_left) t
  let d : Fin n → OpenPartialHomeomorph ℝ Circle := fun i => inverseSourceChart (b i) (c i)
  have hd : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (d i) (d i).source ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (d i).symm (d i).target := fun i =>
    inverseSourceChart_smooth (b i) (c i) (hb i).1 (hb i).2 (hcs i) (hci i)
  have hinside : ∀ i s, s ∈ Ioo (-10 : ℝ) 10 → r * s ∈ (d i).source := by
    intro i s hs
    have hq := htarget t ht i s hs
    have hp := (e' i).map_target hq
    exact ⟨hq, hp.2.2⟩
  let arcs : Fin n → Reidemeister.SourceArc := fun i =>
    scaledSourceArc (d i) (hd i).1 (hd i).2 r hr (hinside i)
  have htargetC : ∀ i, (arcs i).chart.target ⊆ (c i).target := by
    intro i w hw
    have hm := scaledSourceArc_target_subset (d i) (hd i).1 (hd i).2 r hr (hinside i) hw
    exact hm.1
  refine ⟨arcs, fun i j hij => (hdisj i j hij).mono (htargetC i) (htargetC j), ?_⟩
  intro i s hs
  dsimp only
  have hq := htarget t ht i s hs
  obtain ⟨hrawTarget, hqraw⟩ := hinv i (t, r * s) hq.1
  have heinv : (e' i).symm (t, r * s) = (t, (S i t).symm (r * s)) := hqraw
  have hp := (e' i).map_target hq
  have hmodel := interior_subset (s := {p : ℝ × ℝ | ∀ i,
    p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
      P p.1 (γ i p) = M p.1 i (S i p.1 p.2)}) hp.2.1 i
  rw [heinv] at hmodel
  have hu : (b i).symm (r * s) = (S i t).symm (r * s) :=
    congrArg Prod.snd heinv
  have hcoord : S i t ((S i t).symm (r * s)) = r * s := (S i t).right_inv hrawTarget
  refine ⟨?_, hrawTarget, hmodel.1, hcoord, hmodel.2.1, ?_⟩
  · change c i ((b i).symm (r * s)) = Circle.exp (θ i + (S i t).symm (r * s))
    rw [hu, hc, Circle.exp_add]
  · simpa only [hcoord] using hmodel.2.2

/-- The displayed angular parametrizations are genuinely jointly smooth on
any actual set where the raw inverse-coordinate target guards hold. -/
theorem raw_inverse_arc_joint_smooth (θ r : ℝ)
    (S : ℝ → OpenPartialHomeomorph ℝ ℝ) (hS : SmoothChartFamily S)
    (U : Set (ℝ × ℝ)) (hU : ∀ p ∈ U, r * p.2 ∈ (S p.1).target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞
      (fun p : ℝ × ℝ => Circle.exp (θ + (S p.1).symm (r * p.2))) U := by
  intro p hp
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (S q.1).symm (r * q.2)) p :=
    (hS.2.2 (p.1, r * p.2) (hU p hp)).comp p
      (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))
  exact (contMDiff_circleExp.contMDiffAt.comp p
    (contDiffAt_const.add hi).contMDiffAt).contMDiffWithinAt

/-- Actual GoodTests triples have genuine disjoint source arcs throughout a
uniform time window, with common positive source scale and exact polynomial
normal-form values on the entire literal source interval. The plane chart is
still local; shared attachments and the fixed generator remain later work. -/
theorem generic_triple_source_arcs_nearby {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      ∃ ε > 0, ∃ r > 0,
        (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞
          (fun p : ℝ × ℝ => Circle.exp (x.2 i + (S i p.1).symm (r * p.2)))
          (Ioo (-ε) ε ×ˢ Ioo (-10 : ℝ) 10)) ∧
        ∀ t : ℝ, |t| < ε → ∃ arcs : Fin 3 → Reidemeister.SourceArc,
          (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
          ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
            (arcs i).chart s = Circle.exp (x.2 i + (S i t).symm (r * s)) ∧
            r * s ∈ (S i t).target ∧
            (S i t).symm (r * s) ∈ (S i t).source ∧
            S i t ((S i t).symm (r * s)) = r * s ∧
            planeFamily H a (x.1 + t) ((arcs i).chart s) -
              planeFamily H a x.1 (Circle.exp (x.2 0)) ∈ (P t).source ∧
            P t (planeFamily H a (x.1 + t) ((arcs i).chart s) -
              planeFamily H a x.1 (Circle.exp (x.2 0))) = tripleModel t i (r * s) := by
  obtain ⟨P, S, hP, hS, _, _, hSz, _, hevent⟩ :=
    generic_triple_normal_form hH hg x hx hz
  obtain ⟨ε, hε, r, hr, hnear⟩ := exists_raw_source_arcs_nearby x.2 hx.2 S hS hSz
    (eventBranch H a x) P tripleModel hevent
  have htarget : ∀ i p, p ∈ Ioo (-ε) ε ×ˢ Ioo (-10 : ℝ) 10 →
      r * p.2 ∈ (S i p.1).target := by
    intro i p hp
    obtain ⟨arcs, _, harcs⟩ := hnear p.1 (abs_lt.mpr hp.1)
    exact (harcs i p.2 hp.2).2.1
  refine ⟨P, S, hP, hS, ε, hε, r, hr,
    fun i => raw_inverse_arc_joint_smooth (x.2 i) r (S i) (hS i) _ (htarget i), ?_⟩
  intro t ht
  obtain ⟨arcs, hdisj, heq⟩ := hnear t ht
  refine ⟨arcs, hdisj, ?_⟩
  intro i s hs
  obtain ⟨hchart, hrawTarget, hrawSource, hinv, hplane, hmodel⟩ := heq i s hs
  have hactual : eventBranch H a x i (t, (S i t).symm (r * s)) =
      planeFamily H a (x.1 + t) ((arcs i).chart s) -
        planeFamily H a x.1 (Circle.exp (x.2 0)) := by
    rw [hchart]
    rfl
  exact ⟨hchart, hrawTarget, hrawSource, hinv, hactual ▸ hplane, hactual ▸ hmodel⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs













