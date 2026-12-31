import KnotHolonomy.Unknotting.DiagramEquivalence.CuspPhysicalGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture

/-!
# Global Diagram geometry of the actual annular RI curves

Local normalized endpoint geometry is transferred through the actual physical
source and plane coordinates. The critical exterior is treated directly;
it is never assumed to be a global regular Diagram.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspGlobalDiagram

open Reidemeister CuspBlowup CuspNormalization LocalMoveCollars
  CollaredCuspArcStability CollaredCuspPairTracking CuspTimeLocalization CuspPhysicalGluing
attribute [local instance] Classical.propDecidable

/-- The actual real-coordinate slice of the annular interpolation. -/
def model (γ : ℝ × ℝ → Plane) (δ l τ : ℝ) (u : ℝ) : Plane :=
  interpolation γ (δ, l, τ, u)

theorem model_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (δ l τ : ℝ) :
    ContDiff ℝ ∞ (model γ δ l τ) :=
  (interpolation_contDiff hγ).comp
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

theorem model_eq_arc_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| ≤ 1) :
    model γ δ l τ u = arc γ τ (δ, u) := by
  rw [model, interpolation_core _ _ _ _ _ hu, arc, collaredCusp_core _ _ _ _ hu]

theorem model_deriv_eq_arc_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| < 1) :
    deriv (model γ δ l τ) u = deriv (fun s => arc γ τ (δ, s)) u := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with s hs
  exact model_eq_arc_core γ δ l τ s hs.le

/-- Actual local geometry on the entire closed transition window. Every
nontrivial pair is captured in the untouched source core. -/
structure LocalGeometry (γ : ℝ × ℝ → Plane) (δ l τ : ℝ) : Prop where
  regular : ∀ u ∈ Icc (-20 : ℝ) 20, deriv (model γ δ l τ) u ≠ 0
  transverse : ∀ u ∈ Icc (-20 : ℝ) 20, ∀ v ∈ Icc (-20 : ℝ) 20,
    u ≠ v → model γ δ l τ u = model γ δ l τ v →
      LinearIndependent ℝ ![deriv (model γ δ l τ) u, deriv (model γ δ l τ) v]
  noTriple : ∀ u ∈ Icc (-20 : ℝ) 20, ∀ v ∈ Icc (-20 : ℝ) 20,
    ∀ z ∈ Icc (-20 : ℝ) 20, model γ δ l τ u = model γ δ l τ v →
      model γ δ l τ u = model γ δ l τ z → u = v ∨ u = z ∨ v = z
  core_pairs : ∀ u ∈ Icc (-20 : ℝ) 20, ∀ v ∈ Icc (-20 : ℝ) 20,
    u ≠ v → model γ δ l τ u = model γ δ l τ v → |u| < 1 ∧ |v| < 1

/-- The actual normalized cusp constructs all local endpoint geometry,
uniformly throughout lambda; no local Diagram certificate is an input. -/
theorem exists_local_geometry {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ τ,
      (τ = beforeTime ∨ τ = afterTime) → LocalGeometry γ δ l τ := by
  obtain ⟨rr, hrr, hr⟩ := exists_ri_annular_regular hγ
  obtain ⟨rc, hrc, hc⟩ := exists_ri_annular_collision_control hγ
  obtain ⟨T⟩ := exists_afterTracking hγ
  obtain ⟨rt, hrt, ht⟩ := T.exists_radius
  refine ⟨min rr (min rc rt), lt_min hrr (lt_min hrc hrt), ?_⟩
  intro δ hδ l hl τ hτ
  have hreg := hr δ (hδ.trans_le (min_le_left _ _)) l hl
  have hcol := hc δ (hδ.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))) l hl
  have hdom := ht δ (hδ.trans_le (le_trans (min_le_right _ _) (min_le_right _ _)))
  rcases hτ with rfl | rfl
  · exact {
      regular := fun u hu => (hreg u hu).1
      transverse := fun u hu v hv hn he => False.elim (hn (hcol.1 hu hv he))
      noTriple := fun u hu v hv _ _ he _ => Or.inl (hcol.1 hu hv he)
      core_pairs := fun u hu v hv hn he => False.elim (hn (hcol.1 hu hv he)) }
  · have hpairs : ∀ u ∈ Icc (-20 : ℝ) 20, ∀ v ∈ Icc (-20 : ℝ) 20,
        u ≠ v → model γ δ l afterTime u = model γ δ l afterTime v →
        (u = T.first δ ∧ v = T.second δ) ∨ (u = T.second δ ∧ v = T.first δ) := by
      intro u hu v hv hn he
      obtain ⟨huc, hvc⟩ := hcol.2 u hu v hv hn he
      apply (T.exact_pairs δ hdom u v).mp
      refine ⟨hn, ?_⟩
      rw [← model_eq_arc_core γ δ l afterTime u huc.le,
        ← model_eq_arc_core γ δ l afterTime v hvc.le]
      exact he
    refine {
      regular := fun u hu => (hreg u hu).2
      transverse := ?_
      noTriple := ?_
      core_pairs := fun u hu v hv hn he => hcol.2 u hu v hv hn he }
    · intro u hu v hv hn he
      obtain ⟨huc, hvc⟩ := hcol.2 u hu v hv hn he
      rw [model_deriv_eq_arc_core γ δ l afterTime u huc,
        model_deriv_eq_arc_core γ δ l afterTime v hvc]
      rcases hpairs u hu v hv hn he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.transverse δ hdom
      · exact (LinearIndependent.pair_symm_iff).mp (T.transverse δ hdom)
    · intro u hu v hv z hz he₁ he₂
      by_cases huv : u = v
      · exact Or.inl huv
      by_cases huz : u = z
      · exact Or.inr (Or.inl huz)
      rcases hpairs u hu v hv huv he₁ with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩
      · rcases hpairs u hu z hz huz he₂ with ⟨hu₂, hz₂⟩ | ⟨hu₂, hz₂⟩
        · exact Or.inr (Or.inr (hv₁.trans hz₂.symm))
        · exact False.elim ((T.distinct δ hdom) (hu₁.symm.trans hu₂))
      · rcases hpairs u hu z hz huz he₂ with ⟨hu₂, hz₂⟩ | ⟨hu₂, hz₂⟩
        · exact False.elim ((T.distinct δ hdom) (hu₂.symm.trans hu₁))
        · exact Or.inr (Or.inr (hv₁.trans hz₂.symm))

section Physical
variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- Actual endpoint planar curve, with lambda retained as a real parameter. -/
def endpointCurve (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (τ l : ℝ) : Circle → Plane :=
  fun x => CuspPhysicalGluing.curve h δ hδ w ((l, τ), x)

theorem endpointCurve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (endpointCurve h δ hδ w τ l) :=
  (CuspPhysicalGluing.curve_contMDiff h δ hδ w hF).comp
    (contMDiff_const.prodMk contMDiff_id)

/-- Physical coordinate identity holds on an actual neighborhood of every
source parameter in the window, so it transfers derivatives as well as values. -/
theorem endpointCurve_chart_eventuallyEq (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l u : ℝ)
    (hu : u ∈ w.chart.source) :
    (endpointCurve h δ hδ w τ l ∘ w.chart) =ᶠ[𝓝 u]
      (planeChart h δ hδ ∘ model (normalizedFamily h) δ l τ) := by
  filter_upwards [w.chart.open_source.mem_nhds hu] with v hv
  exact CuspPhysicalGluing.curve_chart h δ hδ w he l τ v hv

/-- Nonzero actual real-model derivative gives the genuine physical Circle
immersion, using the actual source curve and actual plane differential. -/
theorem endpointCurve_regular_chart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l u : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hu : u ∈ w.chart.source) (hn : deriv (model (normalizedFamily h) δ l τ) u ≠ 0) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (endpointCurve h δ hδ w τ l) (w.chart u) := by
  let M := model (normalizedFamily h) δ l τ
  let e := planeChart h δ hδ
  have hm : HasDerivAt M (deriv M u) u :=
    ((model_contDiff (normalizedFamily_contDiff h) δ l τ).differentiable (by simp) u).hasDerivAt
  have hd := (e.contMDiff.contDiff.differentiable (by simp) (M u)).hasFDerivAt.comp_hasDerivAt u hm
  have hdn : fderiv ℝ e (M u) (deriv M u) ≠ 0 := by
    intro hz
    apply hn
    exact (Diagram.planeDiffeomorph_fderiv_injective e (M u)) (hz.trans (map_zero _).symm)
  apply circle_isDiffImmersionAt_of_hasDerivAt_comp
    ((endpointCurve_contMDiff h δ hδ w τ l hF).mdifferentiable (by simp) _)
    (((w.smooth u hu).contMDiffAt (w.chart.open_source.mem_nhds hu)).mdifferentiableAt (by simp))
    (hd.congr_of_eventuallyEq (endpointCurve_chart_eventuallyEq h δ hδ w he τ l u hu)) hdn

/-- The critical exterior agrees on a neighborhood, not merely pointwise. -/
theorem endpointCurve_eventuallyEq_critical (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ) (x : Circle)
    (hx : x ∉ physicalCore w) :
    endpointCurve h δ hδ w τ l =ᶠ[𝓝 x] (fun y => F (t₀, y)) := by
  filter_upwards [(physicalCore_isCompact w).isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact curve_off_physicalCore h δ hδ w he l τ y hy

/-- Actual angular tangents on the unchanged open exterior are the critical tangents. -/
theorem endpointCurve_angularTangent_critical (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ) (x : Circle)
    (hx : x ∉ physicalCore w) :
    angularTangent (endpointCurve h δ hδ w τ l) x = angularTangent (fun y => F (t₀, y)) x := by
  apply Filter.EventuallyEq.deriv_eq
  have ht : Continuous (fun s : ℝ => x * Circle.exp s) := continuous_const.mul Circle.exp.continuous
  have hnb : (physicalCore w)ᶜ ∈ 𝓝 (x * Circle.exp 0) := by
    simpa only [Circle.exp_zero, mul_one] using
      (physicalCore_isCompact w).isClosed.isOpen_compl.mem_nhds hx
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), x * Circle.exp s ∉ physicalCore w :=
    ht.continuousAt.preimage_mem_nhds hnb
  filter_upwards [hn] with s hs
  exact curve_off_physicalCore h δ hδ w he l τ _ hs

/-- Physical and window compact cores have the literal expected inclusion. -/
theorem physicalCore_subset_windowCore (w : SourceWindow) : physicalCore w ⊆ windowCore w := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩

theorem event_mem_physicalCore (δ : ℝ) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) : x₀ ∈ physicalCore w := by
  refine ⟨0, by norm_num, ?_⟩
  simp only [he 0, mul_zero, Circle.exp_zero, mul_one]

/-- The real chart point in the compact window is in the open chart source. -/
theorem window_parameter_mem_source (w : SourceWindow) {u : ℝ}
    (hu : u ∈ Icc (-20 : ℝ) 20) : u ∈ w.chart.source := by
  rw [w.source_eq]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Actual global immersion combines the nonzero local model with the
unmodified critical exterior. The critical curve is allowed to be singular at x₀. -/
theorem endpointCurve_regular (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hg : LocalGeometry (normalizedFamily h) δ l τ)
    (hcritical : ∀ x, x ≠ x₀ → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t₀, y)) x)
    (x : Circle) : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (endpointCurve h δ hδ w τ l) x := by
  by_cases hx : x ∈ windowCore w
  · obtain ⟨u, hu, rfl⟩ := hx
    exact endpointCurve_regular_chart h δ hδ w he τ l u hF
      (window_parameter_mem_source w hu) (hg.regular u hu)
  · have hxp : x ∉ physicalCore w := fun hp => hx (physicalCore_subset_windowCore w hp)
    have hne : x ≠ x₀ := fun hh => hxp (hh ▸ event_mem_physicalCore δ w he)
    exact (hcritical x hne).congr (endpointCurve_eventuallyEq_critical h δ hδ w he τ l x hxp)

/-- A globally smooth angular test source through the actual scaled point. -/
def testSource (x₀ : Circle) (δ u : ℝ) (v : ℝ) : Circle :=
  x₀ * Circle.exp (δ * (u + v))

theorem testSource_contMDiff (x₀ : Circle) (δ u : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (testSource x₀ δ u) :=
  contMDiff_const.mul (contMDiff_circleExp.comp
    ((contDiff_const.mul (contDiff_const.add contDiff_id)).contMDiff))

/-- Actual physical test derivative, with the common plane differential explicit. -/
theorem endpointCurve_test_hasDerivAt (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l u : ℝ)
    (hu : u ∈ w.chart.source) :
    HasDerivAt (endpointCurve h δ hδ w τ l ∘ testSource x₀ δ u)
      (fderiv ℝ (planeChart h δ hδ) (model (normalizedFamily h) δ l τ u)
        (deriv (model (normalizedFamily h) δ l τ) u)) 0 := by
  let M := model (normalizedFamily h) δ l τ
  let e := planeChart h δ hδ
  have hm : HasDerivAt M (deriv M u) u :=
    ((model_contDiff (normalizedFamily_contDiff h) δ l τ).differentiable (by simp) u).hasDerivAt
  have hd := (e.contMDiff.contDiff.differentiable (by simp) (M u)).hasFDerivAt.comp_hasDerivAt u hm
  have hs : HasDerivAt (fun v : ℝ => u + v) 1 0 := by
    simpa only [Pi.add_apply, id_eq, zero_add] using! (hasDerivAt_const 0 u).add (hasDerivAt_id 0)
  have hd' : HasDerivAt (fun v : ℝ => e (M (u + v)))
      (fderiv ℝ e (M u) (deriv M u)) 0 := by
    have hd0 : HasDerivAt (e ∘ M) (fderiv ℝ e (M u) (deriv M u)) (u + 0) := by
      simpa only [add_zero] using hd
    simpa only [add_zero, one_smul, Function.comp_def] using! hd0.scomp 0 hs
  apply hd'.congr_of_eventuallyEq
  have hn : ∀ᶠ v : ℝ in 𝓝 0, u + v ∈ w.chart.source :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa only [Pi.add_apply, id_eq, add_zero] using w.chart.open_source.mem_nhds hu)
  filter_upwards [hn] with v hv
  change endpointCurve h δ hδ w τ l (x₀ * Circle.exp (δ * (u + v))) = _
  rw [← he (u + v)]
  exact CuspPhysicalGluing.curve_chart h δ hδ w he l τ (u + v) hv

/-- The actual common injective plane differential transports independent
local model derivatives to the two angular physical Circle tangents. -/
theorem endpointCurve_transverse_chart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l u v : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hu : u ∈ w.chart.source) (hv : v ∈ w.chart.source)
    (heq : model (normalizedFamily h) δ l τ u = model (normalizedFamily h) δ l τ v)
    (hli : LinearIndependent ℝ ![deriv (model (normalizedFamily h) δ l τ) u,
      deriv (model (normalizedFamily h) δ l τ) v]) :
    LinearIndependent ℝ ![angularTangent (endpointCurve h δ hδ w τ l) (w.chart u),
      angularTangent (endpointCurve h δ hδ w τ l) (w.chart v)] := by
  let M := model (normalizedFamily h) δ l τ
  let e := planeChart h δ hδ
  let L := fderiv ℝ e (M u)
  have hm : LinearIndependent ℝ ![L (deriv M u), L (deriv M v)] := by
    convert hli.map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr (Diagram.planeDiffeomorph_fderiv_injective e (M u))) using 1
    funext i
    fin_cases i <;> rfl
  have hv' := endpointCurve_test_hasDerivAt h δ hδ w he τ l v hv
  rw [← heq] at hv'
  have ht := CircleTangentComparison.planar_angularTangent_linearIndependent
    (endpointCurve_contMDiff h δ hδ w τ l hF)
    (testSource_contMDiff x₀ δ u) (testSource_contMDiff x₀ δ v)
    (endpointCurve_test_hasDerivAt h δ hδ w he τ l u hu) hv' hm
  simpa only [testSource, add_zero, ← he u, ← he v] using ht

/-- Actual collision capture, subsequently obtained from critical-fibre
isolation and quantitative radial separation. -/
def CapturesCore (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (τ l : ℝ) : Prop :=
  ∀ x ∈ physicalCore w, ∀ y,
    endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y → y ∈ windowCore w

/-- Actual plane injectivity pulls a physical chart collision to the real model. -/
theorem endpointCurve_pair_model (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l u v : ℝ)
    (hu : u ∈ w.chart.source) (hv : v ∈ w.chart.source)
    (hc : endpointCurve h δ hδ w τ l (w.chart u) = endpointCurve h δ hδ w τ l (w.chart v)) :
    model (normalizedFamily h) δ l τ u = model (normalizedFamily h) δ l τ v := by
  apply (planeChart h δ hδ).injective
  change CuspPhysicalGluing.curve h δ hδ w ((l, τ), w.chart u) =
    CuspPhysicalGluing.curve h δ hδ w ((l, τ), w.chart v) at hc
  rwa [CuspPhysicalGluing.curve_chart h δ hδ w he l τ u hu,
    CuspPhysicalGluing.curve_chart h δ hδ w he l τ v hv] at hc

/-- Genuine transverse angular tangents for every pair in the actual window. -/
theorem endpointCurve_transverse_on_window (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hg : LocalGeometry (normalizedFamily h) δ l τ)
    (x : Circle) (hx : x ∈ windowCore w) (y : Circle) (hy : y ∈ windowCore w)
    (hn : x ≠ y) (hc : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y) :
    LinearIndependent ℝ ![angularTangent (endpointCurve h δ hδ w τ l) x,
      angularTangent (endpointCurve h δ hδ w τ l) y] := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  have huv : u ≠ v := fun hh => hn (hxu.symm.trans ((congrArg w.chart hh).trans hyv))
  have hpair := endpointCurve_pair_model h δ hδ w he τ l u v
    (window_parameter_mem_source w hu) (window_parameter_mem_source w hv)
    (by simpa only [hxu, hyv] using hc)
  have ht := endpointCurve_transverse_chart h δ hδ w he τ l u v hF
    (window_parameter_mem_source w hu) (window_parameter_mem_source w hv)
    hpair (hg.transverse u hu v hv huv hpair)
  simpa only [hxu, hyv] using ht

/-- Global transversality is constructed by capture into the actual local
window, or by the unchanged critical exterior double pair. -/
theorem endpointCurve_transverse (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (hcritical : ∀ c : OrderedDouble (fun y => F (t₀, y)),
      LinearIndependent ℝ ![angularTangent (fun y => F (t₀, y)) c.val.1,
        angularTangent (fun y => F (t₀, y)) c.val.2])
    (c : OrderedDouble (endpointCurve h δ hδ w τ l)) :
    LinearIndependent ℝ ![angularTangent (endpointCurve h δ hδ w τ l) c.val.1,
      angularTangent (endpointCurve h δ hδ w τ l) c.val.2] := by
  by_cases hx : c.val.1 ∈ physicalCore w
  · exact endpointCurve_transverse_on_window h δ hδ w he τ l hF hg _
      (physicalCore_subset_windowCore w hx) _ (hcap _ hx _ c.property.2) c.property.1 c.property.2
  by_cases hy : c.val.2 ∈ physicalCore w
  · exact endpointCurve_transverse_on_window h δ hδ w he τ l hF hg _
      (hcap _ hy _ c.property.2.symm) _ (physicalCore_subset_windowCore w hy) c.property.1 c.property.2
  have hc : F (t₀, c.val.1) = F (t₀, c.val.2) := by
    rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
      ← curve_off_physicalCore h δ hδ w he l τ _ hy]
    exact c.property.2
  rw [endpointCurve_angularTangent_critical h δ hδ w he τ l _ hx,
    endpointCurve_angularTangent_critical h δ hδ w he τ l _ hy]
  exact hcritical ⟨c.val, c.property.1, hc⟩

/-- Local no-triple geometry passes through the actual source/plane charts. -/
theorem endpointCurve_noTriple_on_window (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hg : LocalGeometry (normalizedFamily h) δ l τ)
    (x : Circle) (hx : x ∈ windowCore w) (y : Circle) (hy : y ∈ windowCore w)
    (z : Circle) (hz : z ∈ windowCore w)
    (hxy : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y)
    (hxz : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l z) :
    x = y ∨ x = z ∨ y = z := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  obtain ⟨s, hs, hzs⟩ := hz
  have hp₁ := endpointCurve_pair_model h δ hδ w he τ l u v
    (window_parameter_mem_source w hu) (window_parameter_mem_source w hv)
    (by simpa only [hxu, hyv] using hxy)
  have hp₂ := endpointCurve_pair_model h δ hδ w he τ l u s
    (window_parameter_mem_source w hu) (window_parameter_mem_source w hs)
    (by simpa only [hxu, hzs] using hxz)
  rcases hg.noTriple u hu v hv s hs hp₁ hp₂ with huv | hus | hvs
  · exact Or.inl (by simpa only [hxu, hyv] using congrArg w.chart huv)
  · exact Or.inr (Or.inl (by simpa only [hxu, hzs] using congrArg w.chart hus))
  · exact Or.inr (Or.inr (by simpa only [hyv, hzs] using congrArg w.chart hvs))

/-- Any triple touching the changed source region is captured entirely;
untouched triples are the actual critical ones. -/
theorem endpointCurve_noTriple (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (hcritical : ∀ x y z, F (t₀, x) = F (t₀, y) → F (t₀, x) = F (t₀, z) →
      x = y ∨ x = z ∨ y = z)
    (x y z : Circle)
    (hxy : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y)
    (hxz : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l z) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hcore : x ∈ physicalCore w ∨ y ∈ physicalCore w ∨ z ∈ physicalCore w
  · have hw : x ∈ windowCore w ∧ y ∈ windowCore w ∧ z ∈ windowCore w := by
      rcases hcore with hx | hy | hz
      · exact ⟨physicalCore_subset_windowCore w hx, hcap x hx y hxy, hcap x hx z hxz⟩
      · exact ⟨hcap y hy x hxy.symm, physicalCore_subset_windowCore w hy,
          hcap y hy z (hxy.symm.trans hxz)⟩
      · exact ⟨hcap z hz x hxz.symm, hcap z hz y (hxz.symm.trans hxy),
          physicalCore_subset_windowCore w hz⟩
    exact endpointCurve_noTriple_on_window h δ hδ w he τ l hg x hw.1 y hw.2.1 z hw.2.2 hxy hxz
  · have hx : x ∉ physicalCore w := fun hc => hcore (Or.inl hc)
    have hy : y ∉ physicalCore w := fun hc => hcore (Or.inr (Or.inl hc))
    have hz : z ∉ physicalCore w := fun hc => hcore (Or.inr (Or.inr hc))
    have he₁ : F (t₀, x) = F (t₀, y) := by
      rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
        ← curve_off_physicalCore h δ hδ w he l τ _ hy]
      exact hxy
    have he₂ : F (t₀, x) = F (t₀, z) := by
      rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
        ← curve_off_physicalCore h δ hδ w he l τ _ hz]
      exact hxz
    exact hcritical x y z he₁ he₂

/-- The actual global regular-projection conditions are derived from local
cusp geometry and the actual critical exterior. Finiteness then follows from
compactness of Circle and the existing actual crossing IFT theorem. -/
theorem endpointCurve_projectionRegular (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (hcriticalReg : ∀ x, x ≠ x₀ → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t₀, y)) x)
    (hcriticalTrans : ∀ c : OrderedDouble (fun y => F (t₀, y)),
      LinearIndependent ℝ ![angularTangent (fun y => F (t₀, y)) c.val.1,
        angularTangent (fun y => F (t₀, y)) c.val.2])
    (hcriticalTriple : ∀ x y z, F (t₀, x) = F (t₀, y) → F (t₀, x) = F (t₀, z) →
      x = y ∨ x = z ∨ y = z) : ProjectionDiagram.Regular (endpointCurve h δ hδ w τ l) :=
  ⟨ProjectionDiagram.angularTangent_ne_zero_of_regular
    (endpointCurve_contMDiff h δ hδ w τ l hF)
    (endpointCurve_regular h δ hδ w he τ l hF hg hcriticalReg),
    endpointCurve_transverse h δ hδ w he τ l hF hg hcap hcriticalTrans,
    endpointCurve_noTriple h δ hδ w he τ l hg hcap hcriticalTriple⟩

/-- Every distinct pair touching the modified source lies in the untouched
core of actual source coordinates. -/
theorem endpointCurve_pair_in_core (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (x y : Circle) (hn : x ≠ y)
    (hc : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y)
    (hcore : x ∈ physicalCore w ∨ y ∈ physicalCore w) :
    ∃ u v : ℝ, |u| < 1 ∧ |v| < 1 ∧ w.chart u = x ∧ w.chart v = y ∧ u ≠ v := by
  have hw : x ∈ windowCore w ∧ y ∈ windowCore w := by
    rcases hcore with hx | hy
    · exact ⟨physicalCore_subset_windowCore w hx, hcap x hx y hc⟩
    · exact ⟨hcap y hy x hc.symm, physicalCore_subset_windowCore w hy⟩
  obtain ⟨u, hu, hxu⟩ := hw.1
  obtain ⟨v, hv, hyv⟩ := hw.2
  have huv : u ≠ v := fun hh => hn (hxu.symm.trans ((congrArg w.chart hh).trans hyv))
  have hp := endpointCurve_pair_model h δ hδ w he τ l u v
    (window_parameter_mem_source w hu) (window_parameter_mem_source w hv)
    (by simpa only [hxu, hyv] using hc)
  obtain ⟨huc, hvc⟩ := hg.core_pairs u hu v hv huv hp
  exact ⟨u, v, huc, hvc, hxu, hyv, huv⟩

/-- Actual central height separation combines ordinary exterior spatial
injectivity with the derived local cusp height order. -/
theorem endpointCurve_height_separates (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (η : Circle → ℝ)
    (hcritical : ∀ x y, x ≠ y → F (t₀, x) = F (t₀, y) → η x ≠ η y)
    (hlocal : ∀ u v : ℝ, |u| < 1 → |v| < 1 → u ≠ v → η (w.chart u) ≠ η (w.chart v))
    (x y : Circle) (hn : x ≠ y)
    (hc : endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y) : η x ≠ η y := by
  by_cases hh : x ∈ physicalCore w ∨ y ∈ physicalCore w
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := endpointCurve_pair_in_core h δ hδ w he τ l hg hcap x y hn hc hh
    simpa only [hxu, hyv] using hlocal u v hu hv huv
  · have hx : x ∉ physicalCore w := fun hp => hh (Or.inl hp)
    have hy : y ∉ physicalCore w := fun hp => hh (Or.inr hp)
    apply hcritical x y hn
    rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
      ← curve_off_physicalCore h δ hδ w he l τ _ hy]
    exact hc

end Physical

/-- Construct an actual Diagram with its actual separating height. Finiteness
is proved from the actual global regularity, not an additional certificate. -/
def diagramOfHeight (γ : Circle → Plane)
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (hg : ProjectionDiagram.Regular γ)
    (η : Circle → ℝ) (_hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ η)
    (hsep : ∀ x y, x ≠ y → γ x = γ y → η x ≠ η y) : Diagram where
  curve := γ
  smooth := hγ
  regular := ProjectionDiagram.regular_of_angularTangent_ne_zero hγ hg.velocity_nonzero
  finite_double := hg.finite_double hγ
  noTriple := hg.noTriple
  transverse := hg.transverse
  «over» c := decide (η c.val.1 > η c.val.2)
  over_swap c := by
    have hn := hsep c.val.1 c.val.2 c.property.1 c.property.2
    by_cases he : η c.val.1 > η c.val.2
    · have hr : ¬ η c.val.2 > η c.val.1 := not_lt.mpr (le_of_lt he)
      simp [he, hr]
    · have hr : η c.val.2 > η c.val.1 := lt_of_le_of_ne (le_of_not_gt he) hn
      simp [he, hr]

theorem diagramOfHeight_compatible (γ : Circle → Plane)
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (hg : ProjectionDiagram.Regular γ)
    (η : Circle → ℝ) (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ η)
    (hsep : ∀ x y, x ≠ y → γ x = γ y → η x ≠ η y) :
    CompatibleHeight (diagramOfHeight γ hγ hg η hh hsep) η := by
  refine ⟨hh, ?_⟩
  intro c
  simp only [diagramOfHeight, decide_eq_true_eq]

/-- Joint physical lambda movie at one fixed event endpoint. -/
def endpointMovie {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (τ : ℝ) (q : ℝ × Circle) : Plane :=
  endpointCurve h δ hδ w τ q.1 q.2

theorem endpointMovie_contMDiff {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (τ : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (endpointMovie h δ hδ w τ) :=
  (CuspPhysicalGluing.curve_contMDiff h δ hδ w hF).comp
    ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)

/-- The actual annular spatial movie keeps the central height literally fixed. -/
def liftedEndpointMovie {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (τ : ℝ) (η : Circle → ℝ) (q : ℝ × Circle) : PlanarLift.Space :=
  PlanarLift.lift (endpointCurve h δ hδ w τ q.1) η q.2

theorem liftedEndpointMovie_contMDiff {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (τ : ℝ) (η : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ η) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞
      (liftedEndpointMovie h δ hδ w τ η) := by
  have hp := endpointMovie_contMDiff h δ hδ w τ hF
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_pi_space.mp hp) 0
  · exact (contMDiff_pi_space.mp hp) 1
  · exact hh.comp contMDiff_snd

/-- Once the generated actual geometry and separating height have been
established at every lambda, their constructed Diagram family has equivalent
endpoints. This uses the regular movie theorem, not an assumed equivalence. -/
private theorem construct_family_freeEquiv {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (τ : ℝ) (η : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ η)
    (hg : ∀ l ∈ Icc (0 : ℝ) 1, ProjectionDiagram.Regular (endpointCurve h δ hδ w τ l))
    (hsep : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x y, x ≠ y →
      endpointCurve h δ hδ w τ l x = endpointCurve h δ hδ w τ l y → η x ≠ η y) :
    ∃ D : unitInterval → Diagram,
      (∀ l x, (D l).curve x = endpointCurve h δ hδ w τ l x) ∧
      (∀ l, CompatibleHeight (D l) η) ∧ FreeEquiv (D 0) (D 1) := by
  let D : unitInterval → Diagram := fun l => diagramOfHeight
    (endpointCurve h δ hδ w τ l) (endpointCurve_contMDiff h δ hδ w τ l hF)
    (hg l l.property) η hh (hsep l l.property)
  have hc : ∀ l : unitInterval, CompatibleHeight (D l) η := fun l =>
    diagramOfHeight_compatible _ _ _ _ _ _
  refine ⟨D, fun _ _ => rfl, hc, ?_⟩
  apply RegularDiagramMovie.freeEquiv_endpoints_unitInterval
    (liftedEndpointMovie h δ hδ w τ η) D
    (liftedEndpointMovie_contMDiff h δ hδ w τ η hF hh)
  · intro l
    exact PlanarLift.lift_isSmoothEmbedding
      (endpointCurve_contMDiff h δ hδ w τ l hF) hh
      (D l).regular (hsep l l.property)
  · intro l x
    exact (PlanarLift.projection_lift _ _ x).symm
  · exact hc
section ActualEvent
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness CriticalFibreIsolation

/-- Literal planar movie of the actual coefficient-perturbed spatial movie. -/
def actualPlaneMovie (H : Homotopy) (a : Param) (q : ℝ × Circle) : Plane :=
  planeFamily H a q.1 q.2

/-- Actual ordinary cusp of the real angular movie, derived from the actual
GoodTests RI zero; no normalized cusp or collar equality is an input. -/
theorem eventCusp {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h : GoodTests H a) (x : AngleConfig 1) (hx : x ∈ domain 1)
    (hz : test riTest H (a, x) = 0) :
    OrdinaryCusp (angularMovie (actualPlaneMovie H a) x.1 (Circle.exp (x.2 0))) := by
  have hc := ordinaryCusp_of_goodTests_ri hH h x hx hz
  have he : angularMovie (actualPlaneMovie H a) x.1 (Circle.exp (x.2 0)) = centeredPlanarMovie H a x := by
    funext q
    rcases q with ⟨t, s⟩
    simp only [angularMovie, actualPlaneMovie, centeredPlanarMovie_apply, Circle.exp_add]
  rwa [he]

/-- The actual RI test zero is the actual projected Circle cusp. -/
theorem event_cusp_velocity {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (x : AngleConfig 1) (hz : test riTest H (a, x) = 0) :
    CuspEvent H a x.1 (Circle.exp (x.2 0)) := by
  rw [show CuspEvent H a x.1 (Circle.exp (x.2 0)) =
    (circleVelocity H a x.1 (Circle.exp (x.2 0)) = 0) from rfl]
  rw [circleVelocity_exp hH]
  exact hz

private theorem frame_independent_of_det {u v : Plane} (hd : detPlane u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hx := congrFun hc 0
  have hy := congrFun hc 1
  simp [Fin.sum_univ_succ] at hx hy
  have h₀ : c 0 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination v 1 * hx - v 0 * hy
  have h₁ : c 1 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination u 0 * hy - u 1 * hx
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_right hd
  · exact (mul_eq_zero.mp h₁).resolve_right hd

/-- A single actual nonzero angular velocity certifies the actual differential immersion. -/
private theorem immersionAt_of_tangent {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (x : Circle) (hn : angularTangent γ x ≠ 0) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ x := by
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => x * Circle.exp s) :=
    contMDiff_const.mul contMDiff_circleExp
  have hd := FiniteDiagramCrossings.angularTangent_hasDerivAt hγ x
  have hi := circle_isDiffImmersionAt_of_hasDerivAt_comp
    (hγ.mdifferentiable (by simp) (x * Circle.exp 0))
    (hr.mdifferentiable (by simp) 0) hd hn
  simpa only [Circle.exp_zero, mul_one] using hi

variable {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (p : Circle) (hp : CuspEvent H a t₀ p)

include hH hg ht hp

/-- Exact actual cusp fibre, in the form consumed by collision capture. -/
theorem critical_fibre_singleton (y : Circle)
    (hy : planeFamily H a t₀ y = planeFamily H a t₀ p) : y = p := by
  have he := ri_fibre_eq_singleton hH hg.base t₀ ht hp
  have hm : y ∈ ({z | planeFamily H a t₀ z = planeFamily H a t₀ p} : Set Circle) := hy
  rw [he] at hm
  exact hm

/-- The actual critical exterior is immersed everywhere except the actual cusp. -/
theorem critical_regular_off (x : Circle) (hx : x ≠ p) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeFamily H a t₀) x := by
  have hn := velocity_ne_zero_off_support hH t₀ ht hg (e := .cusp p) hp
    (by simpa [sourceSupport] using hx)
  exact immersionAt_of_tangent
    ((planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)) x hn

/-- Every actual critical double pair is transverse; the cusp singleton fibre
cannot participate in a double pair. -/
theorem critical_transverse (c : OrderedDouble (planeFamily H a t₀)) :
    LinearIndependent ℝ ![angularTangent (planeFamily H a t₀) c.val.1,
      angularTangent (planeFamily H a t₀) c.val.2] := by
  have hn : c.val.1 ≠ p := by
    intro he
    have hy : c.val.2 = p := critical_fibre_singleton hH hg t₀ ht p hp c.val.2
      (by simpa only [he] using c.property.2.symm)
    exact c.property.1 (he.trans hy.symm)
  exact frame_independent_of_det (tangent_ne_zero_off_support hH t₀ ht hg (e := .cusp p) hp
    (by simpa [sourceSupport] using hn) c.property.1 c.property.2)

/-- There is no actual critical triple; the isolated RI support has one source point. -/
theorem critical_noTriple (x y z : Circle)
    (hxy : planeFamily H a t₀ x = planeFamily H a t₀ y)
    (hxz : planeFamily H a t₀ x = planeFamily H a t₀ z) : x = y ∨ x = z ∨ y = z := by
  by_cases h₁ : x = y
  · exact Or.inl h₁
  by_cases h₂ : x = z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : y = z
  · exact Or.inr (Or.inr h₃)
  have hxp : x ≠ p := by
    intro he
    have hy : y = p := critical_fibre_singleton hH hg t₀ ht p hp y
      (by simpa only [he] using hxy.symm)
    exact h₁ (he.trans hy.symm)
  exact False.elim (no_triple_off_support hH t₀ ht hg (e := .cusp p) hp
    (by simpa [sourceSupport] using hxp) h₁ h₂ h₃ hxy hxz)

/-- Literal actual central spatial height. -/
def centralHeight (H : Homotopy) (a : Param) (t₀ : ℝ) (x : Circle) : ℝ := perturb H a t₀ x 2

omit hg ht p hp in
theorem centralHeight_contMDiff :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (centralHeight H a t₀) :=
  (contMDiff_pi_space.mp (spaceSlice_contMDiff hH a t₀)) 2

omit hH hg ht p hp in
/-- Actual central spatial injectivity separates all untouched critical pairs. -/
theorem centralHeight_separates_critical
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀))
    (x y : Circle) (hn : x ≠ y) (he : planeFamily H a t₀ x = planeFamily H a t₀ y) :
    centralHeight H a t₀ x ≠ centralHeight H a t₀ y := by
  intro hh
  apply hn
  apply hemb.isEmbedding.injective
  funext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1
  · exact hh

omit hg ht in
/-- Actual projected cusp plus central spatial immersion gives uniform
separation of scaled core source points by the literal central height. -/
theorem exists_scaled_height_separation
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ _hδ : 0 < δ, δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = p * Circle.exp (δ*u)) → ∀ u v : ℝ,
      |u| < 1 → |v| < 1 → u ≠ v →
        centralHeight H a t₀ (w.chart u) ≠ centralHeight H a t₀ (w.chart v) := by
  let S : ℝ × Circle → Space := fun q => perturb H a t₀ q.2
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ S :=
    (spaceSlice_contMDiff hH a t₀).comp contMDiff_snd
  have hc : angularTangent (fun x => PlanarLift.projection (S (0, x))) p = 0 := hp
  obtain ⟨r, hr, ho⟩ := CuspHeightOrder.exists_cusp_height_order hs
    (hemb.isImmersion.isDiffImmersionAt (by simp) p) hc
  refine ⟨r, hr, ?_⟩
  intro δ hδ hsmall w he u v hu hv hn hheight
  have hbound (s : ℝ) (hs : |s| < 1) : δ*s ∈ Ioo (-r) r := by
    apply abs_lt.mp
    rw [abs_mul, abs_of_pos hδ]
    have hh := mul_lt_mul_of_pos_left hs hδ
    nlinarith
  have hdu : δ*u = δ*v := by
    rcases ho with hm | ha
    · apply (hm 0 (by simpa using hr)).injOn (hbound u hu) (hbound v hv)
      simpa only [S, centralHeight, he u, he v] using hheight
    · apply (ha 0 (by simpa using hr)).injOn (hbound u hu) (hbound v hv)
      simpa only [S, centralHeight, he u, he v] using hheight
  exact hn (mul_left_cancel₀ (ne_of_gt hδ) hdu)

/-- An actual Circle RI event gives the ordinary-cusp hypotheses in the
literal angular movie, independently of a chosen angle lift. -/
theorem circleEventCusp : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p
  let x : AngleConfig 1 := (t₀, fun _ => θ)
  have hx : x ∈ domain 1 := ⟨ht, fun i j _ => Subsingleton.elim i j⟩
  have hz : test riTest H (a, x) = 0 := by
    change planeJet H 1 (a, (t₀, θ)) = 0
    rw [← circleVelocity_exp hH, hθ]
    exact hp
  simpa only [x, hθ] using eventCusp hH hg.base x hx hz

/-- Actual global RI annular Diagrams with literal central spatial height,
and actual free equivalence from localized to collared endpoints. Every
geometry and height-separation condition is derived from the actual generic
movie, its actual RI event, and its actual central spatial embedding. -/
theorem exists_annular_diagram_families
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ h : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p),
      ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ hδ : 0 < δ, δ < r → ∃ w : SourceWindow,
        (∀ u, w.chart u = p * Circle.exp (δ*u)) ∧
        ∀ τ, (τ = beforeTime ∨ τ = afterTime) → ∃ D : unitInterval → Diagram,
          (∀ l x, (D l).curve x = endpointCurve h δ (ne_of_gt hδ) w τ l x) ∧
          (∀ l, CompatibleHeight (D l) (centralHeight H a t₀)) ∧
          FreeEquiv (D 0) (D 1) := by
  let h := circleEventCusp hH hg t₀ ht p hp
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (actualPlaneMovie H a) :=
    planeFamily_contMDiff hH a
  obtain ⟨rg, hrg, hgeom⟩ := exists_local_geometry (normalizedFamily_normalized h)
  obtain ⟨rc, hrc, hcapture⟩ := CuspCollisionCapture.exists_physical_collision_capture
    (actualPlaneMovie H a) t₀ p hF h (critical_fibre_singleton hH hg t₀ ht p hp)
  obtain ⟨rh, hrh, hheight⟩ := exists_scaled_height_separation hH t₀ p hp hemb
  obtain ⟨rw, hrw, hwindow⟩ := exists_angular_windows p
  refine ⟨h, min rg (min rc (min rh rw)), lt_min hrg (lt_min hrc (lt_min hrh hrw)), ?_⟩
  intro δ hδ hsmall
  have hgδ : |δ| < rg := by
    rw [abs_of_pos hδ]
    exact hsmall.trans_le (min_le_left _ _)
  have hcδ : δ < rc :=
    hsmall.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhδ : δ < rh :=
    hsmall.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hwδ : δ < rw :=
    hsmall.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨w, he⟩ := hwindow δ hδ hwδ
  refine ⟨w, he, ?_⟩
  intro τ hτ
  have hlocal (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) := hgeom δ hgδ l hl τ hτ
  have hcap (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : CapturesCore h δ (ne_of_gt hδ) w τ l :=
    hcapture δ hδ hcδ w he τ hτ l hl
  have hregular : ∀ l ∈ Icc (0 : ℝ) 1,
      ProjectionDiagram.Regular (endpointCurve h δ (ne_of_gt hδ) w τ l) := by
    intro l hl
    exact endpointCurve_projectionRegular h δ (ne_of_gt hδ) w he τ l hF (hlocal l hl) (hcap l hl)
      (critical_regular_off hH hg t₀ ht p hp)
      (critical_transverse hH hg t₀ ht p hp)
      (critical_noTriple hH hg t₀ ht p hp)
  have hsep : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x y, x ≠ y →
      endpointCurve h δ (ne_of_gt hδ) w τ l x = endpointCurve h δ (ne_of_gt hδ) w τ l y →
      centralHeight H a t₀ x ≠ centralHeight H a t₀ y := by
    intro l hl
    exact endpointCurve_height_separates h δ (ne_of_gt hδ) w he τ l
      (hlocal l hl) (hcap l hl) (centralHeight H a t₀)
      (centralHeight_separates_critical t₀ hemb)
      (hheight δ hδ hhδ w he)
  exact construct_family_freeEquiv h δ (ne_of_gt hδ) w τ (centralHeight H a t₀)
    hF (centralHeight_contMDiff hH t₀) hregular hsep

end ActualEvent

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspGlobalDiagram







