import KnotHolonomy.Unknotting.DiagramEquivalence.CuspGlobalDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointPhysical
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointCapture
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointHeightBridge
import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspHeightOrder
import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture

/-!
# Global Diagram geometry of the actual original-to-localized RI curves

Local normalized endpoint geometry is transferred through the actual physical
source and plane coordinates. The critical exterior is treated directly;
it is never assumed to be a global regular Diagram.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointGlobalDiagram

open Reidemeister CuspBlowup CuspNormalization LocalMoveCollars
  CollaredCuspArcStability CollaredCuspPairTracking CuspTimeLocalization CuspPhysicalGluing
attribute [local instance] Classical.propDecidable

/-- The actual real-coordinate slice of the endpoint interpolation. -/
def model (γ : ℝ × ℝ → Plane) (δ l τ : ℝ) (u : ℝ) : Plane :=
  CuspEndpointLocalization.homotopy γ (δ, l, τ, u)

theorem model_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (δ l τ : ℝ) :
    ContDiff ℝ ∞ (model γ δ l τ) :=
  (CuspEndpointLocalization.homotopy_contDiff hγ).comp
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

theorem model_eq_arc_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| ≤ 1) :
    model γ δ l τ u = arc γ τ (δ, u) := by
  rw [model, CuspEndpointLocalization.homotopy_core _ _ _ _ _ hu, arc, collaredCusp_core _ _ _ _ hu]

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
  obtain ⟨rr, hrr, hr⟩ := CuspEndpointLocalization.exists_ri_endpoint_regular hγ
  obtain ⟨rc, hrc, hc⟩ := CuspEndpointLocalization.exists_ri_endpoint_collision_control hγ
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

/-- One common centered-time exterior slice of the actual endpoint homotopy. -/
def exteriorCurve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ τ l : ℝ) : Circle → Plane :=
  fun x => CuspEndpointPhysical.centeredCurve F t₀ x₀
    (CuspEndpointPhysical.outsideTime h δ l τ, x)

/-- The compact support of the source-time cutoff lies inside physicalCore. -/
theorem thetaCore_subset_physicalCore (w : SourceWindow) :
    CuspEndpointPhysical.thetaCore w ⊆ physicalCore w := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩

/-- Actual exterior agreement, at the common time rather than critical time. -/
theorem curve_off_physicalCore (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (_hδ : δ ≠ 0) (w : SourceWindow)
    (_he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (l τ : ℝ) (x : Circle)
    (hx : x ∉ physicalCore w) :
    CuspEndpointPhysical.curve h δ w ((l, τ), x) = exteriorCurve h δ τ l x :=
  CuspEndpointPhysical.curve_off_thetaCore h δ w l τ x
    (fun hθ => hx (thetaCore_subset_physicalCore w hθ))

/-- Actual endpoint planar curve, with lambda retained as a real parameter. -/
def endpointCurve (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (_hδ : δ ≠ 0) (w : SourceWindow) (τ l : ℝ) : Circle → Plane :=
  fun x => CuspEndpointPhysical.curve h δ w ((l, τ), x)

theorem endpointCurve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (endpointCurve h δ hδ w τ l) :=
  (CuspEndpointPhysical.curve_contMDiff h δ w hF).comp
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
  exact CuspEndpointPhysical.curve_chart h δ hδ w he l τ v hv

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
theorem endpointCurve_eventuallyEq_exterior (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ) (x : Circle)
    (hx : x ∉ physicalCore w) :
    endpointCurve h δ hδ w τ l =ᶠ[𝓝 x] (exteriorCurve h δ τ l) := by
  filter_upwards [(physicalCore_isCompact w).isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact curve_off_physicalCore h δ hδ w he l τ y hy

/-- Actual angular tangents on the unchanged open exterior are the common-time exterior tangents. -/
theorem endpointCurve_angularTangent_exterior (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ) (x : Circle)
    (hx : x ∉ physicalCore w) :
    angularTangent (endpointCurve h δ hδ w τ l) x = angularTangent (exteriorCurve h δ τ l) x := by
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
common centered-time exterior. The critical curve is allowed to be singular at x₀. -/
theorem endpointCurve_regular (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hg : LocalGeometry (normalizedFamily h) δ l τ)
    (hcritical : ∀ x, x ≠ x₀ → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (exteriorCurve h δ τ l) x)
    (x : Circle) : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (endpointCurve h δ hδ w τ l) x := by
  by_cases hx : x ∈ windowCore w
  · obtain ⟨u, hu, rfl⟩ := hx
    exact endpointCurve_regular_chart h δ hδ w he τ l u hF
      (window_parameter_mem_source w hu) (hg.regular u hu)
  · have hxp : x ∉ physicalCore w := fun hp => hx (physicalCore_subset_windowCore w hp)
    have hne : x ≠ x₀ := fun hh => hxp (hh ▸ event_mem_physicalCore δ w he)
    exact (hcritical x hne).congr (endpointCurve_eventuallyEq_exterior h δ hδ w he τ l x hxp)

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
  exact CuspEndpointPhysical.curve_chart h δ hδ w he l τ (u + v) hv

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
  change CuspEndpointPhysical.curve h δ w ((l, τ), w.chart u) =
    CuspEndpointPhysical.curve h δ w ((l, τ), w.chart v) at hc
  rwa [CuspEndpointPhysical.curve_chart h δ hδ w he l τ u hu,
    CuspEndpointPhysical.curve_chart h δ hδ w he l τ v hv] at hc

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
    (hcritical : ∀ c : OrderedDouble (exteriorCurve h δ τ l),
      LinearIndependent ℝ ![angularTangent (exteriorCurve h δ τ l) c.val.1,
        angularTangent (exteriorCurve h δ τ l) c.val.2])
    (c : OrderedDouble (endpointCurve h δ hδ w τ l)) :
    LinearIndependent ℝ ![angularTangent (endpointCurve h δ hδ w τ l) c.val.1,
      angularTangent (endpointCurve h δ hδ w τ l) c.val.2] := by
  by_cases hx : c.val.1 ∈ physicalCore w
  · exact endpointCurve_transverse_on_window h δ hδ w he τ l hF hg _
      (physicalCore_subset_windowCore w hx) _ (hcap _ hx _ c.property.2) c.property.1 c.property.2
  by_cases hy : c.val.2 ∈ physicalCore w
  · exact endpointCurve_transverse_on_window h δ hδ w he τ l hF hg _
      (hcap _ hy _ c.property.2.symm) _ (physicalCore_subset_windowCore w hy) c.property.1 c.property.2
  have hc : exteriorCurve h δ τ l c.val.1 = exteriorCurve h δ τ l c.val.2 := by
    rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
      ← curve_off_physicalCore h δ hδ w he l τ _ hy]
    exact c.property.2
  rw [endpointCurve_angularTangent_exterior h δ hδ w he τ l _ hx,
    endpointCurve_angularTangent_exterior h δ hδ w he τ l _ hy]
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
untouched triples are the actual common-time exterior triples. -/
theorem endpointCurve_noTriple (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (τ l : ℝ)
    (hg : LocalGeometry (normalizedFamily h) δ l τ) (hcap : CapturesCore h δ hδ w τ l)
    (hcritical : ∀ x y z, exteriorCurve h δ τ l x = exteriorCurve h δ τ l y → exteriorCurve h δ τ l x = exteriorCurve h δ τ l z →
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
    have he₁ : exteriorCurve h δ τ l x = exteriorCurve h δ τ l y := by
      rw [← curve_off_physicalCore h δ hδ w he l τ _ hx,
        ← curve_off_physicalCore h δ hδ w he l τ _ hy]
      exact hxy
    have he₂ : exteriorCurve h δ τ l x = exteriorCurve h δ τ l z := by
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
    (hcriticalReg : ∀ x, x ≠ x₀ → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (exteriorCurve h δ τ l) x)
    (hcriticalTrans : ∀ c : OrderedDouble (exteriorCurve h δ τ l),
      LinearIndependent ℝ ![angularTangent (exteriorCurve h δ τ l) c.val.1,
        angularTangent (exteriorCurve h δ τ l) c.val.2])
    (hcriticalTriple : ∀ x y z, exteriorCurve h δ τ l x = exteriorCurve h δ τ l y → exteriorCurve h δ τ l x = exteriorCurve h δ τ l z →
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
    (hcritical : ∀ x y, x ≠ y → exteriorCurve h δ τ l x = exteriorCurve h δ τ l y → η x ≠ η y)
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
  (CuspEndpointPhysical.curve_contMDiff h δ w hF).comp
    ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)

/-- The actual endpoint spatial movie keeps the central height literally fixed. -/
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
  let D : unitInterval → Diagram := fun l => CuspGlobalDiagram.diagramOfHeight
    (endpointCurve h δ hδ w τ l) (endpointCurve_contMDiff h δ hδ w τ l hF)
    (hg l l.property) η hh (hsep l l.property)
  have hc : ∀ l : unitInterval, CompatibleHeight (D l) η := fun l =>
    CuspGlobalDiagram.diagramOfHeight_compatible _ _ _ _ _ _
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
/-- Same-time centering preserves all actual source double pairs. -/
theorem centeredCurve_pair_iff (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (T : ℝ) (x y : Circle) :
    CuspEndpointPhysical.centeredCurve F t₀ x₀ (T, x) =
      CuspEndpointPhysical.centeredCurve F t₀ x₀ (T, y) ↔ F (t₀+T, x) = F (t₀+T, y) := by
  simp only [CuspEndpointPhysical.centeredCurve, add_left_inj, sub_left_inj]

/-- The actual angular derivative ignores the uniform centering translation. -/
theorem centeredCurve_angularTangent {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (t₀ T : ℝ) (x₀ x : Circle) :
    angularTangent (fun y => CuspEndpointPhysical.centeredCurve F t₀ x₀ (T, y)) x =
      angularTangent (fun y => F (t₀+T, y)) x := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (fun y => F (t₀+T, y)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hd := ((FiniteDiagramCrossings.angularTangent_hasDerivAt hs x).sub_const
    (F (t₀+T,x₀))).add_const (F (t₀,x₀))
  exact hd.deriv

/-- Actual regular projection conditions survive the uniform plane translation. -/
theorem centeredCurve_projectionRegular {F : ℝ × Circle → Plane}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (t₀ T : ℝ) (x₀ : Circle) (hr : ProjectionDiagram.Regular (fun y => F (t₀+T,y))) :
    ProjectionDiagram.Regular (fun y => CuspEndpointPhysical.centeredCurve F t₀ x₀ (T,y)) := by
  constructor
  · intro x
    rw [centeredCurve_angularTangent hF]
    exact hr.velocity_nonzero x
  · intro c
    have hp := (centeredCurve_pair_iff F t₀ x₀ T c.val.1 c.val.2).mp c.property.2
    rw [centeredCurve_angularTangent hF, centeredCurve_angularTangent hF]
    exact hr.transverse ⟨c.val,c.property.1,hp⟩
  · intro x y z hxy hxz
    exact hr.noTriple x y z ((centeredCurve_pair_iff F t₀ x₀ T x y).mp hxy)
      ((centeredCurve_pair_iff F t₀ x₀ T x z).mp hxz)

/-- Actual scaled exterior times uniformly approach the critical time across
lambda and endpoint time, by compactness of the explicit parameter window. -/
theorem exists_scaled_outside_time_bound {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ τ, |τ| ≤ 1/4 →
      |CuspEndpointPhysical.outsideTime h δ l τ| < ε := by
  have hc : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      |CuspEndpointPhysical.outsideTime h q.1 q.2.1 q.2.2|) := by
    unfold CuspEndpointPhysical.outsideTime
    fun_prop
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1/4) : ℝ) (1/4),
      |CuspEndpointPhysical.outsideTime h δ z.1 z.2| < ε := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨l,τ⟩ hmem
    apply hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simpa only [CuspEndpointPhysical.outsideTime,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_mul,mul_zero,abs_zero] using hε
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun δ hδ l hl τ hτ => hball (by simpa using hδ) (l,τ) ⟨hl,abs_le.mp hτ⟩⟩

section ActualEvent
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  CriticalFibreIsolation CuspGlobalDiagram

/-- An actual finite critical-time set isolates the interior event from every
OTHER event time. Regular endpoint data are used to derive that finiteness. -/
theorem exists_isolated_regular_radius {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ T, |T| < r →
      t₀+T ∈ Ioo (0 : ℝ) 1 ∧ (T ≠ 0 → RegularSlice H a (t₀+T)) := by
  have hf := finite_criticalTimes hH hg h0 h1
  have hc : IsClosed (criticalTimes H a \ {t₀}) := (hf.subset sdiff_subset).isClosed
  have hn : t₀ ∉ criticalTimes H a \ {t₀} := by simp
  obtain ⟨rc,hrc,hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hn)
  refine ⟨min rc (min t₀ (1-t₀)), lt_min hrc (lt_min ht.1 (by linarith [ht.2])), ?_⟩
  intro T hT
  have hT0 := hT.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hT1 := hT.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have htime : t₀+T ∈ Ioo (0 : ℝ) 1 := by
    have hh0 := (abs_lt.mp hT0).1
    have hh1 := (abs_lt.mp hT1).2
    constructor <;> linarith
  refine ⟨htime, ?_⟩
  intro hne
  apply regularSlice_of_not_mem_criticalTimes ⟨htime.1.le,htime.2.le⟩
  intro hm
  have hb : t₀+T ∉ criticalTimes H a \ {t₀} := hball (by
    simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left] using
      hT.trans_le (min_le_left _ _))
  apply hb
  refine ⟨hm, ?_⟩
  intro he
  have heq : t₀+T=t₀ := mem_singleton_iff.mp he
  apply hne
  linarith

/-- All centered-time exterior geometry is derived on one actual time window,
including the singular critical time, whose cusp is excluded by source support. -/
theorem exists_exterior_geometry_radius {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (p : Circle) (hp : CuspEvent H a t₀ p) :
    ∃ r : ℝ, 0 < r ∧ ∀ T, |T| < r →
      t₀+T ∈ Ioo (0 : ℝ) 1 ∧ (T ≠ 0 → RegularSlice H a (t₀+T)) ∧
      (∀ x, x ≠ p → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane)
        (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y)) x) ∧
      (∀ c : OrderedDouble (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y)),
        LinearIndependent ℝ ![angularTangent (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y)) c.val.1,
          angularTangent (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y)) c.val.2]) ∧
      (∀ x y z, CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,x) =
          CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y) →
        CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,x) =
          CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,z) → x=y ∨ x=z ∨ y=z) := by
  obtain ⟨r,hr,he⟩ := exists_isolated_regular_radius hH hg h0 h1 t₀ ht
  refine ⟨r,hr,?_⟩
  intro T hT
  have htdata := he T hT
  refine ⟨htdata.1,htdata.2,?_⟩
  by_cases hz : T=0
  · subst T
    have he0 : (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (0,y))
        = planeFamily H a t₀ :=
      funext (fun y => CuspEndpointPhysical.centeredCurve_zero _ t₀ p y)
    rw [he0]
    simpa only [CuspEndpointPhysical.centeredCurve_zero,actualPlaneMovie] using
      (show (∀ x, x ≠ p → IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeFamily H a t₀) x) ∧
        (∀ c : OrderedDouble (planeFamily H a t₀),
          LinearIndependent ℝ ![angularTangent (planeFamily H a t₀) c.val.1,
            angularTangent (planeFamily H a t₀) c.val.2]) ∧
        (∀ x y z, planeFamily H a t₀ x=planeFamily H a t₀ y →
          planeFamily H a t₀ x=planeFamily H a t₀ z → x=y ∨ x=z ∨ y=z) from
        ⟨critical_regular_off hH hg t₀ ht p hp,
          critical_transverse hH hg t₀ ht p hp,critical_noTriple hH hg t₀ ht p hp⟩)
  · have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (actualPlaneMovie H a) :=
      planeFamily_contMDiff hH a
    have hreg := centeredCurve_projectionRegular hF t₀ T p (htdata.2 hz).projectionRegular
    have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞
        (fun y => CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a) t₀ p (T,y)) :=
      (CuspEndpointPhysical.centeredCurve_contMDiff t₀ p hF).comp
      (contMDiff_const.prodMk contMDiff_id)
    exact ⟨fun x _ => ProjectionDiagram.regular_of_angularTangent_ne_zero hs hreg.velocity_nonzero x,
      hreg.transverse,hreg.noTriple⟩

/-- Joint actual spatial perturbation, including its literal third coordinate. -/
def actualSpaceMovie (H : Homotopy) (a : Param) (q : ℝ × Circle) : Space := perturb H a q.1 q.2

theorem actualSpaceMovie_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (actualSpaceMovie H a) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact hH.add ((beta_contDiff.contMDiff.comp contMDiff_fst).smul (hv.comp contMDiff_snd))

/-- The actual original-to-localized curves form genuine global Diagram
families, uniformly at both RI endpoint times and for every scaled source
window. All geometry is derived from the actual generic movie and central
spatial embedding. The initial Diagram also uses the actual nearby height. -/
theorem exists_endpoint_diagram_families {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (p : Circle) (hp : CuspEvent H a t₀ p)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀))
    (h : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p)) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = p * Circle.exp (δ*u)) → ∀ τ,
      (τ = beforeTime ∨ τ = afterTime) → ∃ D : unitInterval → Diagram,
        (∀ l x, (D l).curve x = endpointCurve h δ (ne_of_gt hδ) w τ l x) ∧
        (∀ l, CompatibleHeight (D l) (centralHeight H a t₀)) ∧
        FreeEquiv (D 0) (D 1) ∧
        (∀ x, (D 0).curve x = CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a)
          t₀ p (timeScale h * (δ^2*τ),x)) ∧
        (∀ x, (D 1).curve x = CuspPhysicalGluing.localizedCurve h δ w (τ,x)) ∧
        CompatibleHeight (D 0) (fun x => perturb H a (t₀ + timeScale h * (δ^2*τ)) x 2) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (actualPlaneMovie H a) :=
    planeFamily_contMDiff hH a
  have hS := actualSpaceMovie_contMDiff hH a
  obtain ⟨rg,hrg,hgeom⟩ := exists_local_geometry (normalizedFamily_normalized h)
  obtain ⟨rc,hrc,hcapture⟩ := CuspEndpointCapture.exists_endpoint_collision_capture
    (actualPlaneMovie H a) t₀ p hF h (critical_fibre_singleton hH hg t₀ ht p hp)
  obtain ⟨rh,hrh,hheight⟩ := exists_scaled_height_separation hH t₀ p hp hemb
  obtain ⟨re,hre,hexterior⟩ := exists_exterior_geometry_radius hH hg h0 h1 t₀ ht p hp
  obtain ⟨rη,hrη,hη⟩ := CuspEndpointPhysical.exists_centered_fixed_height_separation
    (actualSpaceMovie H a) t₀ p hS hemb
  obtain ⟨ro,hro,horder⟩ := CuspEndpointHeightBridge.exists_compatible_height_radius
    (actualSpaceMovie H a) t₀ hS hemb
  obtain ⟨rt,hrt,htime⟩ := exists_scaled_outside_time_bound h (min re (min rη ro))
    (lt_min hre (lt_min hrη hro))
  refine ⟨min rg (min rc (min rh rt)), lt_min hrg (lt_min hrc (lt_min hrh hrt)), ?_⟩
  intro δ hδ hsmall w he τ hτ
  have hgδ : |δ| < rg := by
    rw [abs_of_pos hδ]
    exact hsmall.trans_le (min_le_left _ _)
  have hcδ : δ < rc := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ : δ < rh := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htδ : |δ| < rt := by
    rw [abs_of_pos hδ]
    exact hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτabs : |τ| ≤ (1:ℝ)/4 := by
    rcases hτ with rfl | rfl <;> norm_num [beforeTime,afterTime]
  have hlocal (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) := hgeom δ hgδ l hl τ hτ
  have hcap (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) : CapturesCore h δ (ne_of_gt hδ) w τ l :=
    hcapture δ hδ hcδ w he τ hτ l hl
  have htimeBound (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) := htime δ htδ l hl τ hτabs
  have hext (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) :=
    hexterior (CuspEndpointPhysical.outsideTime h δ l τ)
      ((htimeBound l hl).trans_le (min_le_left _ _))
  have hregular (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) :
      ProjectionDiagram.Regular (endpointCurve h δ (ne_of_gt hδ) w τ l) :=
    endpointCurve_projectionRegular h δ (ne_of_gt hδ) w he τ l hF (hlocal l hl) (hcap l hl)
      (hext l hl).2.2.1 (hext l hl).2.2.2.1 (hext l hl).2.2.2.2
  have hsep (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) : ∀ x y,
      x ≠ y →
      endpointCurve h δ (ne_of_gt hδ) w τ l x = endpointCurve h δ (ne_of_gt hδ) w τ l y → centralHeight H a t₀ x ≠ centralHeight H a t₀ y := by
    exact endpointCurve_height_separates h δ (ne_of_gt hδ) w he τ l
      (hlocal l hl) (hcap l hl) (centralHeight H a t₀)
      (hη (CuspEndpointPhysical.outsideTime h δ l τ)
        ((htimeBound l hl).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (hheight δ hδ hhδ w he)

  obtain ⟨D,hcurve,hcompat,hfree⟩ := construct_family_freeEquiv h δ (ne_of_gt hδ) w τ
    (centralHeight H a t₀) hF (centralHeight_contMDiff hH t₀) hregular hsep
  have hD0 (x : Circle) : (D 0).curve x = CuspEndpointPhysical.centeredCurve
      (actualPlaneMovie H a) t₀ p (timeScale h * (δ^2*τ),x) :=
    (hcurve 0 x).trans (CuspEndpointPhysical.curve_lambda_zero h δ τ w x)
  have hD1 (x : Circle) : (D 1).curve x = CuspPhysicalGluing.localizedCurve h δ w (τ,x) :=
    (hcurve 1 x).trans (CuspEndpointPhysical.curve_lambda_one h δ τ w x)
  refine ⟨D,hcurve,hcompat,hfree,hD0,hD1,?_⟩
  let T := timeScale h * (δ^2*τ)
  have hT : |T| < ro := by
    have hh := (htimeBound 0 (by norm_num)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [CuspEndpointPhysical.outsideTime,sub_zero,mul_one,T] using hh
  apply (horder T hT (D 0) ?_).mpr (hcompat 0)
  intro x y hxy
  change actualPlaneMovie H a (t₀+T,x) = actualPlaneMovie H a (t₀+T,y)
  apply (centeredCurve_pair_iff (actualPlaneMovie H a) t₀ p T x y).mp
  rw [← hD0 x, ← hD0 y]
  exact hxy
/-- The actual RI event supplies its ordinary cusp normalization, so the
existence of the global endpoint bridge needs no normalization witness input. -/
theorem exists_actual_endpoint_diagram_families {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (p : Circle) (hp : CuspEvent H a t₀ p)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ h : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p),
    ∃ r : ℝ, 0 < r ∧ ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = p * Circle.exp (δ*u)) → ∀ τ,
      (τ = beforeTime ∨ τ = afterTime) → ∃ D : unitInterval → Diagram,
        (∀ l x, (D l).curve x = endpointCurve h δ (ne_of_gt hδ) w τ l x) ∧
        (∀ l, CompatibleHeight (D l) (centralHeight H a t₀)) ∧
        FreeEquiv (D 0) (D 1) ∧
        (∀ x, (D 0).curve x = CuspEndpointPhysical.centeredCurve (actualPlaneMovie H a)
          t₀ p (timeScale h * (δ^2*τ),x)) ∧
        (∀ x, (D 1).curve x = CuspPhysicalGluing.localizedCurve h δ w (τ,x)) ∧
        CompatibleHeight (D 0) (fun x => perturb H a (t₀ + timeScale h * (δ^2*τ)) x 2) := by
  let h := circleEventCusp hH hg t₀ ht p hp
  exact ⟨h, exists_endpoint_diagram_families hH hg h0 h1 t₀ ht p hp hemb h⟩
end ActualEvent
end KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointGlobalDiagram





