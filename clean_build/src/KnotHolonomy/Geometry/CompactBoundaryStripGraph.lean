import KnotHolonomy.Geometry.SupportedNormalTubeRotation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual common boundary graph strips around a compact axis

Only genuine boundary values, ambient smoothness and a positive actual radial
partial derivative are geometric inputs. Whole-neighbourhood injectivity is
obtained from the actual compact axis and actual local inverse maps.
-/
noncomputable section
open Set Function Filter Topology
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace KnotHolonomy.Geometry.CompactBoundaryStripGraph

abbrev Plane : Type := ℝ × ℝ
abbrev Space : Type := Fin 3 → ℝ

def pairProjection : Space →L[ℝ] Plane :=
  (SupportedNormalTubeRotation.coordinate 0).prod (SupportedNormalTubeRotation.coordinate 1)

def projection (G : Plane → Space) : Plane → Plane := pairProjection ∘ G

def radial (G : Plane → Space) : Plane → ℝ := fun p => G p 1

def height (G : Plane → Space) : Plane → ℝ := fun p => G p 2

def radialDerivative (G : Plane → Space) (p : Plane) : ℝ := fderiv ℝ (radial G) p (0, 1)

@[simp] theorem projection_fst (G : Plane → Space) (p : Plane) : (projection G p).1 = G p 0 := rfl
@[simp] theorem projection_snd (G : Plane → Space) (p : Plane) : (projection G p).2 = G p 1 := rfl

def compactAxis (l r : ℝ) : Set Plane := Icc l r ×ˢ {0}

theorem compactAxis_isCompact (l r : ℝ) : IsCompact (compactAxis l r) :=
  isCompact_Icc.prod isCompact_singleton

theorem projection_contDiffOn (G : Plane → Space) (U : Set Plane)
    (hf : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (projection G) U :=
  pairProjection.contDiff.comp_contDiffOn hf

theorem radial_contDiffOn (G : Plane → Space) (U : Set Plane)
    (hf : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (radial G) U :=
  (SupportedNormalTubeRotation.coordinate 1).contDiff.comp_contDiffOn hf

theorem height_contDiffOn (G : Plane → Space) (U : Set Plane)
    (hf : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (height G) U :=
  (SupportedNormalTubeRotation.coordinate 2).contDiff.comp_contDiffOn hf

/-- Actual coordinate differentiation commutes with the literal raw coordinate evaluation. -/
theorem coordinate_fderiv_apply (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (i : Fin 3) (p : Plane) (hp : p ∈ U) (v : Plane) :
    fderiv ℝ (fun q => G q i) p v = (fderiv ℝ G p v) i := by
  have hd := ((hf p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  change fderiv ℝ (SupportedNormalTubeRotation.coordinate i ∘ G) p v = _
  rw [fderiv_comp p (SupportedNormalTubeRotation.coordinate i).differentiableAt hd,
    (SupportedNormalTubeRotation.coordinate i).fderiv]
  rfl

/-- Actual boundary values force the actual first derivative column. -/
theorem projection_fderiv_axis_y (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a b : ℝ)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (y : ℝ) (hy : y ∈ Ioo a b) : fderiv ℝ (projection G) (y, 0) (1, 0) = (1, 0) := by
  have hp := (haxis y hy).1
  have hd := (((projection_contDiffOn G U hf) (y, 0) hp).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have hpath := (hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ))
  have hc := hd.hasFDerivAt.comp_hasDerivAt y hpath
  have he : (fun z : ℝ => projection G (z, 0)) =ᶠ[𝓝 y] (fun z => (z, (0 : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    apply Prod.ext
    · simpa using congrArg (fun p : Space => p 0) (haxis z hz).2
    · simpa using congrArg (fun p : Space => p 1) (haxis z hz).2
  have hline : HasDerivAt (fun z : ℝ => (z, (0 : ℝ))) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ))
  exact hc.unique (hline.congr_of_eventuallyEq he)

/-- Actual scalar radial partial derivative is the second coordinate of actual DH. -/
theorem projection_fderiv_radial (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (p : Plane) (hp : p ∈ U) :
    (fderiv ℝ (projection G) p (0, 1)).2 = radialDerivative G p := by
  have hd := (((projection_contDiffOn G U hf) p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have heq : radial G = (ContinuousLinearMap.snd ℝ ℝ ℝ : Plane → ℝ) ∘ projection G := rfl
  rw [radialDerivative, heq, fderiv_comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv]
  rfl

/-- A real triangular differential with a positive second diagonal entry has an actual inverse. -/
theorem triangular_isInvertible (A : Plane →L[ℝ] Plane)
    (hfirst : A (1, 0) = (1, 0)) (hsecond : 0 < (A (0, 1)).2) : A.IsInvertible := by
  let α := (A (0, 1)).1
  let β := (A (0, 1)).2
  have hβ : β ≠ 0 := hsecond.ne'
  have hA : ∀ w : Plane, A w = (w.1 + α * w.2, β * w.2) := by
    intro w
    have hw : w = w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) := by ext <;> simp
    rw [hw, map_add, map_smul, map_smul, hfirst]
    apply Prod.ext <;> simp [α, β] <;> ring
  let B : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - (α / β) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (β⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hB : ∀ w : Plane, B w = (w.1 - α / β * w.2, β⁻¹ * w.2) := by
    intro w
    rfl
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
  · apply ContinuousLinearMap.ext
    intro w
    change A (B w) = w
    rw [hA, hB]
    apply Prod.ext
    · dsimp
      field_simp [hβ]
      ring
    · dsimp
      field_simp [hβ]
  · apply ContinuousLinearMap.ext
    intro w
    change B (A w) = w
    rw [hA, hB]
    apply Prod.ext
    · dsimp
      field_simp [hβ]
      ring
    · dsimp
      field_simp [hβ]

/-- Actual geometric hypotheses give genuine invertibility on the whole padded axis. -/
theorem projection_fderiv_axis_isInvertible (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a b : ℝ)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0))
    (y : ℝ) (hy : y ∈ Ioo a b) : (fderiv ℝ (projection G) (y, 0)).IsInvertible := by
  apply triangular_isInvertible _ (projection_fderiv_axis_y G U hU hf a b haxis y hy)
  rw [projection_fderiv_radial G U hU hf (y, 0) (haxis y hy).1]
  exact hpos y hy



/-- Genuine local injection from the actual invertible derivative and the actual IFT. -/
theorem exists_local_injective (f : Plane → Plane) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (p : Plane) (hp : p ∈ U)
    (hInv : (fderiv ℝ f p).IsInvertible) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ InjOn f V := by
  have hAt : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  rcases hInv with ⟨A, hA⟩
  have hd : HasFDerivAt f (A : Plane →L[ℝ] Plane) p := by
    rw [hA]
    exact (hAt.differentiableAt (by simp)).hasFDerivAt
  let e := hAt.toOpenPartialHomeomorph f hd (by simp)
  have he : p ∈ e.source := hAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e.source ∩ U, e.open_source.inter hU, ⟨he, hp⟩, inter_subset_right, ?_⟩
  exact e.injOn.mono inter_subset_left

/-- The actual compact boundary axis is in the genuine smooth domain. -/
theorem compactAxis_subset_domain (G : Plane → Space) (U : Set Plane) (a l r b : ℝ)
    (hal : a < l) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0]) :
    compactAxis l r ⊆ U := by
  intro p hp
  have hz : p.2 = 0 := by simpa using hp.2
  have hy : p.1 ∈ Ioo a b := ⟨hal.trans_le hp.1.1, hp.1.2.trans_lt hrb⟩
  have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl hz
  rw [he]
  exact (haxis p.1 hy).1

/-- The projection equals the literal identity on the whole compact axis. -/
theorem projection_eqOn_compactAxis (G : Plane → Space) (a l r b : ℝ)
    (hal : a < l) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, G (y, 0) = ![y, 0, 0]) :
    EqOn (projection G) id (compactAxis l r) := by
  intro p hp
  have hz : p.2 = 0 := by simpa using hp.2
  have hy : p.1 ∈ Ioo a b := ⟨hal.trans_le hp.1.1, hp.1.2.trans_lt hrb⟩
  have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl hz
  rw [he]
  apply Prod.ext
  · simpa using congrArg (fun q : Space => q 0) (haxis p.1 hy)
  · simpa using congrArg (fun q : Space => q 1) (haxis p.1 hy)

/-- Actual compact-axis injection plus actual local IFT injections gives whole-neighbourhood injection. -/
theorem exists_injective_axis_neighborhood (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a l r b : ℝ)
    (hal : a < l) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0)) :
    ∃ V : Set Plane, IsOpen V ∧ compactAxis l r ⊆ V ∧ V ⊆ U ∧ InjOn (projection G) V := by
  have hKU := compactAxis_subset_domain G U a l r b hal hrb haxis
  have hEq := projection_eqOn_compactAxis G a l r b hal hrb (fun y hy => (haxis y hy).2)
  have hInj : InjOn (projection G) (compactAxis l r) := by
    intro p hp q hq heq
    simpa only [hEq hp, hEq hq, id_eq] using heq
  have hCont : ∀ p ∈ compactAxis l r, ContinuousAt (projection G) p := by
    intro p hp
    exact (((projection_contDiffOn G U hf) p (hKU hp)).contDiffAt
      (hU.mem_nhds (hKU hp))).continuousAt
  have hLocal : ∀ p ∈ compactAxis l r, ∃ V ∈ 𝓝 p, InjOn (projection G) V := by
    intro p hp
    have hz : p.2 = 0 := by simpa using hp.2
    have hy : p.1 ∈ Ioo a b := ⟨hal.trans_le hp.1.1, hp.1.2.trans_lt hrb⟩
    have hpEq : p = (p.1, (0 : ℝ)) := Prod.ext rfl hz
    have hInv : (fderiv ℝ (projection G) p).IsInvertible := by
      rw [hpEq]
      exact projection_fderiv_axis_isInvertible G U hU hf a b haxis hpos p.1 hy
    rcases exists_local_injective (projection G) U hU (projection_contDiffOn G U hf)
      p (hKU hp) hInv with ⟨V, hVo, hpV, _, hVi⟩
    exact ⟨V, hVo.mem_nhds hpV, hVi⟩
  rcases hInj.exists_isOpen_superset (compactAxis_isCompact l r) hCont hLocal with ⟨V, hVo, hKV, hVi⟩
  exact ⟨V ∩ U, hVo.inter hU, fun p hp => ⟨hKV hp, hKU hp⟩, inter_subset_right,
    hVi.mono inter_subset_left⟩



/-- An actual open set containing the whole closed interval contains an actual padded interval. -/
theorem exists_padded_interval (l r : ℝ) (hlr : l ≤ r) (u : Set ℝ) (hu : IsOpen u)
    (hI : Icc l r ⊆ u) :
    ∃ a b : ℝ, a < l ∧ r < b ∧ Ioo a b ⊆ u := by
  rcases Metric.mem_nhds_iff.mp (hu.mem_nhds (hI ⟨le_rfl, hlr⟩)) with ⟨εl, hεl, hballl⟩
  rcases Metric.mem_nhds_iff.mp (hu.mem_nhds (hI ⟨hlr, le_rfl⟩)) with ⟨εr, hεr, hballr⟩
  refine ⟨l - εl / 2, r + εr / 2, by linarith, by linarith, ?_⟩
  intro x hx
  by_cases hxl : x < l
  · apply hballl
    change dist x l < εl
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxl)]
    linarith [hx.1]
  · by_cases hrx : r < x
    · apply hballr
      change dist x r < εr
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrx)]
      linarith [hx.2]
    · exact hI ⟨le_of_not_gt hxl, le_of_not_gt hrx⟩

/-- Compact tube lemma supplies a genuine uniform full-interval rectangle. -/
theorem exists_axis_rectangle (l r : ℝ) (hlr : l ≤ r) (V : Set Plane) (hV : IsOpen V)
    (hKV : compactAxis l r ⊆ V) :
    ∃ a b ε : ℝ, a < l ∧ r < b ∧ 0 < ε ∧
      (Ioo a b ×ˢ Ioo (-ε) ε) ⊆ V := by
  rcases generalized_tube_lemma (s := Icc l r) (t := ({0} : Set ℝ))
    isCompact_Icc isCompact_singleton hV hKV with ⟨u, v, huo, hvo, hIu, h0v, huv⟩
  rcases exists_padded_interval l r hlr u huo hIu with ⟨a, b, hal, hrb, habu⟩
  have hv0 : 0 ∈ v := h0v (by simp)
  rcases Metric.mem_nhds_iff.mp (hvo.mem_nhds hv0) with ⟨ε, hε, hball⟩
  refine ⟨a, b, ε, hal, hrb, hε, ?_⟩
  intro p hp
  apply huv
  refine ⟨habu hp.1, hball ?_⟩
  change dist p.2 0 < ε
  simpa only [Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hp.2

/-- Actual radial derivative is continuous on the genuine open smooth domain. -/
theorem radialDerivative_continuousOn (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) : ContinuousOn (radialDerivative G) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (radial G)) U :=
    (radial_contDiffOn G U hf).fderiv_of_isOpen hU (by simp)
  exact (hd.clm_apply contDiffOn_const).continuousOn

/-- Genuine regular and positive-slope region; it is a derived geometric set, not input data. -/
def regularRegion (G : Plane → Space) (U : Set Plane) (α : ℝ) : Set Plane :=
  {p | p ∈ U ∧ (fderiv ℝ (projection G) p).IsInvertible ∧ α < radialDerivative G p}

theorem regularRegion_isOpen (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (α : ℝ) : IsOpen (regularRegion G U α) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (projection G)) U :=
    (projection_contDiffOn G U hf).fderiv_of_isOpen hU (by simp)
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc : ContinuousAt (fderiv ℝ (projection G)) p :=
    (hd.continuousOn p hp.1).continuousAt (hU.mem_nhds hp.1)
  have hr : ContinuousAt (radialDerivative G) p :=
    (radialDerivative_continuousOn G U hU hf p hp.1).continuousAt (hU.mem_nhds hp.1)
  have hi := hc.eventually hp.2.1.eventually_nhds
  have hpos := hr.eventually (lt_mem_nhds hp.2.2)
  filter_upwards [hU.mem_nhds hp.1, hi, hpos] with q hq hqi hqp
  exact ⟨hq, hqi, hqp⟩

/-- Actual compact minimum gives a positive uniform radial slope and actual regularity margin. -/
theorem exists_positive_regular_axis (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a l r b : ℝ)
    (hal : a < l) (hlr : l ≤ r) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0)) :
    ∃ α : ℝ, 0 < α ∧ compactAxis l r ⊆ regularRegion G U α := by
  have hKU := compactAxis_subset_domain G U a l r b hal hrb haxis
  have hnon : (compactAxis l r).Nonempty := ⟨(l, 0), ⟨⟨le_rfl, hlr⟩, by simp⟩⟩
  rcases (compactAxis_isCompact l r).exists_isMinOn hnon
    ((radialDerivative_continuousOn G U hU hf).mono hKU) with ⟨p0, hp0, hmin⟩
  have hz0 : p0.2 = 0 := by simpa using hp0.2
  have hy0 : p0.1 ∈ Ioo a b := ⟨hal.trans_le hp0.1.1, hp0.1.2.trans_lt hrb⟩
  have he0 : p0 = (p0.1, (0 : ℝ)) := Prod.ext rfl hz0
  have hp0pos : 0 < radialDerivative G p0 := by rw [he0]; exact hpos p0.1 hy0
  refine ⟨radialDerivative G p0 / 2, by linarith, ?_⟩
  intro p hp
  have hz : p.2 = 0 := by simpa using hp.2
  have hy : p.1 ∈ Ioo a b := ⟨hal.trans_le hp.1.1, hp.1.2.trans_lt hrb⟩
  have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl hz
  refine ⟨hKU hp, ?_, ?_⟩
  · rw [he]
    exact projection_fderiv_axis_isInvertible G U hU hf a b haxis hpos p.1 hy
  · have hm : radialDerivative G p0 ≤ radialDerivative G p := hmin hp
    linarith

/-- Actual uniform source rectangle with a proved positive slope and proved whole-rectangle injection. -/
theorem exists_regular_injective_source_rectangle (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a l r b : ℝ)
    (hal : a < l) (hlr : l ≤ r) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0)) :
    ∃ sL sR ε α : ℝ, sL < l ∧ r < sR ∧ 0 < ε ∧ 0 < α ∧
      (Ioo sL sR ×ˢ Ioo (-ε) ε) ⊆ U ∧
      (Ioo sL sR ⊆ Ioo a b) ∧
      InjOn (projection G) (Ioo sL sR ×ˢ Ioo (-ε) ε) ∧
      ∀ p ∈ Ioo sL sR ×ˢ Ioo (-ε) ε,
        (fderiv ℝ (projection G) p).IsInvertible ∧ α < radialDerivative G p := by
  rcases exists_injective_axis_neighborhood G U hU hf a l r b hal hrb haxis hpos
    with ⟨V, hVo, hKV, hVU, hVi⟩
  rcases exists_positive_regular_axis G U hU hf a l r b hal hlr hrb haxis hpos with ⟨α, hα, hKreg⟩
  let W := V ∩ regularRegion G U α ∩ (Ioo a b ×ˢ (univ : Set ℝ))
  have hWo : IsOpen W := (hVo.inter (regularRegion_isOpen G U hU hf α)).inter
    (isOpen_Ioo.prod isOpen_univ)
  have hKW : compactAxis l r ⊆ W := by
    intro p hp
    exact ⟨⟨hKV hp, hKreg hp⟩, ⟨⟨hal.trans_le hp.1.1, hp.1.2.trans_lt hrb⟩, mem_univ _⟩⟩
  rcases exists_axis_rectangle l r hlr W hWo hKW with ⟨sL, sR, ε, hLs, hRs, hε, hBW⟩
  refine ⟨sL, sR, ε, α, hLs, hRs, hε, hα, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hVU (hBW hp).1.1
  · intro y hy
    have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    exact (hBW (⟨hy, hz⟩ : (y, (0 : ℝ)) ∈ Ioo sL sR ×ˢ Ioo (-ε) ε)).2.1
  · exact hVi.mono (fun p hp => (hBW hp).1.1)
  · intro p hp
    exact (hBW hp).1.2.2

/-- An open regular set has open actual image, by local IFT at every point. -/
theorem isOpen_image_of_invertible (f : Plane → Plane) (V : Set Plane) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hInv : ∀ p ∈ V, (fderiv ℝ f p).IsInvertible) :
    IsOpen (f '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨p, hp, rfl⟩
  have hAt : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hV.mem_nhds hp)
  rcases hInv p hp with ⟨A, hA⟩
  have hd : HasFDerivAt f (A : Plane →L[ℝ] Plane) p := by
    rw [hA]
    exact (hAt.differentiableAt (by simp)).hasFDerivAt
  let e := hAt.toOpenPartialHomeomorph f hd (by simp)
  have he : p ∈ e.source := hAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hImage : IsOpen (f '' (e.source ∩ V)) := e.isOpen_image_source_inter hV
  have hpImage : f p ∈ f '' (e.source ∩ V) := ⟨p, ⟨he, hp⟩, rfl⟩
  exact mem_of_superset (hImage.mem_nhds hpImage) (image_mono inter_subset_right)

/-- The actual restriction to an open regular set is an actual open map. -/
theorem isOpenMap_domRestrict_of_invertible (f : Plane → Plane) (V : Set Plane) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hInv : ∀ p ∈ V, (fderiv ℝ f p).IsInvertible) :
    IsOpenMap (V.domRestrict f) := by
  intro t ht
  have hX : IsOpen ((Subtype.val : V → Plane) '' t) := hV.isOpenMap_subtype_val t ht
  have hXV : ((Subtype.val : V → Plane) '' t) ⊆ V := by
    rintro p ⟨q, _, rfl⟩
    exact q.property
  have ho := isOpen_image_of_invertible f ((Subtype.val : V → Plane) '' t) hX
    (hf.mono hXV) (fun p hp => hInv p (hXV hp))
  change IsOpen ((fun x : V => f (x : Plane)) '' t)
  simpa only [image_image] using ho

/-- A proved injective regular restriction supplies a genuine partial homeomorphism. -/
theorem exists_openPartialHomeomorph (f : Plane → Plane) (V : Set Plane) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hInj : InjOn f V)
    (hInv : ∀ p ∈ V, (fderiv ℝ f p).IsInvertible) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = f ∧ e.source = V ∧ e.target = f '' V := by
  let pe := hInj.toPartialEquiv f V
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hf.continuousOn
    (isOpenMap_domRestrict_of_invertible f V hV hf hInv) hV
  exact ⟨e, rfl, rfl, rfl⟩

/-- The genuine inverse is smooth on its actual image; no inverse smoothness is assumed. -/
theorem inverse_contDiffOn (e : OpenPartialHomeomorph Plane Plane)
    (hf : ContDiffOn ℝ ∞ (e : Plane → Plane) e.source)
    (hInv : ∀ p ∈ e.source, (fderiv ℝ (e : Plane → Plane) p).IsInvertible) :
    ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target := by
  intro q hq
  have hp : e.symm q ∈ e.source := e.map_target hq
  have hAt : ContDiffAt ℝ ∞ (e : Plane → Plane) (e.symm q) :=
    (hf (e.symm q) hp).contDiffAt (e.open_source.mem_nhds hp)
  rcases hInv (e.symm q) hp with ⟨A, hA⟩
  have hd : HasFDerivAt (e : Plane → Plane) (A : Plane →L[ℝ] Plane) (e.symm q) := by
    rw [hA]
    exact (hAt.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hq hd hAt).contDiffWithinAt

/-- Full source strip with its actual image and an actual smooth inverse. -/
theorem exists_boundary_projection_equiv (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a l r b : ℝ)
    (hal : a < l) (hlr : l ≤ r) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0)) :
    ∃ sL sR ε α : ℝ, ∃ e : OpenPartialHomeomorph Plane Plane,
      sL < l ∧ r < sR ∧ 0 < ε ∧ 0 < α ∧ Ioo sL sR ⊆ Ioo a b ∧
      (e : Plane → Plane) = projection G ∧ e.source = Ioo sL sR ×ˢ Ioo (-ε) ε ∧
      e.target = projection G '' (Ioo sL sR ×ˢ Ioo (-ε) ε) ∧ e.source ⊆ U ∧
      (∀ p ∈ e.source, (fderiv ℝ (projection G) p).IsInvertible ∧ α < radialDerivative G p) ∧
      ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target := by
  rcases exists_regular_injective_source_rectangle G U hU hf a l r b hal hlr hrb haxis hpos
    with ⟨sL, sR, ε, α, hLs, hRs, hε, hα, hSU, hSy, hSi, hSreg⟩
  let S := Ioo sL sR ×ˢ Ioo (-ε) ε
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hFs : ContDiffOn ℝ ∞ (projection G) S := (projection_contDiffOn G U hf).mono hSU
  rcases exists_openPartialHomeomorph (projection G) S hSo hFs hSi
    (fun p hp => (hSreg p hp).1) with ⟨e, he, hsource, htarget⟩
  have hFinv : ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target := by
    apply inverse_contDiffOn e
    · simpa only [he, hsource] using hFs
    · simpa only [he, hsource] using fun p hp => (hSreg p hp).1
  exact ⟨sL, sR, ε, α, e, hLs, hRs, hε, hα, hSy, he, hsource, htarget,
    hsource ▸ hSU, hsource ▸ hSreg, hFinv⟩

/-- The actual positive radial derivative makes every full source vertical slice monotone. -/
theorem radial_strictMonoOn (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (sL sR ε α : ℝ) (hα : 0 < α)
    (hSU : (Ioo sL sR ×ˢ Ioo (-ε) ε) ⊆ U)
    (hSlope : ∀ p ∈ Ioo sL sR ×ˢ Ioo (-ε) ε, α < radialDerivative G p)
    (y : ℝ) (hy : y ∈ Ioo sL sR) :
    StrictMonoOn (fun v : ℝ => radial G (y, v)) (Ioo (-ε) ε) := by
  have hLine : ContDiff ℝ ∞ (fun v : ℝ => (y, v)) := contDiff_const.prodMk contDiff_id
  have hc : ContDiffOn ℝ ∞ (fun v : ℝ => radial G (y, v)) (Ioo (-ε) ε) :=
    (radial_contDiffOn G U hf).comp hLine.contDiffOn (fun v hv => hSU ⟨hy, hv⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc.continuousOn
  intro v hv
  have hvI : v ∈ Ioo (-ε) ε := interior_subset hv
  have hp : (y, v) ∈ U := hSU ⟨hy, hvI⟩
  have hAt : ContDiffAt ℝ ∞ (radial G) (y, v) :=
    ((radial_contDiffOn G U hf) (y, v) hp).contDiffAt (hU.mem_nhds hp)
  have hd := (hAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v y).prodMk (hasDerivAt_id v))
  change 0 < deriv (radial G ∘ Prod.mk y) v
  rw [hd.deriv]
  exact hα.trans (hSlope (y, v) ⟨hy, hvI⟩)

/-- Actual source sign is equivalent to actual radial target sign on the proved source rectangle. -/
theorem radial_nonneg_iff (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (sL sR ε α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hSU : (Ioo sL sR ×ˢ Ioo (-ε) ε) ⊆ U)
    (hSlope : ∀ p ∈ Ioo sL sR ×ˢ Ioo (-ε) ε, α < radialDerivative G p)
    (hzero : ∀ y ∈ Ioo sL sR, radial G (y, 0) = 0)
    (p : Plane) (hp : p ∈ Ioo sL sR ×ˢ Ioo (-ε) ε) :
    0 ≤ p.2 ↔ 0 ≤ radial G p := by
  have hm := radial_strictMonoOn G U hU hf sL sR ε α hα hSU hSlope p.1 hp.1
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have he := hzero p.1 hp.1
  constructor
  · intro hv
    simpa only [he] using hm.monotoneOn hz hp.2 hv
  · intro hr
    by_contra hv
    have hn : p.2 < 0 := lt_of_not_ge hv
    have hc := hm hp.2 hz hn
    change radial G p < radial G (p.1, 0) at hc
    rw [he] at hc
    exact (not_lt_of_ge hr) hc

/-- Actual boundary height values force the actual tangential height derivative to vanish. -/
theorem height_fderiv_axis_y (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a b : ℝ)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (y : ℝ) (hy : y ∈ Ioo a b) : fderiv ℝ (height G) (y, 0) (1, 0) = 0 := by
  have hp := (haxis y hy).1
  have hd := (((height_contDiffOn G U hf) (y, 0) hp).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ)))
  have he : (fun z : ℝ => height G (z, 0)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    simpa [height] using congrArg (fun p : Space => p 2) (haxis z hz).2
  exact hc.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he)

/-- A genuine zero radial height column together with the boundary values annihilates DH. -/
theorem height_fderiv_axis_zero (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a b : ℝ)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (y : ℝ) (hy : y ∈ Ioo a b)
    (hvertical : fderiv ℝ (height G) (y, 0) (0, 1) = 0) :
    fderiv ℝ (height G) (y, 0) = 0 := by
  have hh := height_fderiv_axis_y G U hU hf a b haxis y hy
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) := by ext <;> simp
  rw [hw, map_add, map_smul, map_smul, hh, hvertical]
  simp

/-- Actual zero height derivative survives every actual smooth source change fixing the axis point. -/
theorem height_comp_fderiv_axis_zero (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a b : ℝ)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (y : ℝ) (hy : y ∈ Ioo a b)
    (hvertical : fderiv ℝ (height G) (y, 0) (0, 1) = 0)
    (P : Plane → Plane) (hP : ContDiffAt ℝ ∞ P (y, 0)) (hP0 : P (y, 0) = (y, 0)) :
    fderiv ℝ (height G ∘ P) (y, 0) = 0 := by
  have hd : DifferentiableAt ℝ (height G) (P (y, 0)) := by
    rw [hP0]
    exact (((height_contDiffOn G U hf) (y, 0) (haxis y hy).1).contDiffAt
      (hU.mem_nhds (haxis y hy).1)).differentiableAt (by simp)
  rw [fderiv_comp (y, 0) hd (hP.differentiableAt (by simp)), hP0,
    height_fderiv_axis_zero G U hU hf a b haxis y hy hvertical, ContinuousLinearMap.zero_comp]

/-- Actual compact derivative bounds yield a uniform O(radial coordinate) height bound. -/
theorem exists_uniform_height_bound (h : Plane → ℝ) (c l r d η : ℝ)
    (hcl : c < l) (hrd : r < d) (hη : 0 < η)
    (hf : ContDiffOn ℝ ∞ h (Ioo c d ×ˢ Ioo (-η) η))
    (hzero : ∀ y ∈ Ioo c d, h (y, 0) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc l r ×ˢ Icc (-η / 2) (η / 2), ‖h p‖ ≤ M * |p.2| := by
  let T := Ioo c d ×ˢ Ioo (-η) η
  let K := Icc l r ×ˢ Icc (-η / 2) (η / 2)
  have hTo : IsOpen T := isOpen_Ioo.prod isOpen_Ioo
  have hKT : K ⊆ T := by
    intro p hp
    exact ⟨⟨hcl.trans_le hp.1.1, hp.1.2.trans_lt hrd⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fderiv ℝ h) K :=
    ((hf.fderiv_of_isOpen hTo (m := ∞) (by simp)).continuousOn).mono hKT
  rcases hKc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p hp
  have hz : (p.1, (0 : ℝ)) ∈ K := ⟨hp.1, ⟨by linarith, by linarith⟩⟩
  have hdiff : ∀ q ∈ K, DifferentiableAt ℝ h q := by
    intro q hq
    exact ((hf q (hKT hq)).contDiffAt (hTo.mem_nhds (hKT hq))).differentiableAt (by simp)
  have hb : ∀ q ∈ K, ‖fderiv ℝ h q‖ ≤ max C 0 := fun q hq => (hC q hq).trans (le_max_left _ _)
  have hm : Convex ℝ K := (convex_Icc l r).prod (convex_Icc (-η / 2) (η / 2))
  have he := hm.norm_image_sub_le_of_norm_fderiv_le hdiff hb hz hp
  have hy : p.1 ∈ Ioo c d := (hKT hp).1
  have hnorm : ‖p - (p.1, (0 : ℝ))‖ = |p.2| := by
    have hs : p - (p.1, (0 : ℝ)) = (0, p.2) := by ext <;> simp
    rw [hs, Prod.norm_mk]
    simp
  simpa only [hzero p.1 hy, sub_zero, hnorm] using he

/-- Actual full-interval graph strip with a genuine smooth inverse and the exact side sign. -/
theorem exists_common_boundary_graph (G : Plane → Space) (U : Set Plane) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ G U) (a l r b : ℝ)
    (hal : a < l) (hlr : l ≤ r) (hrb : r < b)
    (haxis : ∀ y ∈ Ioo a b, (y, (0 : ℝ)) ∈ U ∧ G (y, 0) = ![y, 0, 0])
    (hpos : ∀ y ∈ Ioo a b, 0 < radialDerivative G (y, 0)) :
    ∃ sL sR ε α c d η : ℝ, ∃ e : OpenPartialHomeomorph Plane Plane, ∃ h : Plane → ℝ,
      sL < l ∧ r < sR ∧ 0 < ε ∧ 0 < α ∧ Ioo sL sR ⊆ Ioo a b ∧
      (e : Plane → Plane) = projection G ∧ e.source = Ioo sL sR ×ˢ Ioo (-ε) ε ∧
      e.target = projection G '' (Ioo sL sR ×ˢ Ioo (-ε) ε) ∧ e.source ⊆ U ∧
      (∀ p ∈ e.source, (fderiv ℝ (projection G) p).IsInvertible ∧ α < radialDerivative G p) ∧
      c < l ∧ r < d ∧ 0 < η ∧ Ioo c d ⊆ Ioo sL sR ∧
      (Ioo c d ×ˢ Ioo (-η) η) ⊆ e.target ∧
      ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target ∧
      ContDiffOn ℝ ∞ h (Ioo c d ×ˢ Ioo (-η) η) ∧
      (∀ q ∈ Ioo c d ×ˢ Ioo (-η) η,
        e.symm q ∈ e.source ∧ projection G (e.symm q) = q ∧
        G (e.symm q) = ![q.1, q.2, h q] ∧ (0 ≤ (e.symm q).2 ↔ 0 ≤ q.2)) ∧
      (∀ p ∈ e.source, e.symm (projection G p) = p) ∧
      (∀ y ∈ Ioo c d, e.symm (y, 0) = (y, 0) ∧ h (y, 0) = 0 ∧
        (fderiv ℝ (height G) (y, 0) (0, 1) = 0 → fderiv ℝ h (y, 0) = 0)) := by
  rcases exists_boundary_projection_equiv G U hU hf a l r b hal hlr hrb haxis hpos with
    ⟨sL, sR, ε, α, e, hLs, hRs, hε, hα, hSy, he, hsource, htarget, hSU, hreg, hInvSmooth⟩
  have hEq := projection_eqOn_compactAxis G a l r b hal hrb (fun y hy => (haxis y hy).2)
  have hKsource : compactAxis l r ⊆ e.source := by
    intro p hp
    rw [hsource]
    have hz : p.2 = 0 := by simpa using hp.2
    refine ⟨⟨hLs.trans_le hp.1.1, hp.1.2.trans_lt hRs⟩, ?_⟩
    rw [hz]
    exact ⟨by linarith, hε⟩
  have hKtarget : compactAxis l r ⊆ e.target := by
    intro p hp
    have hpEq : e p = p := by rw [he]; exact hEq hp
    simpa only [hpEq] using e.map_source (hKsource hp)
  let W := e.target ∩ (Ioo sL sR ×ˢ (univ : Set ℝ))
  have hWo : IsOpen W := e.open_target.inter (isOpen_Ioo.prod isOpen_univ)
  have hKW : compactAxis l r ⊆ W := by
    intro p hp
    exact ⟨hKtarget hp, ⟨⟨hLs.trans_le hp.1.1, hp.1.2.trans_lt hRs⟩, mem_univ _⟩⟩
  rcases exists_axis_rectangle l r hlr W hWo hKW with ⟨c, d, η, hcl, hrd, hη, hTW⟩
  let T := Ioo c d ×ˢ Ioo (-η) η
  have hTe : T ⊆ e.target := fun q hq => (hTW hq).1
  have hTy : Ioo c d ⊆ Ioo sL sR := by
    intro y hy
    exact (hTW (⟨hy, ⟨by linarith, hη⟩⟩ : (y, (0 : ℝ)) ∈ T)).2.1
  let h : Plane → ℝ := height G ∘ e.symm
  have hSmooth : ContDiffOn ℝ ∞ h T :=
    (height_contDiffOn G U hf).comp (hInvSmooth.mono hTe)
      (fun q hq => hSU (e.map_target (hTe hq)))
  have hSlope : ∀ p ∈ Ioo sL sR ×ˢ Ioo (-ε) ε, α < radialDerivative G p := by
    intro p hp
    exact (hreg p (hsource ▸ hp)).2
  have hS0 : ∀ y ∈ Ioo sL sR, radial G (y, 0) = 0 := by
    intro y hy
    simpa [radial] using congrArg (fun v : Space => v 1) (haxis y (hSy hy)).2
  refine ⟨sL, sR, ε, α, c, d, η, e, h, hLs, hRs, hε, hα, hSy, he, hsource,
    htarget, hSU, hreg, hcl, hrd, hη, hTy, hTe, hInvSmooth, hSmooth, ?_, ?_, ?_⟩
  · intro q hq
    have hp : e.symm q ∈ e.source := e.map_target (hTe hq)
    have hi : projection G (e.symm q) = q := by rw [← he]; exact e.right_inv (hTe hq)
    refine ⟨hp, hi, ?_, ?_⟩
    · ext i
      fin_cases i
      · simpa using congrArg Prod.fst hi
      · simpa using congrArg Prod.snd hi
      · rfl
    · have hs := radial_nonneg_iff G U hU hf sL sR ε α hε hα (hsource ▸ hSU)
        hSlope hS0 (e.symm q) (hsource ▸ hp)
      have hr : radial G (e.symm q) = q.2 := congrArg Prod.snd hi
      rwa [hr] at hs
  · intro p hp
    rw [← he]
    exact e.left_inv hp
  · intro y hy
    have hyS := hTy hy
    have hp : (y, (0 : ℝ)) ∈ e.source := by
      rw [hsource]
      exact ⟨hyS, ⟨by linarith, hε⟩⟩
    have hForward : e (y, 0) = (y, 0) := by
      rw [he]
      apply Prod.ext
      · simpa using congrArg (fun v : Space => v 0) (haxis y (hSy hyS)).2
      · simpa using congrArg (fun v : Space => v 1) (haxis y (hSy hyS)).2
    have hBackward : e.symm (y, 0) = (y, 0) := by
      calc
        e.symm (y, 0) = e.symm (e (y, 0)) := congrArg e.symm hForward.symm
        _ = (y, 0) := e.left_inv hp
    refine ⟨hBackward, ?_, ?_⟩
    · change height G (e.symm (y, 0)) = 0
      rw [hBackward]
      simpa [height] using congrArg (fun v : Space => v 2) (haxis y (hSy hyS)).2
    · intro hvertical
      have hq : (y, (0 : ℝ)) ∈ e.target := hTe ⟨hy, ⟨by linarith, hη⟩⟩
      have hAt : ContDiffAt ℝ ∞ (e.symm : Plane → Plane) (y, 0) :=
        (hInvSmooth (y, 0) hq).contDiffAt (e.open_target.mem_nhds hq)
      exact height_comp_fderiv_axis_zero G U hU hf a b haxis y (hSy hyS) hvertical
        e.symm hAt hBackward

/-- The constructed open target strip contains the full closed one-sided compact strip. -/
theorem closed_half_strip_subset (c l r d η : ℝ) (hcl : c < l) (hrd : r < d)
    (hη : 0 < η) : Icc l r ×ˢ Icc 0 (η / 2) ⊆ Ioo c d ×ˢ Ioo (-η) η := by
  intro p hp
  exact ⟨⟨hcl.trans_le hp.1.1, hp.1.2.trans_lt hrd⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

end KnotHolonomy.Geometry.CompactBoundaryStripGraph



