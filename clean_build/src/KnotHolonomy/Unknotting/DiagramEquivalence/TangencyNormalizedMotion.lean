import KnotHolonomy.Unknotting.DiagramEquivalence.CommonTangencyCoordinates
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalizedMotion

/-!
# Actual buffered normalized RII motion from one coherent witness

The SAME chosen raw normal form and common coordinates supply a signed
quadratic time scaling, an anisotropic physical chart and an actual joint
source family. A single compactly supported cutoff family on a sufficiently
large rectangle is composed with the actual physical plane family. Genuine
larger source charts and a stationary collar are proved; exterior matching,
height order and a Reidemeister generator are not asserted here.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyNormalizedMotion
open PlanarMovieJets GenericPlanarMovie TangencyBranchNormalForm
open TangencyMoveLocalization TangencySourceArcs SourceArcDiffeomorphism CommonTangencyCoordinates UniformCutoffMotions

/-- The actual parabola buffer requires more than a rectangle of radius 200. -/
def controlRectangle : Set Plane := Set.pi univ (fun _ : Fin 2 => Icc (-1000 : ℝ) 1000)

theorem controlRectangle_isCompact : IsCompact controlRectangle :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem mem_controlRectangle_of_abs (z : Plane) (hz : ∀ i, |z i| ≤ 1000) :
    z ∈ controlRectangle := fun i _ => abs_le.mp (hz i)

theorem raw_twenty_mem_rectangle (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 2)
    (s : ℝ) (hs : |s| ≤ 20) : uncutModel τ i s ∈ controlRectangle := by
  have hs2 : s^2 ≤ 400 := by
    have hh := (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 20)).mpr hs
    norm_num [sq_abs] at hh
    exact hh
  apply mem_controlRectangle_of_abs
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [uncutModel] <;>
    apply abs_le.mpr <;> constructor <;> nlinarith [ht.1,ht.2,(abs_le.mp hs).1,(abs_le.mp hs).2,sq_nonneg s]

/-- One actual family controls the whole rectangle, closed twenty-arcs and
all explicit inverse points of the coordinate box of radius eight. -/
theorem exists_buffered_cutoff_motion :
    ∃ (V : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (V p.1).symm p.2) ∧
      (∀ z, V 0 z = z) ∧ (∀ τ z, z ∉ L → V τ z = z) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ controlRectangle,
        V τ z = ![z 0,cutoffUnit τ (z 0)*z 1]) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, |s| ≤ 20 →
        V τ (uncutModel τ i s) = Reidemeister.riiTemplate τ i s) ∧
      (∀ τ ∈ cutoffInterval, ∀ z : Plane, (∀ j, |z j| ≤ 8) →
        (V τ).symm z = ![z 0,z 1/cutoffUnit τ (z 0)] ∧
        (V τ).symm z ∈ controlRectangle ∧ |(V τ).symm z 0| ≤ 8 ∧ |(V τ).symm z 1| ≤ 16) ∧
      ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ u : unitInterval, ∀ z, z ∉ L → Φ (u,z) = z) ∧ ∀ z, Φ.final z = V τ z := by
  let v : ℝ × ℝ → ℝ := fun p => cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (rii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x) :=
    fun t ht x => rii_unit_pos t x (abs_lt.mpr ht)
  have hz : ∀ x, v (0,x) = 1 := by intro x; simp [v,cutoffUnit]
  obtain ⟨V,L,hL,hV,hVi,hV0,hFix,hRect,hPath⟩ :=
    exists_uniform_vertical_motion v hv hp hz controlRectangle controlRectangle_isCompact
  refine ⟨V,L,hL,hV,hVi,hV0,hFix,hRect,?_,?_,hPath⟩
  · intro τ ht i s hs
    exact (hRect τ ht _ (raw_twenty_mem_rectangle τ ht i s hs)).trans
      (cutoff_scale_model τ ht.2 i s)
  · intro τ ht z h8
    have hl := (CutoffDiskControl.rii_unit_bounds τ ht (z 0)).1
    have hvp : 0 < cutoffUnit τ (z 0) := by linarith
    let w : Plane := ![z 0,z 1/cutoffUnit τ (z 0)]
    have hw0 : |w 0| ≤ 8 := h8 0
    have hw1 : |w 1| ≤ 16 := by
      change |z 1/cutoffUnit τ (z 0)| ≤ 16
      rw [abs_div,abs_of_pos hvp]
      apply (div_le_iff₀ hvp).mpr
      nlinarith [h8 1]
    have hw : w ∈ controlRectangle := by
      apply mem_controlRectangle_of_abs
      intro j
      fin_cases j
      · exact hw0.trans (by norm_num)
      · exact hw1.trans (by norm_num)
    have hScale : ![w 0,v (τ,w 0)*w 1] = z := by
      ext j
      fin_cases j
      · rfl
      · exact mul_div_cancel₀ _ hvp.ne'
    have hForward : V τ w = z := (hRect τ ht w hw).trans hScale
    have hInv : (V τ).symm z = w := by
      rw [← hForward,(V τ).symm_apply_apply]
    rw [hInv]
    exact ⟨rfl,hw,hw0,hw1⟩

/-- Anisotropic scaling appropriate to an actual quadratic tangency. -/
def scaledPlaneToProd (d : ℝ) (hd : d ≠ 0) : Plane ≃ₘ[ℝ] Source where
  toFun z := (d*z 0,d^2*z 1)
  invFun w := ![w.1/d,w.2/d^2]
  left_inv z := by ext i; fin_cases i <;> simp [hd]
  right_inv w := by
    apply Prod.ext
    · exact mul_div_cancel₀ _ hd
    · exact mul_div_cancel₀ _ (pow_ne_zero 2 hd)
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun z : Plane => (d*z 0,d^2*z 1)) from by fun_prop).contMDiff
  contMDiff_invFun := (contDiff_pi.mpr (by intro i; fin_cases i <;> simp <;> fun_prop)).contMDiff

/-- Fixed translation identifies centered coordinates with actual plane points. -/
def translatePlane (p : Plane) : Plane ≃ₘ[ℝ] Plane where
  toFun z := p+z
  invFun z := z-p
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun z : Plane => p+z) from by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun z : Plane => z-p) from by fun_prop).contMDiff

/-- The sign of the actual time scale is retained, without an orientation assumption. -/
theorem scaled_uncutModel {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (d τ s : ℝ) (hd : d ≠ 0) (i : Fin 2) :
    scaledPlaneToProd d hd (uncutModel τ i s) = rawModel R.scale (R.scale*d^2*τ) i (d*s) := by
  change (d*uncutModel τ i s 0,d^2*uncutModel τ i s 1) = _
  fin_cases i <;> ext <;> simp [uncutModel,rawModel]
  field_simp [R.scale_ne_zero]

/-- The genuine larger source chart is defined on (-20,20). -/
def expandedChart (B : Reidemeister.SourceArc) : OpenPartialHomeomorph ℝ Circle :=
  (TripleSourceArcs.sourceDilation (1/2) (by norm_num)).toHomeomorph.toOpenPartialHomeomorph.trans B.chart

@[simp] theorem expandedChart_apply (B : Reidemeister.SourceArc) (s : ℝ) :
    expandedChart B s = B.chart ((1/2)*s) := rfl

theorem expandedChart_source (B : Reidemeister.SourceArc) :
    (expandedChart B).source = Ioo (-20 : ℝ) 20 := by
  ext s
  change (s ∈ (univ : Set ℝ) ∧ (1/2)*s ∈ B.chart.source) ↔ s ∈ Ioo (-20 : ℝ) 20
  rw [B.source_eq]
  simp only [mem_univ,true_and,mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem expandedChart_target (B : Reidemeister.SourceArc) :
    (expandedChart B).target = B.chart.target := by
  ext z
  change (z ∈ B.chart.target ∧ B.chart.symm z ∈ (univ : Set ℝ)) ↔ z ∈ B.chart.target
  simp

theorem expandedChart_smooth (B : Reidemeister.SourceArc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (expandedChart B) (expandedChart B).source ∧
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (expandedChart B).symm (expandedChart B).target := by
  constructor
  · exact B.smooth.comp ((TripleSourceArcs.sourceDilation (1/2) (by norm_num)).contMDiff.contMDiffOn.mono
      inter_subset_left) inter_subset_right
  · exact (TripleSourceArcs.sourceDilation (1/2) (by norm_num)).symm.contMDiff.comp_contMDiffOn
      (B.inverse_smooth.mono inter_subset_left)

/-- One coherent normalized actual family, including a genuine source buffer
and the SAME actual cutoff motion on the whole large rectangle. -/
structure NormalizedData {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) (d : ℝ) where
  scale_pos : 0 < d
  scale_le_half_radius : d ≤ C.r/2
  time_small : |R.scale| *d^2/4 ≤ C.δ
  chart : Plane ≃ₘ[ℝ] Plane
  chart_apply : ∀ z, chart z = eventPoint H a x+C.e (d*z 0,d^2*z 1)
  chart_zero : chart 0 = eventPoint H a x
  arcs : Fin 2 → Reidemeister.SourceArc
  arcs_formula : ∀ i s, (arcs i).chart s = (C.arcs i).chart ((d/C.r)*s)
  arcs_base : ∀ i, (arcs i).chart 0 = Circle.exp (x.2 i)
  arcs_subset : ∀ i, (arcs i).chart.target ⊆ (C.arcs i).chart.target
  arcs_disjoint : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target
  wideArcs : Fin 2 → Reidemeister.SourceArc
  wide_formula : ∀ i u, (wideArcs i).chart u = (C.arcs i).chart ((2*d/C.r)*u)
  wide_subset : ∀ i, (wideArcs i).chart.target ⊆ (C.arcs i).chart.target
  wide_disjoint : ∀ i j, i ≠ j → Disjoint (wideArcs i).chart.target (wideArcs j).chart.target
  final_apply : ∀ i s, (arcs i).chart s = expandedChart (wideArcs i) s
  sourceMotion : ℝ → CircleDiffeomorphism
  sourceMotion_eq : ∀ τ, sourceMotion τ = C.ρ (R.scale*d^2*τ)
  sourceMotion_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => sourceMotion p.1 p.2)
  sourceMotion_inverse_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => (sourceMotion p.1).symm p.2)
  sourceMotion_zero : ∀ z, sourceMotion 0 z = z
  sourceMotion_fixed : ∀ τ z, (∀ i, z ∉ (C.supportArcs i).chart.target) → sourceMotion τ z = z
  cutoffMotion : ℝ → Plane ≃ₘ[ℝ] Plane
  cutoffSupport : Set Plane
  cutoffSupport_compact : IsCompact cutoffSupport
  cutoffMotion_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => cutoffMotion p.1 p.2)
  cutoffMotion_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => (cutoffMotion p.1).symm p.2)
  cutoffMotion_zero : ∀ z, cutoffMotion 0 z = z
  cutoffMotion_fixed : ∀ τ z, z ∉ cutoffSupport → cutoffMotion τ z = z
  cutoff_rectangle : ∀ τ ∈ cutoffInterval, ∀ z ∈ controlRectangle,
    cutoffMotion τ z = ![z 0,cutoffUnit τ (z 0)*z 1]
  cutoff_twenty : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, |s| ≤ 20 →
    cutoffMotion τ (uncutModel τ i s) = Reidemeister.riiTemplate τ i s
  cutoff_inverse_box : ∀ τ ∈ cutoffInterval, ∀ z : Plane, (∀ j, |z j| ≤ 8) →
    (cutoffMotion τ).symm z = ![z 0,z 1/cutoffUnit τ (z 0)] ∧
    (cutoffMotion τ).symm z ∈ controlRectangle ∧
    |(cutoffMotion τ).symm z 0| ≤ 8 ∧ |(cutoffMotion τ).symm z 1| ≤ 16
  cutoff_endpoint : ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
    (∀ u : unitInterval, ∀ z, z ∉ cutoffSupport → Φ (u,z) = z) ∧ ∀ z, Φ.final z = cutoffMotion τ z
  planeMotion : ℝ → Plane ≃ₘ[ℝ] Plane
  planeMotion_formula : ∀ τ z,
    planeMotion τ z = chart (cutoffMotion τ (chart.symm
      (eventPoint H a x+C.Ψ (R.scale*d^2*τ) (z-eventPoint H a x))))
  planeSupport : Set Plane
  planeSupport_eq : planeSupport = translatePlane (eventPoint H a x) '' C.K ∪ chart '' cutoffSupport
  planeSupport_compact : IsCompact planeSupport
  planeMotion_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => planeMotion p.1 p.2)
  planeMotion_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => (planeMotion p.1).symm p.2)
  planeMotion_zero : ∀ z, planeMotion 0 z = z
  planeMotion_fixed : ∀ τ z, z ∉ planeSupport → planeMotion τ z = z
  planeMotion_endpoint : ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
    (∀ u : unitInterval, ∀ z, z ∉ planeSupport → Φ (u,z) = z) ∧ ∀ z, Φ.final z = planeMotion τ z
  literal_twenty : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, |s| ≤ 20 →
    planeMotion τ (planeFamily H a (x.1+R.scale*d^2*τ)
      (sourceMotion τ (expandedChart (wideArcs i) s))) = chart (Reidemeister.riiTemplate τ i s)

/-- Build an actual normalized family directly from the SAME R and C.
The signed physical time is handled only by absolute bounds. -/
theorem exists_normalized_motion {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) (d : ℝ) (hd : 0 < d) (hdr : d ≤ C.r/2)
    (htime : |R.scale| *d^2/4 ≤ C.δ) : Nonempty (NormalizedData R C d) := by
  obtain ⟨V,L,hL,hV,hVi,hV0,hVfix,hRect,hTwenty,hInv,hVpath⟩ := exists_buffered_cutoff_motion
  let q := d/C.r
  have hq : 0 < q := div_pos hd C.r_pos
  have hqhalf : q ≤ 1/2 := (div_le_iff₀ C.r_pos).mpr (by linarith)
  have hq1 : q ≤ 1 := by linarith
  have hq2 : 0 < 2*q := by positivity
  have hq21 : 2*q ≤ 1 := by linarith
  let arcs := fun i : Fin 2 => shrinkSourceArc (C.arcs i) q hq hq1
  let wide := fun i : Fin 2 => shrinkSourceArc (C.arcs i) (2*q) hq2 hq21
  let T := translatePlane (eventPoint H a x)
  let e := ((scaledPlaneToProd d hd.ne').trans C.e).trans T
  let P := CommonPlaneChart.conjugateFamily T.symm C.Ψ
  let k := R.scale*d^2
  let Q := TripleNormalizedMotion.composeMotion e P V k
  let K := T '' C.K ∪ e '' L
  have hP : ContDiff ℝ ∞ (fun p : ℝ × Plane => P p.1 p.2) :=
    CommonPlaneChart.conjugateFamily_contDiff T.symm C.Ψ C.plane_smooth
  have hPi : ContDiff ℝ ∞ (fun p : ℝ × Plane => (P p.1).symm p.2) :=
    CommonPlaneChart.conjugateFamily_inverse_contDiff T.symm C.Ψ C.plane_inverse_smooth
  have hP0 : ∀ z, P 0 z = z := by
    intro z
    change T (C.Ψ 0 (T.symm z)) = z
    rw [C.plane_zero,T.apply_symm_apply]
  have houtsideA : ∀ z, z ∉ K → T.symm z ∉ C.K := by
    intro z hz h
    exact hz (Or.inl ⟨T.symm z,h,T.apply_symm_apply z⟩)
  have houtsideV : ∀ z, z ∉ K → e.symm z ∉ L := by
    intro z hz h
    exact hz (Or.inr ⟨e.symm z,h,e.apply_symm_apply z⟩)
  have hPfix : ∀ t z, z ∉ K → P t z = z := by
    intro t z hz
    change T (C.Ψ t (T.symm z)) = z
    rw [C.plane_fixed t _ (houtsideA z hz),T.apply_symm_apply]
  have hparam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun p : ℝ × Circle => (k*p.1,p.2)) :=
    (((show ContDiff ℝ ∞ (fun t : ℝ => k*t) from by fun_prop).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hwide (i : Fin 2) (s : ℝ) : expandedChart (wide i) s = (C.arcs i).chart (q*s) := by
    change (C.arcs i).chart ((2*q)*((1/2)*s)) = _
    congr 1
    ring
  have hfinal : ∀ i s, (arcs i).chart s = expandedChart (wide i) s := by
    intro i s
    rw [hwide]
    rfl
  have hliteral : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, |s| ≤ 20 →
      Q τ (planeFamily H a (x.1+k*τ) (C.ρ (k*τ) (expandedChart (wide i) s))) =
        e (Reidemeister.riiTemplate τ i s) := by
    intro τ hτ i s hs
    have ht : |k*τ| ≤ C.δ := by
      calc |k*τ| = |R.scale| *d^2*|τ| := by dsimp [k]; simp only [abs_mul,abs_pow,sq_abs]
           _ ≤ |R.scale| *d^2*(1/4) := mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (by positivity)
           _ ≤ C.δ := by simpa only [div_eq_mul_inv,one_mul] using htime
    have hqs : |q*s| ≤ 10 := by
      rw [abs_mul,abs_of_pos hq]
      nlinarith [mul_le_mul_of_nonneg_right hqhalf (abs_nonneg s)]
    obtain ⟨_,_,_,_,_,_,hTransport,hImage⟩ := C.closed_model i (k*τ) (q*s) ht hqs
    have hscale : C.r*(q*s) = d*s := rescale_product C.r d s C.r_pos.ne'
    rw [hscale] at hTransport hImage
    have hActual : coordinateBranch R i (k*τ) (d*s) =
        planeFamily H a (x.1+k*τ) (C.ρ (k*τ) ((C.arcs i).chart (q*s)))-eventPoint H a x := by
      rw [hTransport]
      fin_cases i <;> rfl
    have hImageActual : C.Ψ (k*τ)
        (planeFamily H a (x.1+k*τ) (C.ρ (k*τ) ((C.arcs i).chart (q*s)))-eventPoint H a x) =
        C.e (rawModel R.scale (k*τ) i (d*s)) := hActual ▸ hImage
    change e (V τ (e.symm (eventPoint H a x+C.Ψ (k*τ)
      (planeFamily H a (x.1+k*τ) (C.ρ (k*τ) (expandedChart (wide i) s))-eventPoint H a x)))) = _
    rw [hwide,hImageActual]
    have heRaw : e (uncutModel τ i s) = eventPoint H a x+C.e (rawModel R.scale (k*τ) i (d*s)) := by
      change eventPoint H a x+C.e (scaledPlaneToProd d hd.ne' (uncutModel τ i s)) = _
      rw [scaled_uncutModel]
    rw [← heRaw,e.symm_apply_apply,hTwenty τ hτ i s hs]
  refine ⟨{
    scale_pos := hd, scale_le_half_radius := hdr, time_small := htime,
    chart := e, chart_apply := fun z => rfl, chart_zero := ?_,
    arcs := arcs, arcs_formula := fun i s => rfl, arcs_base := ?_,
    arcs_subset := fun i => shrinkSourceArc_target_subset (C.arcs i) q hq hq1,
    arcs_disjoint := fun i j hij => (C.arcs_disjoint i j hij).mono
      (shrinkSourceArc_target_subset (C.arcs i) q hq hq1)
      (shrinkSourceArc_target_subset (C.arcs j) q hq hq1),
    wideArcs := wide, wide_formula := ?_,
    wide_subset := fun i => shrinkSourceArc_target_subset (C.arcs i) (2*q) hq2 hq21,
    wide_disjoint := fun i j hij => (C.arcs_disjoint i j hij).mono
      (shrinkSourceArc_target_subset (C.arcs i) (2*q) hq2 hq21)
      (shrinkSourceArc_target_subset (C.arcs j) (2*q) hq2 hq21),
    final_apply := hfinal,
    sourceMotion := fun τ => C.ρ (k*τ), sourceMotion_eq := fun τ => rfl,
    sourceMotion_smooth := C.source_smooth.comp hparam,
    sourceMotion_inverse_smooth := C.source_inverse_smooth.comp hparam,
    sourceMotion_zero := ?_, sourceMotion_fixed := fun τ z hz => C.source_fixed (k*τ) z hz,
    cutoffMotion := V, cutoffSupport := L, cutoffSupport_compact := hL,
    cutoffMotion_smooth := hV, cutoffMotion_inverse_smooth := hVi,
    cutoffMotion_zero := hV0, cutoffMotion_fixed := hVfix,
    cutoff_rectangle := hRect, cutoff_twenty := hTwenty, cutoff_inverse_box := hInv, cutoff_endpoint := hVpath,
    planeMotion := Q, planeMotion_formula := fun τ z => rfl,
    planeSupport := K, planeSupport_eq := rfl,
    planeSupport_compact := (C.K_compact.image T.continuous).union (hL.image e.continuous),
    planeMotion_smooth := TripleNormalizedMotion.composeMotion_contDiff e P V k hP hV,
    planeMotion_inverse_smooth := TripleNormalizedMotion.composeMotion_inverse_contDiff e P V k hPi hVi,
    planeMotion_zero := ?_, planeMotion_fixed := ?_, planeMotion_endpoint := ?_,
    literal_twenty := hliteral }⟩
  · change eventPoint H a x+C.e (d*(0 : Plane) 0,d^2*(0 : Plane) 1) = _
    simp only [Pi.zero_apply,mul_zero,← Prod.zero_eq_mk,C.e_zero,add_zero]
  · intro i
    change (C.arcs i).chart (q*0) = _
    rw [mul_zero,C.arcs_center]
  · intro i u
    change (C.arcs i).chart ((2*q)*u) = _
    congr 1
    dsimp [q]
    ring
  · intro z
    simpa only [mul_zero] using C.source_zero z
  · intro z
    change e (V 0 (e.symm (P (k*0) z))) = z
    rw [mul_zero,hP0,hV0,e.apply_symm_apply]
  · intro τ z hz
    change e (V τ (e.symm (P (k*τ) z))) = z
    rw [hPfix (k*τ) z hz,hVfix τ (e.symm z) (houtsideV z hz),e.apply_symm_apply]
  · intro τ
    obtain ⟨ΦA,hΦA,hEndA⟩ := C.plane_endpoint (k*τ)
    obtain ⟨ΦV,hΦV,hEndV⟩ := hVpath τ
    let ΦP := CommonPlaneChart.conjugateDiffeotopy T.symm ΦA
    refine ⟨ΦP.trans (CommonPlaneChart.conjugateDiffeotopy e.symm ΦV),?_,?_⟩
    · intro u z hz
      rw [TauCeti.Diffeotopy.trans_apply]
      have hPz : ΦP (u,z) = z := by
        change T (ΦA (u,T.symm z)) = z
        rw [hΦA u _ (houtsideA z hz),T.apply_symm_apply]
      rw [hPz,CommonPlaneChart.conjugateDiffeotopy_apply]
      change e (ΦV (u,e.symm z)) = z
      rw [hΦV u _ (houtsideV z hz),e.apply_symm_apply]
    · intro z
      rw [TauCeti.Diffeotopy.final_trans]
      change e (ΦV.final (e.symm (T (ΦA.final (T.symm z))))) = e (V τ (e.symm (T (C.Ψ (k*τ) (T.symm z)))))
      rw [hEndA,hEndV]

/-- The actual joint Circle family and its actual joint inverse construct an
identity-starting source diffeotopy, with no choice of endpoint paths. -/
def NormalizedData.sourceDiffeotopy {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) : TauCeti.Diffeotopy (𝓡 1) ∞ Circle := by
  have hp : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun p : unitInterval × Circle => ((p.1 : ℝ)*τ,p.2)) :=
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul contMDiff_const).prodMk contMDiff_snd
  refine {
    toDiffeomorph := {
      toEquiv := {
        toFun := fun p => (p.1,N.sourceMotion ((p.1 : ℝ)*τ) p.2)
        invFun := fun p => (p.1,(N.sourceMotion ((p.1 : ℝ)*τ)).symm p.2)
        left_inv := fun p => Prod.ext rfl ((N.sourceMotion ((p.1 : ℝ)*τ)).symm_apply_apply p.2)
        right_inv := fun p => Prod.ext rfl ((N.sourceMotion ((p.1 : ℝ)*τ)).apply_symm_apply p.2) }
      contMDiff_toFun := contMDiff_fst.prodMk (N.sourceMotion_smooth.comp hp)
      contMDiff_invFun := contMDiff_fst.prodMk (N.sourceMotion_inverse_smooth.comp hp) }
    fst_apply := fun p => rfl
    snd_apply_zero' := ?_ }
  intro z
  change N.sourceMotion (0*τ) z = z
  rw [zero_mul,N.sourceMotion_zero]

@[simp] theorem NormalizedData.sourceDiffeotopy_apply {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (u : unitInterval) (z : Circle) :
    N.sourceDiffeotopy τ (u,z) = N.sourceMotion ((u : ℝ)*τ) z := rfl

/-- Every source endpoint uses this one concrete path and fixes the exterior
of the original angular support arcs throughout the path. -/
theorem NormalizedData.source_endpoint {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) :
    (∀ u : unitInterval, ∀ z : Circle, (∀ i, z ∉ (C.supportArcs i).chart.target) →
      N.sourceDiffeotopy τ (u,z) = z) ∧
    ∀ z, (N.sourceDiffeotopy τ).final z = N.sourceMotion τ z := by
  constructor
  · intro u z hz
    exact N.sourceMotion_fixed ((u : ℝ)*τ) z hz
  · intro z
    simp only [TauCeti.Diffeotopy.final_apply,N.sourceDiffeotopy_apply]
    change N.sourceMotion (1*τ) z = N.sourceMotion τ z
    rw [one_mul]

/-- The final literal ten arcs use exactly the same actual normalized family. -/
theorem NormalizedData.literal_identity {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (i : Fin 2) (s : ℝ) (hs : |s| ≤ 10) :
    N.planeMotion τ (planeFamily H a (x.1+R.scale*d^2*τ)
      (N.sourceMotion τ ((N.arcs i).chart s))) = N.chart (Reidemeister.riiTemplate τ i s) := by
  rw [N.final_apply]
  exact N.literal_twenty τ ht i s (by linarith)

/-- The fixed template has an exact stationary collar from radius 3/2 onward. -/
theorem template_static (τ : ℝ) (i : Fin 2) (s : ℝ) (hs : 3/2 ≤ |s|) :
    Reidemeister.riiTemplate τ i s = Reidemeister.riiTemplate 0 i s := by
  simp [Reidemeister.riiTemplate,Reidemeister.cutoff_zero hs]

theorem NormalizedData.static_collar {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (i : Fin 2) (s : ℝ) (hs : 3/2 ≤ |s|) (h20 : |s| ≤ 20) :
    N.planeMotion τ (planeFamily H a (x.1+R.scale*d^2*τ)
      (N.sourceMotion τ (expandedChart (N.wideArcs i) s))) =
        planeFamily H a x.1 (expandedChart (N.wideArcs i) s) := by
  have hzero := N.literal_twenty 0 (by norm_num [cutoffInterval]) i s h20
  simp only [mul_zero,add_zero,N.sourceMotion_zero,N.planeMotion_zero] at hzero
  exact (N.literal_twenty τ ht i s h20).trans ((congrArg N.chart (template_static τ i s hs)).trans hzero.symm)

/-- The closed final arcs lie strictly inside the genuine larger source chart. -/
theorem NormalizedData.closed_final_mem_wide {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (i : Fin 2) (s : ℝ) (hs : |s| ≤ 10) :
    (N.arcs i).chart s ∈ (N.wideArcs i).chart.target := by
  rw [N.final_apply,← expandedChart_target]
  apply (expandedChart (N.wideArcs i)).map_source
  rw [expandedChart_source]
  exact abs_lt.mp (by linarith : |s| < 20)

/-- All sufficiently small positive scales preserve the SAME R/C witnesses. -/
theorem exists_all_small_scales {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε → Nonempty (NormalizedData R C d) := by
  let ε := min (C.r/2) (min 1 (C.δ/(|R.scale|+1)))
  have hs : 0 < |R.scale|+1 := by positivity
  have hε : 0 < ε := lt_min (half_pos C.r_pos) (lt_min (by norm_num) (div_pos C.δ_pos hs))
  refine ⟨ε,hε,?_⟩
  intro d hd hde
  have hdr : d ≤ C.r/2 := (hde.trans_le (min_le_left _ _)).le
  have hd1 : d ≤ 1 := (hde.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hds : d < C.δ/(|R.scale|+1) := hde.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hprod : d*(|R.scale|+1) < C.δ := (lt_div_iff₀ hs).mp hds
  have hd2 : d^2 ≤ d := by nlinarith
  have ht : |R.scale| *d^2/4 ≤ C.δ := by
    have hsq := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
    nlinarith [abs_nonneg R.scale]
  exact exists_normalized_motion R C d hd hdr ht

/-- Actual GoodTests RII data construct one coherent R/C pair and then actual
buffered normalized motions at EVERY sufficiently small positive scale. -/
theorem generic_rii_normalized_motion {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2),
      ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε → Nonempty (NormalizedData R C d) := by
  obtain ⟨R,C,_,_⟩ := generic_rii_common_coordinates hH hg x hx hz
  exact ⟨R,C,exists_all_small_scales R C⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyNormalizedMotion



