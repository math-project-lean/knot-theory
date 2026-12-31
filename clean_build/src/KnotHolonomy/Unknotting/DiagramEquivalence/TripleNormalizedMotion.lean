import KnotHolonomy.Unknotting.DiagramEquivalence.CommonTripleCoordinates
import KnotHolonomy.Unknotting.DiagramEquivalence.CutoffDiskControl

/-!
# Actual normalized RIII motion on complete fixed source arcs

One coherent actual GoodTests coordinate package is rescaled and composed
with one actual jointly smooth cutoff family. The common chart is a coordinate
map only. No exterior matching or Reidemeister generator is asserted.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalizedMotion
open CommonTripleCoordinates GenericPlanarMovie PlanarMovieJets
open TripleBranchNormalForm UniformCutoffMotions

/-- Actual simultaneous spatial scaling and fixed conversion to pair coordinates. -/
def scaledPlaneToProd (δ : ℝ) (hδ : δ ≠ 0) : Plane ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun z := (δ*z 0,δ*z 1)
  invFun w := ![w.1/δ,w.2/δ]
  left_inv z := by ext i; fin_cases i <;> simp [hδ]
  right_inv w := by ext <;> exact mul_div_cancel₀ _ hδ
  contMDiff_toFun := ((contDiff_const.mul (show ContDiff ℝ ∞ (fun z : Plane => z 0) from by fun_prop)).prodMk
    (contDiff_const.mul (show ContDiff ℝ ∞ (fun z : Plane => z 1) from by fun_prop))).contMDiff
  contMDiff_invFun := (contDiff_pi.mpr (by
    intro i; fin_cases i <;> simp <;> fun_prop)).contMDiff

@[simp] theorem scaledPlaneToProd_apply (δ : ℝ) (hδ : δ ≠ 0) (z : Plane) :
    scaledPlaneToProd δ hδ z = (δ*z 0,δ*z 1) := rfl

/-- The actual raw model has precisely the required common spatial/time scaling. -/
theorem scaled_uncutModel (δ τ s : ℝ) (hδ : δ ≠ 0) (i : Fin 3) :
    scaledPlaneToProd δ hδ (TripleCutoffMotion.uncutModel τ i s) =
      tripleModel (δ*τ) i (δ*s) := by
  fin_cases i <;> ext <;> simp [TripleCutoffMotion.uncutModel,tripleModel] <;> ring

/-- Compose genuine families with the normalized cutoff in actual coordinates. -/
def composeMotion (e : Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (R : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (C : ℝ → Plane ≃ₘ[ℝ] Plane) (δ τ : ℝ) :
    PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane :=
  (R (δ*τ)).trans (CommonPlaneChart.conjugateFamily e.symm C τ)

@[simp] theorem composeMotion_apply (e : Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (R : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (C : ℝ → Plane ≃ₘ[ℝ] Plane) (δ τ : ℝ) (z : PlanarMovieJets.Plane) :
    composeMotion e R C δ τ z = e (C τ (e.symm (R (δ*τ) z))) := rfl

 theorem composeMotion_contDiff (e : Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (R : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (C : ℝ → Plane ≃ₘ[ℝ] Plane) (δ : ℝ)
    (hR : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => R p.1 p.2))
    (hC : ContDiff ℝ ∞ (fun p : ℝ × Plane => C p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => composeMotion e R C δ p.1 p.2) := by
  have hscaled : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => R (δ*p.1) p.2) :=
    hR.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  exact e.contDiff.comp (hC.comp (contDiff_fst.prodMk (e.symm.contDiff.comp hscaled)))

 theorem composeMotion_inverse_contDiff (e : Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (R : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (C : ℝ → Plane ≃ₘ[ℝ] Plane) (δ : ℝ)
    (hRi : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => (R p.1).symm p.2))
    (hCi : ContDiff ℝ ∞ (fun p : ℝ × Plane => (C p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => (composeMotion e R C δ p.1).symm p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane =>
    (R (δ*p.1)).symm (e ((C p.1).symm (e.symm p.2))))
  have hc := e.contDiff.comp (hCi.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  exact hRi.comp ((contDiff_const.mul contDiff_fst).prodMk hc)





/-- One actual normalizing family, retaining its coherent coarse coordinates
and the SAME actual cutoff disk-control witnesses for later exterior work. -/
structure NormalizedData {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane}
    (D : CoordinateData H a x (basePoint H a x) U) (δ : ℝ) where
  scale_pos : 0 < δ
  scale_le_radius : δ ≤ D.radius
  time_small : δ/4 < D.timeRadius
  chart : Plane ≃ₘ[ℝ] PlanarMovieJets.Plane
  chart_apply : ∀ z, chart z = D.planeChart (δ*z 0,δ*z 1)
  chart_zero : chart 0 = basePoint H a x
  arcs : Fin 3 → Reidemeister.SourceArc
  arcs_formula : ∀ i s, (arcs i).chart s = (D.fixedArcs i).chart ((δ/D.radius)*s)
  arcs_base : ∀ i, (arcs i).chart 0 = Circle.exp (x.2 i)
  arcs_subset : ∀ i, (arcs i).chart.target ⊆ (D.fixedArcs i).chart.target
  arcs_disjoint : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target
  sourceMotion : ℝ → CircleDiffeomorphism
  sourceMotion_eq : ∀ τ, sourceMotion τ = D.sourceMotion (δ*τ)
  sourceMotion_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => sourceMotion p.1 p.2)
  sourceMotion_inverse_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => (sourceMotion p.1).symm p.2)
  sourceMotion_zero : ∀ z, sourceMotion 0 z = z
  sourceMotion_fixed : ∀ τ z, (∀ i, z ∉ (D.carriers i).chart.target) → sourceMotion τ z = z
  cutoffMotion : ℝ → Plane ≃ₘ[ℝ] Plane
  cutoffSupport : Set Plane
  cutoffSupport_compact : IsCompact cutoffSupport
  cutoffMotion_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => cutoffMotion p.1 p.2)
  cutoffMotion_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => (cutoffMotion p.1).symm p.2)
  cutoffMotion_zero : ∀ z, cutoffMotion 0 z = z
  cutoffMotion_fixed : ∀ τ z, z ∉ cutoffSupport → cutoffMotion τ z = z
  cutoffMotion_arcs : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, s ∈ Icc (-10 : ℝ) 10 →
    cutoffMotion τ (TripleCutoffMotion.uncutModel τ i s) = Reidemeister.riiiTemplate τ i s
  cutoffMotion_disk_inverse : ∀ τ ∈ cutoffInterval, ∀ z ∈ Reidemeister.modelDisk,
    (cutoffMotion τ).symm z = ![z 0,z 1/TripleCutoffMotion.cutoffUnit τ (z 0)] ∧
    (cutoffMotion τ).symm z ∈ CutoffDiskControl.controlRectangle ∧
    |(cutoffMotion τ).symm z 0| < 5 ∧ |(cutoffMotion τ).symm z 1| < 10
  cutoffMotion_disk_preimage : ∀ τ ∈ cutoffInterval,
    (cutoffMotion τ) ⁻¹' Reidemeister.modelDisk ⊆ CutoffDiskControl.controlRectangle
  cutoffMotion_endpoint : ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
    (∀ v : unitInterval, ∀ z, z ∉ cutoffSupport → Φ (v,z) = z) ∧ ∀ z, Φ.final z = cutoffMotion τ z
  planeMotion : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane
  planeMotion_formula : ∀ τ z,
    planeMotion τ z = chart (cutoffMotion τ (chart.symm (D.planeMotion (δ*τ) z)))
  planeSupport : Set PlanarMovieJets.Plane
  planeSupport_eq : planeSupport = D.planeSupport ∪ chart '' cutoffSupport
  planeSupport_compact : IsCompact planeSupport
  planeMotion_smooth : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => planeMotion p.1 p.2)
  planeMotion_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => (planeMotion p.1).symm p.2)
  planeMotion_zero : ∀ z, planeMotion 0 z = z
  planeMotion_fixed : ∀ τ z, z ∉ planeSupport → planeMotion τ z = z
  planeMotion_endpoint : ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, PlanarMovieJets.Plane) ∞ PlanarMovieJets.Plane,
    (∀ v : unitInterval, ∀ z, z ∉ planeSupport → Φ (v,z) = z) ∧ ∀ z, Φ.final z = planeMotion τ z
  literal_identity : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, |s| < 10 →
    planeMotion τ (planeFamily H a (x.1+δ*τ) (sourceMotion τ ((arcs i).chart s))) =
      chart (Reidemeister.riiiTemplate τ i s)

/-- Construct the normalized movie from one actually constructed physical
coordinate package, by an explicit further shrinking and actual composition. -/
theorem exists_normalized_motion {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ D.radius) (htime : δ/4 < D.timeRadius) :
    Nonempty (NormalizedData D δ) := by
  obtain ⟨C,L,hL,hC,hCi,hC0,hCfix,hCarcs,hCdisk,hCpre,hCpath⟩ :=
    CutoffDiskControl.exists_uniform_riii_cutoff_disk_control
  let q := δ/D.radius
  have hq : 0 < q := div_pos hδ D.radius_pos
  have hq1 : q ≤ 1 := (div_le_one D.radius_pos).mpr hδr
  let arcs := fun i : Fin 3 => shrinkSourceArc (D.fixedArcs i) q hq hq1
  let e := (scaledPlaneToProd δ hδ.ne').trans D.planeChart
  let Q := composeMotion e D.planeMotion C δ
  let K := D.planeSupport ∪ e '' L
  have houtsideA : ∀ z, z ∉ K → z ∉ D.planeSupport :=
    fun z hz h => hz (Or.inl h)
  have houtsideC : ∀ z, z ∉ K → e.symm z ∉ L := by
    intro z hz h
    exact hz (Or.inr ⟨e.symm z,h,e.apply_symm_apply z⟩)
  have hparam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun p : ℝ × Circle => (δ*p.1,p.2)) :=
    (((show ContDiff ℝ ∞ (fun t : ℝ => δ*t) from by fun_prop).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  refine ⟨{
    scale_pos := hδ, scale_le_radius := hδr, time_small := htime,
    chart := e, chart_apply := fun z => rfl, chart_zero := ?_,
    arcs := arcs, arcs_formula := fun i s => rfl, arcs_base := ?_,
    arcs_subset := fun i => shrinkSourceArc_target_subset (D.fixedArcs i) q hq hq1,
    arcs_disjoint := fun i j hij => (D.fixedArcs_disjoint i j hij).mono
      (shrinkSourceArc_target_subset (D.fixedArcs i) q hq hq1)
      (shrinkSourceArc_target_subset (D.fixedArcs j) q hq hq1),
    sourceMotion := fun τ => D.sourceMotion (δ*τ), sourceMotion_eq := fun τ => rfl,
    sourceMotion_smooth := D.sourceMotion_smooth.comp hparam,
    sourceMotion_inverse_smooth := D.sourceMotion_inverse_smooth.comp hparam,
    sourceMotion_zero := ?_, sourceMotion_fixed := fun τ z hz => D.sourceMotion_fixed (δ*τ) z hz,
    cutoffMotion := C, cutoffSupport := L, cutoffSupport_compact := hL,
    cutoffMotion_smooth := hC, cutoffMotion_inverse_smooth := hCi,
    cutoffMotion_zero := hC0, cutoffMotion_fixed := hCfix,
    cutoffMotion_arcs := hCarcs, cutoffMotion_disk_inverse := hCdisk,
    cutoffMotion_disk_preimage := hCpre, cutoffMotion_endpoint := hCpath,
    planeMotion := Q, planeMotion_formula := fun τ z => rfl,
    planeSupport := K, planeSupport_eq := rfl,
    planeSupport_compact := D.planeSupport_compact.union (hL.image e.continuous),
    planeMotion_smooth := composeMotion_contDiff e D.planeMotion C δ D.planeMotion_smooth hC,
    planeMotion_inverse_smooth := composeMotion_inverse_contDiff e D.planeMotion C δ D.planeMotion_inverse_smooth hCi,
    planeMotion_zero := ?_, planeMotion_fixed := ?_, planeMotion_endpoint := ?_, literal_identity := ?_ }⟩
  · change D.planeChart (δ*(0 : Plane) 0,δ*(0 : Plane) 1) = _
    simpa only [Pi.zero_apply,mul_zero,Prod.zero_eq_mk] using D.planeChart_zero
  · intro i
    change (D.fixedArcs i).chart (q*0) = _
    rw [mul_zero,D.fixedArcs_base]
  · intro z
    simpa only [mul_zero] using D.sourceMotion_zero z
  · intro z
    change e (C 0 (e.symm (D.planeMotion (δ*0) z))) = z
    rw [mul_zero,D.planeMotion_zero,hC0,e.apply_symm_apply]
  · intro τ z hz
    change e (C τ (e.symm (D.planeMotion (δ*τ) z))) = z
    rw [D.planeMotion_fixed (δ*τ) z (houtsideA z hz),hCfix τ (e.symm z) (houtsideC z hz),e.apply_symm_apply]
  · intro τ
    obtain ⟨ΦA,hΦA,hEndA⟩ := D.planeMotion_endpoint (δ*τ)
    obtain ⟨ΦC,hΦC,hEndC⟩ := hCpath τ
    refine ⟨ΦA.trans (CommonPlaneChart.conjugateDiffeotopy e.symm ΦC),?_,?_⟩
    · intro v z hz
      rw [TauCeti.Diffeotopy.trans_apply,hΦA v z (houtsideA z hz),CommonPlaneChart.conjugateDiffeotopy_apply]
      change e (ΦC (v,e.symm z)) = z
      rw [hΦC v (e.symm z) (houtsideC z hz),e.apply_symm_apply]
    · intro z
      rw [TauCeti.Diffeotopy.final_trans]
      change e (ΦC.final (e.symm (ΦA.final z))) = e (C τ (e.symm (D.planeMotion (δ*τ) z)))
      rw [hEndA,hEndC]
  · intro τ hτ i s hs
    have hτabs : |τ| ≤ 1/4 := abs_le.mpr hτ
    have ht : |δ*τ| < D.timeRadius := by
      rw [abs_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left hτabs hδ.le).trans_lt (by simpa only [div_eq_mul_inv,one_mul] using htime)
    have hqs : |q*s| < 10 := by
      rw [abs_mul,abs_of_pos hq]
      exact (mul_le_of_le_one_left (abs_nonneg s) hq1).trans_lt hs
    have hscale : D.radius*(q*s) = δ*s := by
      dsimp [q]
      field_simp [D.radius_pos.ne']
    have hraw := D.literal_identity ht i hqs
    rw [hscale] at hraw
    change e (C τ (e.symm (D.planeMotion (δ*τ)
      (planeFamily H a (x.1+δ*τ) (D.sourceMotion (δ*τ) ((D.fixedArcs i).chart (q*s))))))) = _
    rw [hraw]
    have heRaw : e (TripleCutoffMotion.uncutModel τ i s) = D.planeChart (tripleModel (δ*τ) i (δ*s)) :=
      congrArg D.planeChart (scaled_uncutModel δ τ s hδ.ne' i)
    rw [← heRaw,e.symm_apply_apply,hCarcs τ hτ i s (abs_le.mp hs.le)]

/-- One physical package gives this construction for ALL sufficiently small
positive scales, on the entire fixed literal source interval. -/
theorem exists_all_small_scales {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Nonempty (NormalizedData D δ) := by
  let ε := min D.radius D.timeRadius
  have hε : 0 < ε := lt_min D.radius_pos D.timeRadius_pos
  refine ⟨ε,hε,?_⟩
  intro δ hδ hδε
  have hdr : δ ≤ D.radius := (hδε.trans_le (min_le_left _ _)).le
  have hdt : δ/4 < D.timeRadius := by
    have hh : δ < D.timeRadius := hδε.trans_le (min_le_right _ _)
    linarith
  exact exists_normalized_motion D δ hδ hdr hdt

/-- Actual GoodTests construct the SAME coherent physical coordinate data,
and then actual normalized joint motions for all sufficiently small scales. -/
theorem generic_triple_normalized_motion {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hUbase : basePoint H a x ∈ U) :
    ∃ D : CoordinateData H a x (basePoint H a x) U,
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Nonempty (NormalizedData D δ) := by
  obtain ⟨D⟩ := generic_triple_common_coordinates_physical hH hg x hx hz U hU hUbase
  exact ⟨D,exists_all_small_scales D⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalizedMotion


