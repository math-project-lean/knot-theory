import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.FullContracts20261013.ASDReference
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCutoffForTheAngularForm

-- The affine argument decreases from one to zero on [ρ/2, ρ].
private theorem descendingCutoff :
  ∀ ρ : ℝ, 0 < ρ →
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) := by
  intro ρ hρ
  have hp : 0 < ρ / 2 := half_pos hρ
  let arg : ℝ → ℝ := fun x => (ρ - x) / (ρ / 2)
  have ha : ContDiff ℝ ∞ arg :=
    (contDiff_const.sub contDiff_id).div_const (ρ / 2)
  refine ⟨Real.smoothTransition ∘ arg, Real.smoothTransition.contDiff.comp ha,
    ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x _hx hx
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hp).mpr (by linarith)
  · intro x hx
    exact Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hx) hp)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)

-- Smoothness is checked on the total space. No value of R off O enters
-- the smoothness argument, even at a boundary point of O.
set_option maxHeartbeats 1500000 in
private theorem smoothAcrossBoundary :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (O H : Set P) (η₀ η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (R : P → ℝ) (χ : ℝ → ℝ),
    IsOpen O → IsClosed H → H ⊆ O →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O →
    ContDiff ℝ ∞ χ →
    (∀ q ∈ O, η q = χ (R q) • η₀ q) →
    (∀ q ∉ H, η q = 0) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) := by
  intro K d G P O H η₀ η R χ hO hH hHO hη₀ hR hχ hin hout t
  let π₀ : TangentBundle (𝓡 4) P → P := fun w => w.proj
  have hπ : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞ π₀ t :=
    Bundle.contMDiffAt_proj (TangentSpace (𝓡 4))
  by_cases ht : t.proj ∈ H
  · have hn : O ∈ 𝓝 (π₀ t) := hO.mem_nhds (hHO ht)
    have hv : π₀ ⁻¹' O ∈ 𝓝 t := hπ.continuousAt.preimage_mem_nhds hn
    have hr : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ (R ∘ π₀) t :=
      (hR.contMDiffAt hn).comp t hπ
    have hs := hχ.comp_contMDiffAt hr
    have he := hη₀.contMDiffAt hv
    refine (hs.mul he).congr_of_eventuallyEq ?_
    filter_upwards [hv] with w hw
    change η w.proj w.2 = χ (R w.proj) * η₀ w.proj w.2
    exact congrArg (fun f : TangentSpace (𝓡 4) w.proj →L[ℝ] ℝ => f w.2) (hin w.proj hw)
  · have hn : Hᶜ ∈ 𝓝 (π₀ t) := hH.isOpen_compl.mem_nhds ht
    have hv : π₀ ⁻¹' Hᶜ ∈ 𝓝 t := hπ.continuousAt.preimage_mem_nhds hn
    have hz : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun _ : TangentBundle (𝓡 4) P => (0 : ℝ)) t := contMDiffAt_const
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [hv] with w hw
    exact congrArg (fun f : TangentSpace (𝓡 4) w.proj →L[ℝ] ℝ => f w.2) (hout w.proj hw)

-- Scaling takes place in the actual continuous dual of each tangent
-- space. In particular the zero extension is linear on every fiber.
set_option maxHeartbeats 1300000 in
private theorem extendInTheClosedTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s ρ : ℝ) (O H : Set P)
    (η₀ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ) (χ : ℝ → ℝ),
    ρ ≤ s / 2 →
    IsOpen O → IsClosed H → H ⊆ O →
    O ∩ {q | R q < s / 2} ⊆ H →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O →
    ContDiff ℝ ∞ χ →
    (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) →
    (∀ x : ℝ, ρ ≤ x → χ x = 0) →
    ∃ η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) ∧
      (∀ q ∈ O, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ O, η q = 0) ∧
      (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ O, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) := by
  classical
  intro K d G P s ρ O H η₀ R χ hρs hO hH hHO hbuf hη₀ hR hχ hone hzero
  let η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => if q ∈ O then χ (R q) • η₀ q else 0
  have hin : ∀ q ∈ O, η q = χ (R q) • η₀ q := by
    intro q hq
    exact ite_eq_left hq
  have hout : ∀ q ∉ O, η q = 0 := by
    intro q hq
    exact ite_eq_right hq
  have hsupp : ∀ q ∉ O ∩ {q | R q < ρ}, η q = 0 := by
    intro q hq
    by_cases ho : q ∈ O
    · have hr : ρ ≤ R q := le_of_not_gt (fun h => hq ⟨ho, h⟩)
      rw [hin q ho, hzero (R q) hr, zero_smul]
    · exact hout q ho
  have hoff : ∀ q ∉ H, η q = 0 := by
    intro q hq
    apply hsupp q
    intro hsmall
    exact hq (hbuf ⟨hsmall.1, lt_of_lt_of_le hsmall.2 hρs⟩)
  refine ⟨η, smoothAcrossBoundary d O H η₀ η R χ hO hH hHO hη₀ hR hχ hin hoff,
    hin, hout, hsupp, ?_⟩
  intro q hq hpos hr
  rw [hin q hq, hone (R q) hpos hr, one_smul]

-- The off-axis hypothesis is used to certify that the coordinate radius
-- is strictly positive, including on the inner side of the cutoff.
private theorem offAxisPositive (x : Model 4) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) :
    0 < normalRadius x := by
  apply Real.sqrt_pos.mpr
  by_cases hx : x 2 = 0
  · have hy : x 3 ≠ 0 := fun h => hn ⟨hx, h⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

set_option maxHeartbeats 1800000 in
/-- Cut off the actual angular one-form on a prescribed smaller tube.
The inner and outer regions are measured in the unchanged chart radius. -/
theorem smoothCutoffForTheAngularForm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (O H : Set P) (η₀ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (R : P → ℝ) (D' : Completion.Surface d → AdaptedNormalChart G)
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    IsOpen O → IsClosed H → H ⊆ O →
    O ∩ {q | R q < s / 2} ⊆ H →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G (D' a) x hx hn ∈ O) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) ∧
      (∀ q ∈ O, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ O, η q = 0) ∧
      (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ O, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) := by
  intro K d G P s _hs O H η₀ R D' A hO hH hHO hbuf hη₀ hR hpt heval ρ hρ hρs
  obtain ⟨χ, hχ, hbound, hone, hpos, hzero⟩ := descendingCutoff ρ hρ
  obtain ⟨η, hη, hin, hout, hsupp, hinner⟩ :=
    extendInTheClosedTube d s ρ O H η₀ R χ hρs hO hH hHO hbuf hη₀ hR hχ hone hzero
  refine ⟨χ, η, hχ, hbound, hone, hpos, hzero, hη, hin, hout, hsupp, hinner, ?_⟩
  intro a x hx hn v
  let q := normalChartPoint G (D' a) x hx hn
  let w := normalChartVector G (D' a) x hx hn v
  have ho : q ∈ O := hpt a x hx hn
  have hr : R q = normalRadius x := (heval a x hx hn).2
  have hv : η₀ q w =
      angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v) :=
    (heval a x hx hn).1 v
  change η q w = _
  by_cases hi : normalRadius x ≤ ρ / 2
  · have hp := offAxisPositive x hn
    have hq : 0 ≤ R q := by rw [hr]; exact hp.le
    have hle : R q ≤ ρ / 2 := by rw [hr]; exact hi
    rw [hinner q ho hq hle, hone _ hp.le hi, one_mul, hv]
  · rw [hin q ho]
    change χ (R q) * η₀ q w = _
    rw [hr, hv]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (O H : Set P) (η₀ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (R : P → ℝ) (D' : Completion.Surface d → AdaptedNormalChart G)
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    IsOpen O → IsClosed H → H ⊆ O →
    O ∩ {q | R q < s / 2} ⊆ H →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G (D' a) x hx hn ∈ O) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) ∧
      (∀ q ∈ O, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ O, η q = 0) ∧
      (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ O, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) := smoothCutoffForTheAngularForm

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCutoffForTheAngularForm
