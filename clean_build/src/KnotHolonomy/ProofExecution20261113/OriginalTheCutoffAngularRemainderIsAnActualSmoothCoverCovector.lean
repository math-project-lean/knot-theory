import KnotHolonomy.FullContracts20261013.ASDAdjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open ASDAdjoint (OffAxisSource coverPoint coverTangent)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCutoffAngularRemainderIsAnActualSmoothCoverCovector

private abbrev Form := Model 4 →L[ℝ] ℝ

private def plane : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private def x : Form := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
private def y : Form := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)

private def squareRadius (w : Model 4) : ℝ :=
  x w ^ 2 + y w ^ 2

private theorem square_smooth : ContDiff ℝ ∞ squareRadius :=
  (x.contDiff.pow 2).add (y.contDiff.pow 2)

private theorem radius_continuous : Continuous normalRadius :=
  square_smooth.continuous.sqrt

private theorem axis_coordinates (w : Model 4) (hn : normalProjection w = 0) :
    w 2 = 0 ∧ w 3 = 0 := by
  have hp : normalProjection w = WithLp.toLp 2 ![w 2, w 3] := by
    ext i
    fin_cases i <;> simp [normalProjection, EuclideanSpace.inner_single_left]
  have h0 := congrArg (fun v : Model 2 => v 0) (hp.symm.trans hn)
  have h1 := congrArg (fun v : Model 2 => v 1) (hp.symm.trans hn)
  change w 2 = 0 at h0
  change w 3 = 0 at h1
  exact ⟨h0, h1⟩

private theorem axis_radius (w : Model 4) (hn : normalProjection w = 0) :
    normalRadius w = 0 := by
  obtain ⟨h0, h1⟩ := axis_coordinates w hn
  simp [normalRadius, h0, h1]

private theorem radius_nonneg (w : Model 4) : 0 ≤ normalRadius w :=
  Real.sqrt_nonneg _

-- The reciprocal is Lean's total real reciprocal. Multiplication by
-- the cutoff will remove this entire form on an open cylinder.
private def angle (w : Model 4) : Form :=
  (squareRadius w)⁻¹ • (x w • y - y w • x)

private theorem angle_read (w v : Model 4) :
    angle w v = angularCoefficient w v := by
  change (squareRadius w)⁻¹ * (x w * y v - y w * x v) =
    (x w * y v - y w * x v) / squareRadius w
  rw [div_eq_mul_inv, mul_comm]

private theorem angle_regular (w : Model 4) (hw : squareRadius w ≠ 0) :
    ContDiffAt ℝ ∞ angle w ∧ ContDiffAt ℝ ∞ normalRadius w := by
  have hx : ContDiff ℝ ∞ (fun v : Model 4 => x v • y) :=
    x.contDiff.smul contDiff_const
  have hy : ContDiff ℝ ∞ (fun v : Model 4 => y v • x) :=
    y.contDiff.smul contDiff_const
  have hs : ContDiffAt ℝ ∞ squareRadius w := square_smooth.contDiffAt
  exact ⟨(hs.inv hw).smul (hx.sub hy).contDiffAt, hs.sqrt hw⟩

private def horizontal (A : Model 2 → Model 2 →L[ℝ] ℝ) (w : Model 4) : Form :=
  (A (plane w)).comp plane

private theorem horizontal_smooth
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (horizontal A) := by
  have hp : ContDiff ℝ ∞ (fun _ : Model 4 => plane) := contDiff_const
  exact (hA.comp plane.contDiff).clm_comp hp

private def tailForm (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w : Model 4) : Form :=
  (1 - χ (normalRadius w)) • ((ν : ℝ) • angle w + horizontal A w)

private theorem tail_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w v : Model 4) :
    tailForm ν A χ w v =
      (1 - χ (normalRadius w)) *
        ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) := by
  change (1 - χ (normalRadius w)) *
    ((ν : ℝ) * angle w v + A (baseCoordinates w) (baseCoordinates v)) = _
  rw [angle_read]

private theorem tail_small (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (ρ : ℝ) (χ : ℝ → ℝ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1)
    (w : Model 4) (hw : normalRadius w ≤ ρ / 2) :
    tailForm ν A χ w = 0 := by
  unfold tailForm
  rw [hone _ (radius_nonneg w) hw, sub_self, zero_smul]

private theorem tail_germ (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (ρ : ℝ) (χ : ℝ → ℝ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1)
    (z : Model 4) (hz : normalRadius z < ρ / 2) :
    tailForm ν A χ =ᶠ[𝓝 z] (fun _ => 0) := by
  have h : ∀ᶠ w in 𝓝 z, normalRadius w < ρ / 2 :=
    (isOpen_lt radius_continuous continuous_const).mem_nhds hz
  filter_upwards [h] with w hw
  exact tail_small ν A ρ χ hone w hw.le

private theorem tail_smooth (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (ρ : ℝ) (hρ : 0 < ρ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) :
    ContDiff ℝ ∞ (tailForm ν A χ) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases h : squareRadius w = 0
  · have hw : normalRadius w < ρ / 2 := by
      change Real.sqrt (squareRadius w) < ρ / 2
      rw [h, Real.sqrt_zero]
      exact half_pos hρ
    have hz : ContDiffAt ℝ ∞ (fun _ : Model 4 => (0 : Form)) w :=
      contDiff_const.contDiffAt
    exact hz.congr_of_eventuallyEq (tail_germ ν A ρ χ hone w hw)
  obtain ⟨ha, hr⟩ := angle_regular w h
  have hc : ContDiffAt ℝ ∞ (fun v => 1 - χ (normalRadius v)) w :=
    contDiff_const.contDiffAt.sub (hχ.contDiffAt.comp w hr)
  exact hc.smul ((ha.const_smul (ν : ℝ)).add (horizontal_smooth A hA).contDiffAt)

-- Read the two blocks separately. In particular no base term
-- survives a normal test vector even in the transition region.
private theorem normal_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w : Model 4) (u : Model 2) :
    tailForm ν A χ w (normalInclusion u) =
      (1 - χ (normalRadius w)) *
        ((ν : ℝ) * angularCoefficient w (normalInclusion u)) := by
  have hp : baseCoordinates (normalInclusion u) = 0 := by
    simp [baseCoordinates, normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  rw [tail_read, hp, map_zero, add_zero]

private theorem horizontal_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w v : Model 4) (h : normalProjection v = 0) :
    tailForm ν A χ w v =
      (1 - χ (normalRadius w)) * A (baseCoordinates w) (baseCoordinates v) := by
  obtain ⟨h0, h1⟩ := axis_coordinates v h
  rw [tail_read]
  simp [angularCoefficient, h0, h1]

-- The infinitesimal radial and rotation vectors need no normalization.
-- Their evaluations also hold at the centre, including the angular
-- evaluation because the factor 1 - χ is then zero.
private theorem vertical_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w v : Model 4) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    tailForm ν A χ w v =
      (1 - χ (normalRadius w)) * ((ν : ℝ) * angularCoefficient w v) := by
  have hb : baseCoordinates v = 0 := by
    simp [baseCoordinates, h0, h1]
  rw [tail_read, hb, map_zero, add_zero]

private theorem radial_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (w v : Model 4)
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = w 2) (h3 : v 3 = w 3) :
    tailForm ν A χ w v = 0 := by
  have ha : angularCoefficient w v = 0 := by
    unfold angularCoefficient
    rw [h2, h3, mul_comm (w 3), sub_self, zero_div]
  rw [vertical_read ν A χ w v h0 h1, ha, mul_zero, mul_zero]

private theorem rotation_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (χ : ℝ → ℝ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1)
    (w v : Model 4) (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = -w 3) (h3 : v 3 = w 2) :
    tailForm ν A χ w v = (1 - χ (normalRadius w)) * (ν : ℝ) := by
  rw [vertical_read ν A χ w v h0 h1]
  by_cases h : (w 2)^2 + (w 3)^2 = 0
  · have hr : normalRadius w = 0 := by
      unfold normalRadius
      rw [h, Real.sqrt_zero]
    rw [hr, hone 0 le_rfl (half_pos hρ).le, sub_self, zero_mul, zero_mul]
  have ha : angularCoefficient w v = 1 := by
    unfold angularCoefficient
    rw [h2, h3, mul_neg, sub_neg_eq_add, ← sq, ← sq, div_self h]
  rw [ha, mul_one]

private theorem outside_germ (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (ρ : ℝ) (χ : ℝ → ℝ) (hout : ∀ t, ρ ≤ t → χ t = 0)
    (z : Model 4) (hz : ρ < normalRadius z) :
    ∀ᶠ w in 𝓝 z, ∀ v, tailForm ν A χ w v =
      (ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v) := by
  have h : ∀ᶠ w in 𝓝 z, ρ < normalRadius w :=
    (isOpen_lt continuous_const radius_continuous).mem_nhds hz
  filter_upwards [h] with w hw
  intro v
  rw [tail_read, hout _ hw.le, sub_zero, one_mul]

private theorem smooth_outside_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (ρ : ℝ) (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ (tailForm ν A χ))
    (hout : ∀ t, ρ ≤ t → χ t = 0) (z : Model 4) (hz : ρ < normalRadius z)
    (v : Model 4) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun w => (ν : ℝ) * angularCoefficient w v +
      A (baseCoordinates w) (baseCoordinates v)) z ∧
    iteratedFDeriv ℝ n (fun w => tailForm ν A χ w v) z =
      iteratedFDeriv ℝ n (fun w => (ν : ℝ) * angularCoefficient w v +
        A (baseCoordinates w) (baseCoordinates v)) z := by
  have he : (fun w => tailForm ν A χ w v) =ᶠ[𝓝 z]
      (fun w => (ν : ℝ) * angularCoefficient w v +
        A (baseCoordinates w) (baseCoordinates v)) := by
    filter_upwards [outside_germ ν A ρ χ hout z hz] with w hw
    exact hw v
  have hv : ContDiff ℝ ∞ (fun w => tailForm ν A χ w v) :=
    hs.clm_apply contDiff_const
  exact ⟨hv.contDiffAt.congr_of_eventuallyEq he.symm,
    (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

private theorem cylinder_ball (U : Set (Model 4)) (hU : IsOpen U)
    (ρ : ℝ) (z : Model 4) (hz : z ∈ U) (hr : normalRadius z < ρ / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
      w ∈ U ∧ normalRadius w < ρ / 2 := by
  have hopen : IsOpen {w | normalRadius w < ρ / 2} :=
    isOpen_lt radius_continuous continuous_const
  have hm : U ∩ {w | normalRadius w < ρ / 2} ∈ 𝓝 z :=
    (hU.inter hopen).mem_nhds ⟨hz, hr⟩
  obtain ⟨r, hpos, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  exact ⟨r, hpos, fun _ hw => hs hw⟩

-- This formulation can be applied to a vector field defined only
-- smoothly over the source. The radius need not be smooth there.
private theorem smooth_read (ν : ℕ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ (tailForm ν A χ))
    (U : Set (Model 4)) (V : Model 4 → Model 4) (hV : ContDiffOn ℝ ∞ V U) :
    ContDiffOn ℝ ∞ (fun w => (1 - χ (normalRadius w)) *
      ((ν : ℝ) * angularCoefficient w (V w) +
        A (baseCoordinates w) (baseCoordinates (V w)))) U := by
  apply (hs.contDiffOn.clm_apply hV).congr
  intro w _hw
  exact (tail_read ν A χ w (V w)).symm

theorem theCutoffAngularRemainderIsAnActualSmoothCoverCovector :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : AdaptedNormalChart G),
    let U := uniformizingSource G ν C
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∃ R : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiff ℝ ∞ R ∧
      (∀ w v, R w v = (1 - χ (normalRadius w)) *
        ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v))) ∧
      (∀ w, normalRadius w ≤ ρ / 2 → R w = 0) ∧
      (∀ z, normalRadius z < ρ / 2 →
        R =ᶠ[𝓝 z] (fun _ => 0) ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n R z =
          iteratedFDeriv ℝ n (fun _ : Model 4 => (0 : Model 4 →L[ℝ] ℝ)) z) ∧
      (∀ z, normalProjection z = 0 →
        normalRadius z < ρ / 2 ∧ R z = 0 ∧ R =ᶠ[𝓝 z] (fun _ => 0)) ∧
      (∀ z ∈ U, normalRadius z < ρ / 2 →
        ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
          w ∈ U ∧ normalRadius w < ρ / 2 ∧ R w = 0) ∧
      (∀ w u, R w (normalInclusion u) =
        (1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w (normalInclusion u))) ∧
      (∀ w v, normalProjection v = 0 → R w v =
        (1 - χ (normalRadius w)) * A (baseCoordinates w) (baseCoordinates v)) ∧
      (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = w 2 → v 3 = w 3 →
        R w v = 0) ∧
      (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = -w 3 → v 3 = w 2 →
        R w v = (1 - χ (normalRadius w)) * (ν : ℝ)) ∧
      (∀ w, χ (normalRadius w) = 0 → ∀ v, R w v =
        (ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) ∧
      ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z →
        ∀ᶠ w in 𝓝 z, ∀ v, R w v =
          (ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) ∧
      ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z → ∀ v : Model 4, ∀ n : ℕ,
        ContDiffAt ℝ ∞ (fun w => (ν : ℝ) * angularCoefficient w v +
          A (baseCoordinates w) (baseCoordinates v)) z ∧
        iteratedFDeriv ℝ n (fun w => R w v) z =
          iteratedFDeriv ℝ n (fun w => (ν : ℝ) * angularCoefficient w v +
            A (baseCoordinates w) (baseCoordinates v)) z) ∧
      ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => R p.1 p.2) ∧
      ∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
        ContDiffOn ℝ ∞ (fun w => (1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w (V w) +
            A (baseCoordinates w) (baseCoordinates (V w)))) U := by
  intro K d G ν C U A hA ρ hρ χ hχ hone
  have hs := tail_smooth ν A hA ρ hρ χ hχ hone
  have hsmall := tail_small ν A ρ χ hone
  have hg := tail_germ ν A ρ χ hone
  have hU : IsOpen U := uniformizingSource_isOpen G ν C
  refine ⟨tailForm ν A χ, hs, tail_read ν A χ, hsmall, ?_, ?_, ?_,
    normal_read ν A χ, horizontal_read ν A χ,
    radial_read ν A χ, rotation_read ν A ρ hρ χ hone, ?_, outside_germ ν A ρ χ,
    smooth_outside_read ν A ρ χ hs, ?_,
    smooth_read ν A χ hs U⟩
  · intro z hz
    have he := hg z hz
    exact ⟨he, fun n => (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩
  · intro z hz
    have hr : normalRadius z < ρ / 2 := by
      rw [axis_radius z hz]
      exact half_pos hρ
    exact ⟨hr, hsmall z hr.le, hg z hr⟩
  · intro z hz hr
    obtain ⟨r, hpos, hb⟩ := cylinder_ball U hU ρ z hz hr
    refine ⟨r, hpos, ?_⟩
    intro w hw
    obtain ⟨hu, hlt⟩ := hb w hw
    exact ⟨hu, hlt, hsmall w hlt.le⟩
  · intro w hw v
    rw [tail_read, hw, sub_zero, one_mul]
  exact (hs.comp contDiff_fst).clm_apply contDiff_snd

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : AdaptedNormalChart G),
    let U := uniformizingSource G ν C
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∃ R : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiff ℝ ∞ R ∧
      (∀ w v, R w v = (1 - χ (normalRadius w)) *
        ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v))) ∧
      (∀ w, normalRadius w ≤ ρ / 2 → R w = 0) ∧
      (∀ z, normalRadius z < ρ / 2 →
        R =ᶠ[𝓝 z] (fun _ => 0) ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n R z =
          iteratedFDeriv ℝ n (fun _ : Model 4 => (0 : Model 4 →L[ℝ] ℝ)) z) ∧
      (∀ z, normalProjection z = 0 →
        normalRadius z < ρ / 2 ∧ R z = 0 ∧ R =ᶠ[𝓝 z] (fun _ => 0)) ∧
      (∀ z ∈ U, normalRadius z < ρ / 2 →
        ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
          w ∈ U ∧ normalRadius w < ρ / 2 ∧ R w = 0) ∧
      (∀ w u, R w (normalInclusion u) =
        (1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w (normalInclusion u))) ∧
      (∀ w v, normalProjection v = 0 → R w v =
        (1 - χ (normalRadius w)) * A (baseCoordinates w) (baseCoordinates v)) ∧
      (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = w 2 → v 3 = w 3 →
        R w v = 0) ∧
      (∀ w v : Model 4, v 0 = 0 → v 1 = 0 → v 2 = -w 3 → v 3 = w 2 →
        R w v = (1 - χ (normalRadius w)) * (ν : ℝ)) ∧
      (∀ w, χ (normalRadius w) = 0 → ∀ v, R w v =
        (ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) ∧
      ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z →
        ∀ᶠ w in 𝓝 z, ∀ v, R w v =
          (ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) ∧
      ((∀ t, ρ ≤ t → χ t = 0) → ∀ z, ρ < normalRadius z → ∀ v : Model 4, ∀ n : ℕ,
        ContDiffAt ℝ ∞ (fun w => (ν : ℝ) * angularCoefficient w v +
          A (baseCoordinates w) (baseCoordinates v)) z ∧
        iteratedFDeriv ℝ n (fun w => R w v) z =
          iteratedFDeriv ℝ n (fun w => (ν : ℝ) * angularCoefficient w v +
            A (baseCoordinates w) (baseCoordinates v)) z) ∧
      ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => R p.1 p.2) ∧
      ∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V U →
        ContDiffOn ℝ ∞ (fun w => (1 - χ (normalRadius w)) *
          ((ν : ℝ) * angularCoefficient w (V w) +
            A (baseCoordinates w) (baseCoordinates (V w)))) U := theCutoffAngularRemainderIsAnActualSmoothCoverCovector

end KnotHolonomy.ProofExecution20261113.OriginalTheCutoffAngularRemainderIsAnActualSmoothCoverCovector
