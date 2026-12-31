import KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection

noncomputable section

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftUsesTheSameFourClockDifferentials

universe u

section Clock

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} {χ χa : X → F} {f : X → X}

/-- The equality of readings is local on the open physical region. In
particular no smoothness of the extension of the clock outside U is used. -/
private theorem compositeClockDifferential
    (hU : IsOpen U)
    (hχ : ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ χ U)
    (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U)
    (hmem : MapsTo f U U)
    (hread : EqOn (χ ∘ f) χa U)
    (hd : ∀ q ∈ U, mfderiv (𝓡 4) 𝓘(ℝ, F) χa q =
      mfderiv (𝓡 4) 𝓘(ℝ, F) χ q)
    (q : X) (hq : q ∈ U) :
    (mfderiv (𝓡 4) 𝓘(ℝ, F) χ (f q)).comp
      (mfderiv (𝓡 4) (𝓡 4) f q) = mfderiv (𝓡 4) 𝓘(ℝ, F) χ q := by
  have hn := hU.mem_nhds hq
  have hfn := hU.mem_nhds (hmem hq)
  have hfd : MDifferentiableAt (𝓡 4) (𝓡 4) f q :=
    (hf.mdifferentiableOn (by simp)).mdifferentiableAt hn
  have hχd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) χ (f q) :=
    (hχ.mdifferentiableOn (by simp)).mdifferentiableAt hfn
  have hnear : χ ∘ f =ᶠ[𝓝 q] χa := by
    filter_upwards [hn] with r hr
    exact hread hr
  have hcomp := mfderiv_comp q hχd hfd
  rw [hnear.mfderiv_eq] at hcomp
  apply ContinuousLinearMap.ext
  intro v
  exact (DFunLike.congr_fun hcomp v).symm.trans (DFunLike.congr_fun (hd q hq) v)

/-- Transport a direction read in the same target vector space, even
though its two inverse images belong to different tangent spaces. -/
private theorem inverseTransport
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] F) (B : W →L[ℝ] F) (L : V →L[ℝ] W)
    (hA : A.IsInvertible) (hB : B.IsInvertible) (h : B.comp L = A)
    (v w : F) (hvw : w = v) :
    L (A.inverse v) = B.inverse w := by
  apply Eq.symm
  apply hB.inverse_apply_eq.mpr
  calc
    w = v := hvw
    _ = A (A.inverse v) := hA.inverse_apply_eq.mp rfl
    _ = B (L (A.inverse v)) := DFunLike.congr_fun h.symm _

end Clock

section Cylinder

variable {X Y : Type*} {U : Set X}
    {j : Y × ↥Completion.PositiveTime → X}
    {θ : X → ℝ × Y}

/-- Decode a point strictly above time one. The clock need only be
injective on the physical region. -/
private theorem recoverCylinder
    {Z : Type*} (σ : Y → Z)
    (hσ : Injective σ)
    (hχ : InjOn (fun x => ((θ x).1, σ (θ x).2)) U)
    (hj : ∀ p : Y × ↥Completion.PositiveTime, 1 < p.2.val →
      j p ∈ U ∧ ((θ (j p)).1, σ (θ (j p)).2) = (p.2.val, σ p.1))
    (ht : ∀ q ∈ U, 1 < (θ q).1) :
    (∀ p : Y × ↥Completion.PositiveTime, 1 < p.2.val →
      j p ∈ U ∧ θ (j p) = (p.2.val, p.1)) ∧
    ∀ (q : X) (_hq : q ∈ U) (h : 0 < (θ q).1),
      q = j ((θ q).2, ⟨(θ q).1, h⟩) := by
  constructor
  · intro p hp
    obtain ⟨hu, heq⟩ := hj p hp
    refine ⟨hu, Prod.ext ?_ ?_⟩
    · have hfst := congrArg Prod.fst heq
      exact hfst
    · exact hσ (congrArg Prod.snd heq)
  intro q hq h
  let p : Y × ↥Completion.PositiveTime := ((θ q).2, ⟨(θ q).1, h⟩)
  obtain ⟨hu, heq⟩ := hj p (ht q hq)
  exact hχ hq hu heq.symm

/-- The actual shift has the given cylinder values only past the cut.
Nonnegativity keeps the entire translated ray in that same region. -/
private theorem translateCylinder
    (hj : ∀ p : Y × ↥Completion.PositiveTime, 1 < p.2.val →
      j p ∈ U ∧ θ (j p) = (p.2.val, p.1))
    (ht : ∀ q ∈ U, 1 < (θ q).1)
    (hback : ∀ (q : X) (_hq : q ∈ U) (h : 0 < (θ q).1),
      q = j ((θ q).2, ⟨(θ q).1, h⟩))
    (a : ℝ) (ha : 0 ≤ a) (f : X → X)
    (hshift : ∀ (p : Y × ↥Completion.PositiveTime) (hp : 1 < p.2.val),
      f (j p) = j (p.1, ⟨p.2.val + a, by
        change 0 < p.2.val + a
        exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) ha⟩)) :
    ∀ q ∈ U, f q ∈ U ∧ θ (f q) = ((θ q).1 + a, (θ q).2) := by
  intro q hq
  have htime := ht q hq
  have hpos := lt_trans zero_lt_one htime
  let p : Y × ↥Completion.PositiveTime := ((θ q).2, ⟨(θ q).1, hpos⟩)
  have htime' : 1 < (θ q).1 + a :=
    lt_of_lt_of_le htime (le_add_of_nonneg_right ha)
  let p' : Y × ↥Completion.PositiveTime :=
    ((θ q).2, ⟨(θ q).1 + a, lt_trans zero_lt_one htime'⟩)
  have hmove : f q = j p' := by
    calc
      f q = f (j p) := congrArg f (hback q hq hpos)
      _ = j p' := hshift p htime
  rw [hmove]
  exact hj p' htime'

end Cylinder

theorem every_actual_shift_uses_the_same_four_clock_differentials :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    (∀ p : B, 1 < p.2.val → χ (j p) = Λ p) ∧
    IsOpen U ∧ ContMDiffOn (𝓡 4) I ∞ χ U ∧
    (∀ i, Continuous (E i)) ∧
    (∀ q ∈ U, 1 < (θ q).1 ∧ ∃ ht : 0 < (θ q).1,
      let p : B := ((θ q).2, ⟨(θ q).1, ht⟩)
      q = j p ∧ (dχ q).IsInvertible ∧
      (∀ k l, S.metricData.metric.tensor q (Fₖ q k) (Fₖ q l) =
        if k = l then 1 else 0) ∧
      (∀ i, Fₖ q i = actualEndMetricFrame S e (p.1.val, p.2)
        (actual_boundary_cylinder_is_off_surface G e p) 1 i)) ∧
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (p : B) (hp : 1 < p.2.val),
        f (j p) = j (p.1, ⟨p.2.val + a, by
          change 0 < p.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      InjOn χa U ∧ ContMDiffOn (𝓡 4) I ∞ χa U ∧
      ∀ q ∈ U, f q ∈ U ∧ θ (f q) = ((θ q).1 + a, (θ q).2) ∧
        χ (f q) = χa q ∧
        (dχ (f q)).comp (mfderiv (𝓡 4) (𝓡 4) f q) = dχ q ∧
        ∀ k, mfderiv (𝓡 4) (𝓡 4) f q (Fₖ q k) = Fₖ (f q) k := by
  intro K disk ν omega S hν e c hc θ hθ hG G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ _D j E U χ dχ Fₖ
  obtain ⟨hσ, _, hU, hE, _, τ, _, _, hχ, _, hphys, hj, htrans⟩ :=
    the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction
      S hν e c hc θ hθ
  let κ := fun z : F =>
    (τ z.2, (⟨max 1 z.1, by
      change 0 < max (1 : ℝ) z.1
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
  let Φ := j ∘ κ
  have hi : InjOn χ U := by
    intro q hq r hr hqr
    calc
      q = Φ (χ q) := (hphys q hq).2.1.symm
      _ = Φ (χ r) := congrArg Φ hqr
      _ = r := (hphys r hr).2.1
  have ht : ∀ q ∈ U, 1 < (θ q).1 := by
    intro q hq
    exact (hphys q hq).1.1
  have hcoord : ∀ p : B, 1 < p.2.val → χ (j p) = Λ p := by
    intro p hp
    exact (hj p hp).2.2.1
  obtain ⟨hread, hback⟩ := recoverCylinder (j := j) (θ := θ) σ hσ hi
    (fun p hp => ⟨(hj p hp).2.1, hcoord p hp⟩) ht
  have hinv : ∀ q ∈ U, (dχ q).IsInvertible := by
    intro q hq
    exact (hphys q hq).2.2.1
  refine ⟨hcoord, hU, hχ, hE, ?_, ?_⟩
  · intro q hq
    have htime := ht q hq
    have hpos := lt_trans zero_lt_one htime
    let p : B := ((θ q).2, ⟨(θ q).1, hpos⟩)
    have heq : q = j p := hback q hq hpos
    have hd : (dχ q).inverse = mfderiv I (𝓡 4) Φ (χ q) :=
      (hphys q hq).2.2.2
    -- The coordinates of p are definitionally χ q, including the pole.
    have hframe : ∀ i, Fₖ q i = actualEndMetricFrame S e (p.1.val, p.2)
        (actual_boundary_cylinder_is_off_surface G e p) 1 i := by
      intro i
      calc
        Fₖ q i = mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) :=
          DFunLike.congr_fun hd (E i p.1)
        _ = actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i :=
          (hj p htime).2.2.2 i
    refine ⟨htime, hpos, heq, hinv q hq, ?_, hframe⟩
    intro k l
    rw [hframe k, hframe l, heq]
    exact same_original_full_end_frame_is_orthonormal S hG hν e
      (p.1.val, p.2) htime (actual_boundary_cylinder_is_off_surface G e p) 1 k l
  intro a ha f hf hshift χa
  obtain ⟨hiχa, hsχa, hdχa⟩ := htrans a
  have hmove := translateCylinder (j := j) (θ := θ)
    hread ht hback a ha f hshift
  have hmem : MapsTo f U U := fun {q} hq => (hmove q hq).1
  have heq : EqOn (χ ∘ f) χa U := by
    intro q hq
    change ((θ (f q)).1, σ (θ (f q)).2) = ((θ q).1 + a, σ (θ q).2)
    rw [(hmove q hq).2]
  refine ⟨hiχa, hsχa, ?_⟩
  intro q hq
  obtain ⟨hfq, hclock⟩ := hmove q hq
  have hcomp : (dχ (f q)).comp (mfderiv (𝓡 4) (𝓡 4) f q) = dχ q :=
    compositeClockDifferential hU hχ hf hmem heq hdχa q hq
  refine ⟨hfq, hclock, heq hq, hcomp, ?_⟩
  intro k
  have hbase : (θ (f q)).2 = (θ q).2 := by rw [hclock]
  let L : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) f q
  exact inverseTransport (dχ q) (dχ (f q)) L (hinv q hq) (hinv (f q) hfq)
    hcomp (E k (θ q).2) (E k (θ (f q)).2) (congrArg (E k) hbase)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    (∀ p : B, 1 < p.2.val → χ (j p) = Λ p) ∧
    IsOpen U ∧ ContMDiffOn (𝓡 4) I ∞ χ U ∧
    (∀ i, Continuous (E i)) ∧
    (∀ q ∈ U, 1 < (θ q).1 ∧ ∃ ht : 0 < (θ q).1,
      let p : B := ((θ q).2, ⟨(θ q).1, ht⟩)
      q = j p ∧ (dχ q).IsInvertible ∧
      (∀ k l, S.metricData.metric.tensor q (Fₖ q k) (Fₖ q l) =
        if k = l then 1 else 0) ∧
      (∀ i, Fₖ q i = actualEndMetricFrame S e (p.1.val, p.2)
        (actual_boundary_cylinder_is_off_surface G e p) 1 i)) ∧
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (p : B) (hp : 1 < p.2.val),
        f (j p) = j (p.1, ⟨p.2.val + a, by
          change 0 < p.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      InjOn χa U ∧ ContMDiffOn (𝓡 4) I ∞ χa U ∧
      ∀ q ∈ U, f q ∈ U ∧ θ (f q) = ((θ q).1 + a, (θ q).2) ∧
        χ (f q) = χa q ∧
        (dχ (f q)).comp (mfderiv (𝓡 4) (𝓡 4) f q) = dχ q ∧
        ∀ k, mfderiv (𝓡 4) (𝓡 4) f q (Fₖ q k) = Fₖ (f q) k := every_actual_shift_uses_the_same_four_clock_differentials.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftUsesTheSameFourClockDifferentials
