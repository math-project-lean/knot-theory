import KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeTestsDetermineOneContinuousNormalRadius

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

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open ASDGeometry
open OriginalPositiveTubeTestsDetermineOneContinuousNormalRadius
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Differentiate the actual square root in the two ordered normal slots.
The proof only divides by the radius after restricting to a physical point. -/
private theorem normalDerivative (x : Model 4) (hp : 0 < normalRadius x)
    (v : Model 4) : fderiv ℝ normalRadius x v = radialCoefficient x v := by
  let a : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj 2
  let b : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj 3
  let F : Model 4 → ℝ := fun z => a z * a z + b z * b z
  have ha : HasFDerivAt a a x := a.hasFDerivAt
  have hb : HasFDerivAt b b x := b.hasFDerivAt
  have hF : HasFDerivAt F
      ((a x • a + a x • a) + (b x • b + b x • b)) x :=
    (ha.mul ha).add (hb.mul hb)
  have he : normalRadius = fun z => Real.sqrt (F z) := by
    funext z
    change Real.sqrt ((z 2)^2 + (z 3)^2) =
      Real.sqrt (z 2 * z 2 + z 3 * z 3)
    simp only [pow_two]
  have hne : F x ≠ 0 := by
    intro hn
    have hz : normalRadius x = 0 := by rw [he]; simp only [hn, Real.sqrt_zero]
    exact hp.ne' hz
  have hd := (hF.sqrt hne).fderiv
  rw [← he] at hd
  rw [hd]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have hr : Real.sqrt (F x) = normalRadius x := (congrFun he x).symm
  rw [hr]
  change 1 / (2 * normalRadius x) *
    ((x 2 * v 2 + x 2 * v 2) + (x 3 * v 3 + x 3 * v 3)) =
      (x 2 * v 2 + x 3 * v 3) / normalRadius x
  field_simp
  ring

/-- Evaluate on the outward unit vector and on the infinitesimal rotation.
The latter has speed equal to the radius. -/
private theorem twoDirections (x : Model 4) (hp : 0 < normalRadius x) :
    let u : Model 4 := WithLp.toLp 2 ![0, 0, x 2 / normalRadius x, x 3 / normalRadius x]
    let w : Model 4 := WithLp.toLp 2 ![0, 0, -(x 3), x 2]
    radialCoefficient x u = 1 ∧ radialCoefficient x w = 0 := by
  have hs : normalRadius x ^ 2 = (x 2)^2 + (x 3)^2 :=
    Real.sq_sqrt (by positivity)
  constructor
  · change (x 2 * (x 2 / normalRadius x) + x 3 * (x 3 / normalRadius x)) /
      normalRadius x = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← pow_two, ← pow_two, ← hs]
    field_simp
  · change (x 2 * -(x 3) + x 3 * x 2) / normalRadius x = 0
    rw [show x 2 * -(x 3) + x 3 * x 2 = 0 by ring, zero_div]

/-- The ambient differential pulls back through the original open inclusion.
Its tangent map is the identity in the original model coordinates. -/
private theorem throughInclusion (G : Completion.Geometry d)
    (R₀ : Completion.Ambient d → ℝ) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let ι := fun p : ASDGeometry.Complement G => p.val
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) R₀ (ι q) →
    ∀ w : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) (R₀ ∘ ι) q w = mvfderiv (𝓡 4) R₀ q.val w := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro ι hr w
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) ι q :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞)
      (U := G.complementOpen)).mdifferentiableAt (by simp)
  have hd : mfderiv (𝓡 4) (𝓡 4) ι q = ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G q
  rw [mvfderiv_comp q hr hi, ContinuousLinearMap.comp_apply, hd]
  rfl

/-- The chart identity holds on an open source. Differentiating it therefore
reads the full derivative, without any within-set restriction. -/
private theorem throughChart (C : AdaptedNormalChart G)
    (R₀ : Completion.Ambient d → ℝ)
    (hread : ∀ z ∈ C.chart.source, R₀ (C.chart z) = normalRadius z)
    (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := normalChartPoint G C x hx hn
    let ι := fun p : ASDGeometry.Complement G => p.val
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ (ι q) →
    ∀ v : Model 4,
      mvfderiv (𝓡 4) (R₀ ∘ ι) q (normalChartVector G C x hx hn v) =
        fderiv ℝ normalRadius x v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q ι hs v
  have hr : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) R₀ (C.chart x) :=
    hs.mdifferentiableAt (by simp)
  have hc := (C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : R₀ ∘ C.chart =ᶠ[𝓝 x] normalRadius := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with z hz
    exact hread z hz
  let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hv : normalChartVector G C x hx hn v =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x v₀ :=
    original_complement_inclusion_inverse_is_identity G q
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x v₀)
  have hApp := mvfderiv_comp_apply x hr hc v₀
  rw [mvfderiv_eq_fderiv, he.fderiv_eq, ContinuousLinearMap.comp_apply] at hApp
  rw [throughInclusion G R₀ q hr, hv]
  exact hApp.symm

private theorem cutoffDerivative (G : Completion.Geometry d)
    (R : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (χ ∘ R) q v =
      deriv χ (R q) * mvfderiv (𝓡 4) R q v := by
  have h := hχ.differentiable (by simp) (R q)
  have hr := hs.mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply q h.mdifferentiableAt hr v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    h.hasDerivAt.hasFDerivAt.fderiv] at hc
  change _ = deriv χ (R q) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (R q))
    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) R q v)
  simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using hc

/-- The outward derivative also detects whether the full cutoff differential
vanishes. This criterion does not require a spanning lemma for the chart. -/
private theorem cutoffZero (G : Completion.Geometry d)
    (R : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q)
    (e : TangentSpace (𝓡 4) q) (he : mvfderiv (𝓡 4) R q e = 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0 := by
  constructor
  · intro hz
    have h := cutoffDerivative G R q hs χ hχ e
    rw [hz, zero_apply, he, mul_one] at h
    exact h.symm
  · intro hz
    apply ContinuousLinearMap.ext
    intro v
    rw [cutoffDerivative G R q hs χ hχ v, hz, zero_mul]
    rfl

/-- Select the genuine inverse coordinate of a regular point inside a
specified target. The equation with the original point is in the subtype. -/
private theorem physicalPreimage (C : AdaptedNormalChart G)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ C.chart.target) :
    ∃ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      x = C.chart.symm q.val ∧ normalChartPoint G C x hx hn = q := by
  let x := C.chart.symm q.val
  have hx : x ∈ C.chart.source := C.chart.map_target hq
  have he : C.chart x = q.val := C.chart.right_inv hq
  have hn : ¬ (x 2 = 0 ∧ x 3 = 0) := by
    intro hz
    have h := (C.surface_iff x hx).mpr hz
    rw [he] at h
    exact q.property h
  exact ⟨x, hx, hn, rfl, Subtype.ext he⟩

/-- Geometry, values, and first derivatives of the same chosen extension.
Every regular point has an actual source witness. The vector identities are
valid for every chart containing it, independently of that witness. -/
theorem theSameTubeRadiusReadsEveryPhysicalNormalVector :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient d
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap d)
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    (∀ a : ℝ, 0 < a →
      ∃ V : Set M, IsOpen V ∧ sigmaSet ⊆ V ∧ V ⊆ Ω ∧ V ⊆ O a ∧
        (∀ y ∈ V, R₀ y < a) ∧ (∀ q : P, ι q ∈ V → 0 < R q ∧ R q < a)) ∧
    (∀ (q : P), ι q ∈ Ω →
      ∃ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        ι q ∈ (D' t).chart.target ∧ x = (D' t).chart.symm (ι q) ∧
        normalChartPoint G (D' t) x hx hn = q ∧
        baseCoordinates x ∈ W t ∧ 0 < normalRadius x ∧ normalRadius x < s / 2 ∧
        R q = normalRadius x ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius x < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t)) ∧
    ∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      let q := normalChartPoint G (D' t) x hx hn
      let T := normalChartVector G (D' t) x hx hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, x 2 / normalRadius x, x 3 / normalRadius x]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(x 3), x 2]
      ι q ∈ Ω ∧ R q = normalRadius x ∧ 0 < normalRadius x ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = fderiv ℝ normalRadius x v ∧
        fderiv ℝ normalRadius x v = radialCoefficient x v) ∧
      mvfderiv (𝓡 4) R q (T u) = 1 ∧ mvfderiv (𝓡 4) R q (T w) = 0 ∧
      (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R q (T v) = 0) ∧
      mvfderiv (𝓡 4) R q ≠ 0 ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius x) * radialCoefficient x v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius x) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius x) = 0) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P ι sigmaSet D' W s O Ω hsurf hsrc htest
  obtain ⟨ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb, hdiff,
    hpos, hlim, hlocal, hpoint, _, _, htubes, _⟩ :=
    positiveTubeTestsDetermineOneContinuousNormalRadius G D' W s O hsurf hsrc htest
  let R := R₀ ∘ ι
  refine ⟨ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb, hdiff, hpos, hlim,
    ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hopen, hsub, _⟩ := htubes.1 a ha
    have hlt (y : M) (hy : y ∈ Ω ∩ O a) : R₀ y < a :=
      (hlevels y hy.1 a ha).mp hy.2
    refine ⟨Ω ∩ O a, hopen, hsub, inter_subset_left, inter_subset_right, hlt, ?_⟩
    intro q hq
    exact ⟨hpos q hq.1, hlt (ι q) hq⟩
  · intro q hq
    obtain ⟨t, ht⟩ := mem_iUnion.mp hq
    obtain ⟨x, hx, hn, hinv, he⟩ := physicalPreimage (D' t) q ht
    have hw := hx
    rw [hsrc t] at hw
    have hrad : R q = normalRadius x := by
      change R₀ (ι q) = _
      rw [hread t _ ht, hinv]
    have hp : 0 < normalRadius x := (hpos q hq).trans_eq hrad
    refine ⟨t, x, hx, hn, ht, hinv, he, hw.1, hp, hw.2, hrad, ?_,
      (hlocal t q ht).2⟩
    intro a ha
    rw [← hrad]
    exact hlevels (ι q) hq a ha
  · intro t x hx hn q T u w
    obtain ⟨hq, hval, hp⟩ := hpoint t x hx hn
    have hnot : ι q ∉ sigmaSet := q.property
    have ha := hamb (ι q) hq hnot
    have hreg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q :=
      hdiff.contMDiffAt ((ho.preimage continuous_subtype_val).mem_nhds hq)
    have hvec (v : Model 4) :
        mvfderiv (𝓡 4) R q (T v) = fderiv ℝ normalRadius x v :=
      throughChart (D' t) R₀ (hdirect t) x hx hn ha v
    have hrad (v : Model 4) :
        mvfderiv (𝓡 4) R q (T v) = radialCoefficient x v :=
      (hvec v).trans (normalDerivative x hp v)
    obtain ⟨hu, hw⟩ := twoDirections x hp
    have hunit : mvfderiv (𝓡 4) R q (T u) = 1 := (hrad u).trans hu
    have hrot : mvfderiv (𝓡 4) R q (T w) = 0 := (hrad w).trans hw
    refine ⟨hq, hval, hp, hreg, fun v => ⟨hvec v, normalDerivative x hp v⟩,
      hunit, hrot, ?_, ?_, ?_⟩
    · intro v hv₂ hv₃
      rw [hrad, radialCoefficient, hv₂, hv₃]
      simp
    · intro hzero
      have h := hunit
      rw [hzero, zero_apply] at h
      exact zero_ne_one h
    · intro χ hχ
      have hchain (v : Model 4) :
          mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
            deriv χ (normalRadius x) * radialCoefficient x v := by
        have hr : R q = normalRadius x := hval
        rw [cutoffDerivative G R q hreg χ hχ, hr, hrad]
      refine ⟨hchain, ?_, ?_, ?_⟩
      · exact (hchain u).trans (by rw [show radialCoefficient x u = 1 from hu, mul_one])
      · exact (hchain w).trans (by rw [show radialCoefficient x w = 0 from hw, mul_zero])
      · have h := cutoffZero G R q hreg (T u) hunit χ hχ
        have hr : R q = normalRadius x := hval
        rw [hr] at h
        exact h

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient d
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap d)
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    (∀ a : ℝ, 0 < a →
      ∃ V : Set M, IsOpen V ∧ sigmaSet ⊆ V ∧ V ⊆ Ω ∧ V ⊆ O a ∧
        (∀ y ∈ V, R₀ y < a) ∧ (∀ q : P, ι q ∈ V → 0 < R q ∧ R q < a)) ∧
    (∀ (q : P), ι q ∈ Ω →
      ∃ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        ι q ∈ (D' t).chart.target ∧ x = (D' t).chart.symm (ι q) ∧
        normalChartPoint G (D' t) x hx hn = q ∧
        baseCoordinates x ∈ W t ∧ 0 < normalRadius x ∧ normalRadius x < s / 2 ∧
        R q = normalRadius x ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius x < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t)) ∧
    ∀ (t : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' t).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      let q := normalChartPoint G (D' t) x hx hn
      let T := normalChartVector G (D' t) x hx hn
      let u : Model 4 := WithLp.toLp 2 ![0, 0, x 2 / normalRadius x, x 3 / normalRadius x]
      let w : Model 4 := WithLp.toLp 2 ![0, 0, -(x 3), x 2]
      ι q ∈ Ω ∧ R q = normalRadius x ∧ 0 < normalRadius x ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
      (∀ v : Model 4, mvfderiv (𝓡 4) R q (T v) = fderiv ℝ normalRadius x v ∧
        fderiv ℝ normalRadius x v = radialCoefficient x v) ∧
      mvfderiv (𝓡 4) R q (T u) = 1 ∧ mvfderiv (𝓡 4) R q (T w) = 0 ∧
      (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R q (T v) = 0) ∧
      mvfderiv (𝓡 4) R q ≠ 0 ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ v : Model 4, mvfderiv (𝓡 4) (χ ∘ R) q (T v) =
          deriv χ (normalRadius x) * radialCoefficient x v) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T u) = deriv χ (normalRadius x) ∧
        mvfderiv (𝓡 4) (χ ∘ R) q (T w) = 0 ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius x) = 0) := theSameTubeRadiusReadsEveryPhysicalNormalVector

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
