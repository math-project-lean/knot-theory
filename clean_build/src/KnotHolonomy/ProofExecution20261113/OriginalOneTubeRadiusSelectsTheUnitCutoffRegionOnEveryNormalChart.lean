import KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 65000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart

universe u

/-- The inequality is imposed only inside the open chart union. There is
no continuity hypothesis on the extension outside that union. -/
private theorem relativeSublevel {X : Type} [TopologicalSpace X]
    (Ω V Z : Set X) (R₀ : X → ℝ)
    (ho : IsOpen Ω) (hv : IsOpen V) (hz : Z ⊆ V) (hsub : V ⊆ Ω)
    (hc : ContinuousOn R₀ Ω) (hzero : ∀ y ∈ Z, R₀ y = 0)
    (a : ℝ) (ha : 0 < a) :
    let U := V ∩ Ω ∩ {y | R₀ y < a}
    IsOpen U ∧ Z ⊆ U ∧ U ⊆ V ∧ U ⊆ Ω ∧
    (∀ y ∈ U, R₀ y < a) ∧
    ∀ b : ℝ, a < b → closure U ∩ V ⊆ V ∩ Ω ∩ {y | R₀ y < b} := by
  intro U
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, ?_, fun _ h => h.1.1, fun _ h => h.1.2,
    fun _ h => h.2, ?_⟩
  · intro y hy
    have hat := (hc y hy.1.2).continuousAt (ho.mem_nhds hy.1.2)
    have hlt : R₀ y < a := hy.2
    have hnear : ∀ᶠ x in 𝓝 y, R₀ x < a := hat.preimage_mem_nhds (Iio_mem_nhds hlt)
    filter_upwards [(hv.inter ho).mem_nhds hy.1, hnear] with x hx hxa
    exact ⟨hx, hxa⟩
  · intro y hy
    exact ⟨⟨hz hy, hsub (hz hy)⟩, lt_of_eq_of_lt (hzero y hy) ha⟩
  · intro b hab y hy
    have hyΩ := hsub hy.2
    refine ⟨⟨hy.2, hyΩ⟩, ?_⟩
    change R₀ y < b
    by_contra! h
    have hat := (hc y hyΩ).continuousAt (ho.mem_nhds hyΩ)
    have hnear : {x | a < R₀ x} ∈ 𝓝 y :=
      hat.preimage_mem_nhds (Ioi_mem_nhds (hab.trans_le h))
    obtain ⟨x, hx, hxU⟩ := (mem_closure_iff_nhds.mp hy.1) _ hnear
    exact (not_lt_of_ge (le_of_lt (show a < R₀ x from hx))) hxU.2

/-- Positive chart radius is important here. The prescribed values of
the cutoff need not say anything to the left of zero. -/
private theorem flatAtInteriorRadius (f : ℝ → ℝ) (ε : ℝ)
    (hf : ∀ r : ℝ, 0 ≤ r → r < ε → f r = 1)
    (x : ℝ) (hp : 0 < x) (hlt : x < ε) :
    (∀ᶠ r in 𝓝 x, f r = 1) ∧ f x = 1 ∧ deriv f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hp hlt] with r hr
    exact hf r hr.1.le hr.2
  refine ⟨he, hf x hp.le hlt, ?_⟩
  rw [he.deriv_eq]
  simp

/-- Nested open tubes and their relative closures use the original
tests, even if no openness is known for the test sets globally. -/
private theorem innerTubes {X : Type} [TopologicalSpace X]
    (Ω V Z : Set X) (O : ℝ → Set X) (R₀ : X → ℝ)
    (ho : IsOpen Ω) (hv : IsOpen V) (hz : Z ⊆ V) (hsub : V ⊆ Ω)
    (hc : ContinuousOn R₀ Ω) (hzero : ∀ y ∈ Z, R₀ y = 0)
    (htest : ∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a))
    (ε : ℝ) (hε : 0 < ε) :
    let U := V ∩ Ω ∩ {y | R₀ y < ε}
    IsOpen U ∧ Z ⊆ U ∧ U ⊆ V ∧ U ⊆ Ω ∧ U = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ Z ⊆ V ∩ O a ∧ V ∩ O a ⊆ U ∧ closure (V ∩ O a) ∩ V ⊆ U) ∧
    ∀ y ∈ V, y ∈ U ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a := by
  intro U
  have heq (a : ℝ) (ha : 0 < a) : V ∩ Ω ∩ {y | R₀ y < a} = V ∩ O a := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1.1, (htest y hy.1.2 a ha).mpr hy.2⟩
    · intro hy
      exact ⟨⟨hy.1, hsub hy.1⟩, (htest y (hsub hy.1) a ha).mp hy.2⟩
  obtain ⟨hu, hzu, huv, huΩ, _, _⟩ :=
    relativeSublevel Ω V Z R₀ ho hv hz hsub hc hzero ε hε
  refine ⟨hu, hzu, huv, huΩ, heq ε hε, ?_, ?_⟩
  · intro a ha hlt
    obtain ⟨hopen, hZ, _, _, _, hcl⟩ :=
      relativeSublevel Ω V Z R₀ ho hv hz hsub hc hzero a ha
    rw [← heq a ha]
    refine ⟨hopen, hZ, ?_, hcl ε hlt⟩
    intro y hy
    exact ⟨hy.1, lt_trans (show R₀ y < a from hy.2) hlt⟩
  · intro y hy
    constructor
    · intro h
      have hm : max (R₀ y) 0 < ε := max_lt_iff.mpr ⟨h.2, hε⟩
      obtain ⟨a, hma, hae⟩ := exists_between hm
      obtain ⟨hra, ha⟩ := max_lt_iff.mp hma
      exact ⟨a, ha, hae, (htest y (hsub hy) a ha).mpr hra⟩
    · rintro ⟨a, ha, hae, hya⟩
      exact ⟨⟨hy, hsub hy⟩, ((htest y (hsub hy) a ha).mp hya).trans hae⟩

/-- Localization does not use differentiability of the reference cutoff.
For the auxiliary scalar function only the two plateaux are needed. -/
private theorem scalarShell (r : ℝ) (χ : ℝ → ℝ)
    (hinner : ∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1)
    (houter : ∀ x : ℝ, r ≤ x → χ x = 0)
    (x : ℝ) (hx : 0 < x) (hd : deriv χ x ≠ 0) :
    x ∈ Icc (r / 2) r := by
  constructor
  · by_contra! h
    have he : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx h] with y hy
      exact hinner y hy.1.le hy.2.le
    apply hd
    rw [he.deriv_eq]
    simp
  · by_contra! h
    have he : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact houter y (le_of_lt hy)
    apply hd
    rw [he.deriv_eq]
    simp

/-- A single extension restricts to the required smooth radius on the
whole chart union. Only after fixing it do we choose the open region
and the prescribed unit interval. Both direct chart differentiation
and the inverse chart at a given complement point use this extension. -/
theorem oneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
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
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (t : Completion.Surface disk) (x : Model 4)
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
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius x) = 0)) ∧
    ∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 := by
  intro K disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P ι sigmaSet D' W s O Ω _hs hsurf hsrc htest
  obtain ⟨ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb, hdiff, hpos,
      hlim, _hsmall, hinverse, hdirections⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc htest
  let R := R₀ ∘ ι
  refine ⟨ho, R₀, hc, hbound, hread, hlevels, hdirect, hamb, hdiff, hpos, hlim, ?_⟩
  intro V hv hzV hvΩ ε hε hcut V'
  have hzero (y : M) (hy : y ∈ sigmaSet) : R₀ y = 0 :=
    (hbound y (hsurf hy)).2.2.mpr hy
  obtain ⟨hu, hzu, huv, huΩ, heq, htubes, hinner⟩ :=
    innerTubes Ω V sigmaSet O R₀ ho hv hzV hvΩ hc hzero hlevels ε hε
  have hplateau (y : M) (hy : y ∈ V') :
      (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [hu.mem_nhds hy] with x hx
    have hnonneg := (hbound x (huΩ hx)).1
    exact hcut (R₀ x) hnonneg hx.2
  have hband (q : P) (hq : ι q ∈ V') : 0 < R q ∧ R q < ε :=
    ⟨hpos q (huΩ hq), hq.2⟩
  have hlocal (q : P) (hq : ι q ∈ V') :
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1 := by
    have hop : IsOpen (ι ⁻¹' V') := hu.preimage continuous_subtype_val
    have hq' : q ∈ ι ⁻¹' V' := hq
    filter_upwards [hop.mem_nhds hq'] with p hp
    obtain ⟨hp₀, hpε⟩ := hband p hp
    exact hcut (R p) hp₀.le hpε
  have hzeroTest (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (q : P) (hq : ι q ∈ V) :
      mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0 := by
    obtain ⟨t, z, hz, hn, _, _, hpq, _⟩ := hinverse q (hvΩ hq)
    obtain ⟨_, hr, _, _, _, _, _, _, _, hchain⟩ := hdirections t z hz hn
    rw [← hpq]
    have he : R (normalChartPoint G (D' t) z hz hn) = normalRadius z := hr
    rw [he]
    exact (hchain χ hχ).2.2.2
  have hshell :
      ∀ (r : ℝ), 0 < r → r < ε →
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
        (∀ x : ℝ, r ≤ x → χ x = 0) →
        ∀ q : P, ι q ∈ V →
          (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
          (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
            ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
            (∀ b : ℝ, r < b → ι q ∈ O b) ∧
            (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
            (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) := by
    intro r hr hrε χ hχ hlow hhigh q hq
    have hz := hzeroTest χ hχ q hq
    refine ⟨hz, ?_⟩
    intro hd
    have hder : deriv χ (R q) ≠ 0 := fun h => hd (hz.mpr h)
    have hp := hpos q (hvΩ hq)
    have hI := scalarShell r χ hlow hhigh (R q) hp hder
    have hl : R q < ε := hI.2.trans_lt hrε
    have huq : ι q ∈ V' := ⟨⟨hq, hvΩ hq⟩, hl⟩
    refine ⟨huq, hI, ?_, ?_, (flatAtInteriorRadius S.cutoff ε hcut (R q) hp hl).1,
      hlocal q huq⟩
    · intro h
      have hr₂ : 0 < r / 2 := half_pos hr
      have hlt : R q < r / 2 := (hlevels (ι q) (hvΩ hq) (r / 2) hr₂).mp h
      exact (not_lt_of_ge hI.1) hlt
    · intro b hb
      exact (hlevels (ι q) (hvΩ hq) b (hr.trans hb)).mpr (hI.2.trans_lt hb)
  refine ⟨hu, hzu, huv, huΩ, heq, htubes, hinner, hplateau, ?_, hshell, hdirections, ?_⟩
  · intro q hq
    obtain ⟨hp, hl⟩ := hband q hq
    obtain ⟨he, hval, hder⟩ := flatAtInteriorRadius S.cutoff ε hcut (R q) hp hl
    exact ⟨hp, hl, he, hval, hder, hlocal q hq⟩
  · intro q hq
    obtain ⟨t, z, hz, hn, ht, hinv, hpq, hw, hp, hs, hr, htube, he⟩ :=
      hinverse q (huΩ hq)
    have hlt : normalRadius z < ε := lt_of_eq_of_lt hr.symm (hband q hq).2
    obtain ⟨hne, _, hder⟩ := flatAtInteriorRadius S.cutoff ε hcut (normalRadius z) hp hlt
    have hV : (D' t).chart z ∈ V := by
      change ι (normalChartPoint G (D' t) z hz hn) ∈ V
      rw [hpq]
      exact huv hq
    obtain ⟨_, _, _, hreg, hvec, hu₁, hw₀, htan, hne₀, _⟩ :=
      hdirections t z hz hn
    refine ⟨t, z, hz, hn, hpq, huv hq, hV, ht, hinv, hw, hp, hs, hlt, hr,
      htube, he, hne, hder, hreg, ?_, hu₁, hw₀, htan, hne₀⟩
    intro v
    exact (hvec v).1.trans (hvec v).2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap disk)
  let D' := S.metricData.normalCharts
  ∀ (W : Completion.Surface disk → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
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
    ∀ (V : Set M), IsOpen V → sigmaSet ⊆ V → V ⊆ Ω →
    ∀ ε : ℝ, 0 < ε → (∀ r : ℝ, 0 ≤ r → r < ε → S.cutoff r = 1) →
    let V' := V ∩ Ω ∩ {y | R₀ y < ε}
    IsOpen V' ∧ sigmaSet ⊆ V' ∧ V' ⊆ V ∧ V' ⊆ Ω ∧ V' = V ∩ O ε ∧
    (∀ a : ℝ, 0 < a → a < ε →
      IsOpen (V ∩ O a) ∧ sigmaSet ⊆ V ∩ O a ∧ V ∩ O a ⊆ V' ∧ closure (V ∩ O a) ∩ V ⊆ V') ∧
    (∀ y ∈ V, y ∈ V' ↔ ∃ a : ℝ, 0 < a ∧ a < ε ∧ y ∈ O a) ∧
    (∀ y ∈ V', (S.cutoff ∘ R₀) =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ q : P, ι q ∈ V' →
      0 < R q ∧ R q < ε ∧ (∀ᶠ r in 𝓝 (R q), S.cutoff r = 1) ∧
      S.cutoff (R q) = 1 ∧ deriv S.cutoff (R q) = 0 ∧
      (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1) ∧
    (∀ (r : ℝ), 0 < r → r < ε →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x : ℝ, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x : ℝ, r ≤ x → χ x = 0) →
      ∀ q : P, ι q ∈ V →
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (R q) = 0) ∧
        (mvfderiv (𝓡 4) (χ ∘ R) q ≠ 0 →
          ι q ∈ V' ∧ R q ∈ Icc (r / 2) r ∧ ι q ∉ O (r / 2) ∧
          (∀ b : ℝ, r < b → ι q ∈ O b) ∧
          (∀ᶠ x in 𝓝 (R q), S.cutoff x = 1) ∧
          (S.cutoff ∘ R) =ᶠ[𝓝 q] fun _ => 1)) ∧
    (∀ (t : Completion.Surface disk) (x : Model 4)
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
        (mvfderiv (𝓡 4) (χ ∘ R) q = 0 ↔ deriv χ (normalRadius x) = 0)) ∧
    ∀ q : P, ι q ∈ V' →
      ∃ (t : Completion.Surface disk) (z : Model 4)
        (hz : z ∈ (D' t).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        let p := normalChartPoint G (D' t) z hz hn
        let T := normalChartVector G (D' t) z hz hn
        let u : Model 4 := WithLp.toLp 2 ![0, 0, z 2 / normalRadius z, z 3 / normalRadius z]
        let w : Model 4 := WithLp.toLp 2 ![0, 0, -(z 3), z 2]
        p = q ∧ ι q ∈ V ∧ (D' t).chart z ∈ V ∧ ι q ∈ (D' t).chart.target ∧
        z = (D' t).chart.symm (ι q) ∧ baseCoordinates z ∈ W t ∧
        0 < normalRadius z ∧ normalRadius z < s / 2 ∧ normalRadius z < ε ∧
        R q = normalRadius z ∧
        (∀ a : ℝ, 0 < a → (ι q ∈ O a ↔ normalRadius z < a)) ∧
        R =ᶠ[𝓝 q] actualAdaptedRadius (D' t) ∧
        (∀ᶠ r in 𝓝 (normalRadius z), S.cutoff r = 1) ∧
        deriv S.cutoff (normalRadius z) = 0 ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R p ∧
        (∀ v : Model 4, mvfderiv (𝓡 4) R p (T v) = radialCoefficient z v) ∧
        mvfderiv (𝓡 4) R p (T u) = 1 ∧ mvfderiv (𝓡 4) R p (T w) = 0 ∧
        (∀ v : Model 4, v 2 = 0 → v 3 = 0 → mvfderiv (𝓡 4) R p (T v) = 0) ∧
        mvfderiv (𝓡 4) R p ≠ 0 := oneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneTubeRadiusSelectsTheUnitCutoffRegionOnEveryNormalChart
