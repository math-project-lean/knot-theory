import KnotHolonomy.ProofExecution20261113.OriginalLowPhysicalShellsHaveTheUnweightedRadialCutoffJet
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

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
open CompletionOrientedNormalFrame
open ASDNormalConventions (axisCoordinates)
open ASDGeometry

open OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

open OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open OriginalProjectionPreservesHighTimeAndSideOnTheEntireTube

open MeasureTheory
open scoped MeasureTheory
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open OriginalLowPhysicalShellsHaveTheUnweightedRadialCutoffJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell

universe u

/-- No measurable boundary hypothesis is needed for extending the domain
of integration. The integrand itself is zero at every added point. -/
private theorem supportedIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (j : X → ℝ) (k : ℝ) (L D : Set X)
    (hi : Integrable j μ) (hk : k = -(∫ q, j q ∂μ))
    (hz : ∀ q ∉ L, j q = 0) (hs : L ⊆ D) :
    (∀ q ∉ D, j q = 0) ∧
    (∀ᵐ q ∂μ, q ∉ D → j q = 0) ∧
    IntegrableOn j D μ ∧ k = -(∫ q in D, j q ∂μ) ∧
    (∫ q in D, |j q| ∂μ) = (∫ q, |j q| ∂μ) ∧
    |k| ≤ (∫ q in D, |j q| ∂μ) := by
  have hoff (q : X) (hq : q ∉ D) : j q = 0 :=
    hz q (fun h => hq (hs h))
  have ha (q : X) (hq : q ∉ D) : |j q| = 0 := by
    rw [hoff q hq, abs_zero]
  have he : (∫ q in D, |j q| ∂μ) = (∫ q, |j q| ∂μ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero ha
  refine ⟨hoff, Eventually.of_forall hoff, hi.integrableOn, ?_, he, ?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
    exact hk
  · rw [he, hk, abs_neg]
    exact abs_integral_le_integral_abs

/-- The coefficient on the upper part is checked separately. In particular
the identity for the derivative of the cutoff is required only below. -/
private theorem splitHeight (h j c : ℝ) (A : Prop)
    (hl : h ≤ 1 → A) (hu : 1 < h → j = 0)
    (hc : h ≤ 1 → A → j = c) (hz : 1 < h → c = 0) :
    j = c := by
  rcases le_or_gt h 1 with h₀ | h₀
  · exact hc h₀ (hl h₀)
  · exact (hu h₀).trans (hz h₀).symm

theorem theRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle),
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let sigmaSet := range (Completion.surfaceMap d)
  let X := ASDGeometry.Complement G
  let ι := fun q : X => q.val
  ∀ (R₀ : M → ℝ) (V' U : Set M) (σ : M → ℝ) (δ ε : ℝ),
  let R := R₀ ∘ ι
  IsOpen Ω →
  (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) →
  ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) →
  (∀ q : X, ι q ∈ Ω → 0 < R q) →
  V' ⊆ Ω → tsupport σ ⊆ V' →
  IsOpen U → sigmaSet ⊆ U → closure U ⊆ V' →
  (∀ y ∈ closure U, σ y = 1) → 0 < δ → 0 < ε →
  letI : MeasurableSpace X := borel X
  let j := nativeRelativeDerivativeDensity S S.reference B
  let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  (∀ r : ℝ, 0 < r → r < δ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x, r ≤ x → χ x = 0) →
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0)) →
  ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < ε ∧ r < s / 2 ∧
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < R q ∧ R q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
    L ⊆ Shell ∧
    L = (Shell ∩ Low) ∩ {q | r / 2 ≤ R q} ∧
    (∀ q ∈ Shell ∩ Low, ι q ∈ U ∧ ι q ∈ V' ∧
      ι q ∈ tsupport σ ∧ (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x, r ≤ x → χ x = 0) →
      let ψ₀ := fun x => 1 - χ x
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      ContDiff ℝ ∞ ψ₀ ∧
      (∀ x, deriv ψ₀ x = -deriv χ x) ∧
      (∀ x, 0 ≤ x → x ≤ r / 2 → ψ₀ x = 0) ∧
      (∀ x, r ≤ x → ψ₀ x = 1) ∧
      (∀ q ∈ Shell ∩ Low,
        ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧ ψ q = ψ₀ (R q) ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
        mvfderiv (𝓡 4) ψ q = mvfderiv (𝓡 4) (ψ₀ ∘ R) q ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q ∧
        ∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (R q) * mvfderiv (𝓡 4) R q v) ∧
      (∀ q ∈ Shell ∩ Low, R q < r / 2 →
        (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0) ∧
      (∀ q ∉ Shell, j ψ q = 0) ∧
      (∀ᵐ q ∂S.measure, q ∉ Shell → j ψ q = 0) ∧
      (∀ q : X, 1 < H (ι q) → j ψ q = 0) ∧
      (∀ q : X, R q < r / 2 → j ψ q = 0) ∧
      (∀ q : X, j ψ q ≠ 0 →
        q ∈ L ∧ q ∈ Shell ∩ Low ∧ ι q ∈ V' ∧
        R q ∈ Icc (r / 2) r ∧ ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q) ∧
      IntegrableOn (j ψ) Shell S.measure ∧
      k = -(∫ q in Shell, j ψ q ∂S.measure) ∧
      IntegrableOn (j ψ) (Shell ∩ Low) S.measure ∧
      k = -(∫ q in Shell ∩ Low, j ψ q ∂S.measure) ∧
      (∫ q in Shell, |j ψ q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure) ∧
      |k| ≤ (∫ q in Shell, |j ψ q| ∂S.measure) ∧
      (∀ q ∈ Shell ∩ Low, j ψ q = j (ψ₀ ∘ R) q) ∧
      j ψ = (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) ∧
      Integrable ((Shell ∩ Low).indicator (j (ψ₀ ∘ R))) S.measure ∧
      k = -(∫ q, (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) q ∂S.measure) ∧
      (∀ f : X → ℝ, EqOn f (j ψ) (Shell ∩ Low) →
        (∀ q ∈ Shell, 1 < H (ι q) → f q = 0) →
        EqOn f (j ψ) Shell ∧
        (MeasurableSet Shell →
          k = -(∫ q in Shell, f q ∂S.measure) ∧
          (∫ q in Shell, |f q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure))) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        let Shell' := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
        Shell = Shell' ∧
        IntegrableOn (j ψ) Shell' S.measure ∧
        (∀ᵐ q ∂S.measure, q ∉ Shell' → j ψ q = 0) ∧
        k = -(∫ q in Shell', j ψ q ∂S.measure) ∧
        (∀ q ∈ Shell' ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) ∧
        ∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
          ∀ q : X, ι q = (D' t).chart z →
          q ∈ Shell' ∧ ρ q = normalRadius z ∧
          (H (ι q) ≤ 1 →
            ι q ∈ V' ∧ ψ q = ψ₀ (normalRadius z) ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q) ∧
          (1 < H (ι q) → j ψ q = 0) ∧
          ∀ c : ℝ,
            (H (ι q) ≤ 1 →
              mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q →
              j ψ q = c) →
            (1 < H (ι q) → c = 0) →
            j ψ q = c := by
  intro K d ν omega S B G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread hend H sigmaSet X ι
    R₀ V' U σ δ ε R hΩ hrad hR hpos hVΩ hsV ho hU hcl hone hδ hε
  let _ : MeasurableSpace X := borel X
  intro j k hsupply
  obtain ⟨r, hr, hrδ, hrε, hrs, hsub, hLiff, hcut, hall⟩ :=
    lowPhysicalShellsHaveTheUnweightedRadialCutoffJet G D' W s P O L₀
      hs hW hid hL hsrc hread hend R₀ V' U σ δ ε hΩ hrad hR hpos
      hVΩ hsV ho hU hcl hone hδ hε
  refine ⟨r, hr, hrδ, hrε, hrs, ?_⟩
  intro Shell Low L
  refine ⟨hsub, hLiff, hcut, ?_⟩
  intro χ hχ hlo hhi ψ₀ ψ
  obtain ⟨hg, hd, hglo, hghi, hjet, hsmall, _, hchart, hcompare⟩ :=
    hall χ hχ hlo hhi
  obtain ⟨hi, hk, hz⟩ := hsupply r hr hrδ χ hχ hlo hhi
  have hlow : L ⊆ Shell ∩ Low := by
    intro q hq
    exact ⟨hsub hq, hq.1⟩
  obtain ⟨hoff, hae, hint, hcharge, habs, hbound⟩ :=
    supportedIntegral S.measure (j ψ) k L Shell hi hk hz hsub
  obtain ⟨_, _, hintLow, hchargeLow, _⟩ :=
    supportedIntegral S.measure (j ψ) k L (Shell ∩ Low) hi hk hz hlow
  have hhigh (q : X) (hq : 1 < H (ι q)) : j ψ q = 0 :=
    hz q (fun h => not_le.mpr hq h.1)
  have hinner (q : X) (hq : R q < r / 2) : j ψ q = 0 :=
    hz q (fun h => not_le.mpr hq h.2.2.1)
  have hradial (q : X) (hq : q ∈ Shell ∩ Low) : j ψ q = j (ψ₀ ∘ R) q := by
    have hj := (hjet q hq).2.2.2.1
    change nativeRelativeDerivativeDensity S S.reference B ψ q =
      nativeRelativeDerivativeDensity S S.reference B (ψ₀ ∘ R) q
    unfold nativeRelativeDerivativeDensity nativeDifferentialWedgedWithRelative
    rw [hj]
  have hrestrict : j ψ = (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) := by
    funext q
    by_cases hq : q ∈ Shell ∩ Low
    · rw [Set.indicator_of_mem hq]
      exact hradial q hq
    · rw [Set.indicator_of_notMem hq]
      exact hz q (fun h => hq (hlow h))
  have hi' : Integrable ((Shell ∩ Low).indicator (j (ψ₀ ∘ R))) S.measure := by
    rw [← hrestrict]
    exact hi
  have hk' : k = -(∫ q, (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) q ∂S.measure) := by
    rw [← hrestrict]
    exact hk
  refine ⟨hg, hd, hglo, hghi, hjet, hsmall, hi, hk, hz, hoff, hae, hhigh,
    hinner, ?_, hint, hcharge, hintLow, hchargeLow, habs, hbound,
    hradial, hrestrict, hi', hk', ?_, ?_⟩
  · intro q hn
    have hq : q ∈ L := by
      by_contra h
      exact hn (hz q h)
    have ha := hlow hq
    obtain ⟨he, _, _, _, hj, _⟩ := hjet q ha
    exact ⟨hq, ha, (hcut q ha).2.1, hq.2.2, he, hj⟩
  · intro f hf hfhigh
    have he : EqOn f (j ψ) Shell := by
      intro q hq
      rcases le_or_gt (H (ι q)) 1 with ht | ht
      · exact hf (show q ∈ Shell ∩ Low from ⟨hq, ht⟩)
      · exact (hfhigh q hq ht).trans (hhigh q ht).symm
    refine ⟨he, ?_⟩
    intro hm
    have he' : EqOn (fun q => |f q|) (fun q => |j ψ q|) Shell := by
      intro q hq
      exact congrArg abs (he hq)
    constructor
    · rw [setIntegral_congr_fun hm he]
      exact hcharge
    · exact (setIntegral_congr_fun hm he').trans habs
  · intro R₁ h₁ ρ Shell'
    obtain ⟨he, hrho, _, htransfer⟩ := hcompare R₁ h₁
    have hsame : Shell = Shell' := he
    refine ⟨hsame, hsame ▸ hint, ?_, ?_, ?_, ?_⟩
    · rw [← hsame]
      exact hae
    · rw [← hsame]
      exact hcharge
    · rw [← hsame]
      exact htransfer
    intro t z hz₀ hzr q hq
    have ht : ι q ∈ (D' t).chart.target := by
      rw [hq]
      exact (D' t).chart.map_source hz₀
    have hqΩ : ι q ∈ Ω := mem_iUnion.mpr ⟨t, ht⟩
    have hval : ρ q = normalRadius z := by
      change R₁ (ι q) = normalRadius z
      rw [hq, h₁ t z hz₀]
    have hval₀ : R q = normalRadius z := by
      change R₀ (ι q) = normalRadius z
      rw [hrad t _ ht, hq, (D' t).chart.left_inv hz₀]
    have hS : q ∈ Shell := ⟨hqΩ, hpos q hqΩ, hval₀.le.trans hzr⟩
    have hder := (hrho q hS).2.2
    have hphysical (hl : H (ι q) ≤ 1) :
        ι q ∈ V' ∧ ψ q = ψ₀ (normalRadius z) ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q := by
      obtain ⟨_, _, hv, hvψ, hj, _⟩ := hchart t z hz₀ hzr q hq hl
      refine ⟨hv, hvψ, ?_⟩
      rw [hj, hder]
    refine ⟨hsame ▸ hS, hval, hphysical, hhigh q, ?_⟩
    intro c hc hzero
    exact splitHeight (H (ι q)) (j ψ q) c _
      (fun hl => (hphysical hl).2.2) (hhigh q) hc hzero

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle),
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let sigmaSet := range (Completion.surfaceMap d)
  let X := ASDGeometry.Complement G
  let ι := fun q : X => q.val
  ∀ (R₀ : M → ℝ) (V' U : Set M) (σ : M → ℝ) (δ ε : ℝ),
  let R := R₀ ∘ ι
  IsOpen Ω →
  (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) →
  ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) →
  (∀ q : X, ι q ∈ Ω → 0 < R q) →
  V' ⊆ Ω → tsupport σ ⊆ V' →
  IsOpen U → sigmaSet ⊆ U → closure U ⊆ V' →
  (∀ y ∈ closure U, σ y = 1) → 0 < δ → 0 < ε →
  letI : MeasurableSpace X := borel X
  let j := nativeRelativeDerivativeDensity S S.reference B
  let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
  (∀ r : ℝ, 0 < r → r < δ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x, r ≤ x → χ x = 0) →
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0)) →
  ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < ε ∧ r < s / 2 ∧
    let Shell := {q : X | ι q ∈ Ω ∧ 0 < R q ∧ R q ≤ r}
    let Low := {q : X | H (ι q) ≤ 1}
    let L := {q : X | H (ι q) ≤ 1 ∧ ι q ∈ tsupport σ ∧ R q ∈ Icc (r / 2) r}
    L ⊆ Shell ∧
    L = (Shell ∩ Low) ∩ {q | r / 2 ≤ R q} ∧
    (∀ q ∈ Shell ∩ Low, ι q ∈ U ∧ ι q ∈ V' ∧
      ι q ∈ tsupport σ ∧ (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1) ∧
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x, 0 ≤ x → x ≤ r / 2 → χ x = 1) →
      (∀ x, r ≤ x → χ x = 0) →
      let ψ₀ := fun x => 1 - χ x
      let ψ := fun q : X => 1 - σ (ι q) * χ (R q)
      ContDiff ℝ ∞ ψ₀ ∧
      (∀ x, deriv ψ₀ x = -deriv χ x) ∧
      (∀ x, 0 ≤ x → x ≤ r / 2 → ψ₀ x = 0) ∧
      (∀ x, r ≤ x → ψ₀ x = 1) ∧
      (∀ q ∈ Shell ∩ Low,
        ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧ ψ q = ψ₀ (R q) ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q ∧
        mvfderiv (𝓡 4) ψ q = mvfderiv (𝓡 4) (ψ₀ ∘ R) q ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q ∧
        ∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (R q) * mvfderiv (𝓡 4) R q v) ∧
      (∀ q ∈ Shell ∩ Low, R q < r / 2 →
        (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
      Integrable (j ψ) S.measure ∧ k = -(∫ q, j ψ q ∂S.measure) ∧
      (∀ q ∉ L, j ψ q = 0) ∧
      (∀ q ∉ Shell, j ψ q = 0) ∧
      (∀ᵐ q ∂S.measure, q ∉ Shell → j ψ q = 0) ∧
      (∀ q : X, 1 < H (ι q) → j ψ q = 0) ∧
      (∀ q : X, R q < r / 2 → j ψ q = 0) ∧
      (∀ q : X, j ψ q ≠ 0 →
        q ∈ L ∧ q ∈ Shell ∩ Low ∧ ι q ∈ V' ∧
        R q ∈ Icc (r / 2) r ∧ ψ =ᶠ[𝓝 q] ψ₀ ∘ R ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q) ∧
      IntegrableOn (j ψ) Shell S.measure ∧
      k = -(∫ q in Shell, j ψ q ∂S.measure) ∧
      IntegrableOn (j ψ) (Shell ∩ Low) S.measure ∧
      k = -(∫ q in Shell ∩ Low, j ψ q ∂S.measure) ∧
      (∫ q in Shell, |j ψ q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure) ∧
      |k| ≤ (∫ q in Shell, |j ψ q| ∂S.measure) ∧
      (∀ q ∈ Shell ∩ Low, j ψ q = j (ψ₀ ∘ R) q) ∧
      j ψ = (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) ∧
      Integrable ((Shell ∩ Low).indicator (j (ψ₀ ∘ R))) S.measure ∧
      k = -(∫ q, (Shell ∩ Low).indicator (j (ψ₀ ∘ R)) q ∂S.measure) ∧
      (∀ f : X → ℝ, EqOn f (j ψ) (Shell ∩ Low) →
        (∀ q ∈ Shell, 1 < H (ι q) → f q = 0) →
        EqOn f (j ψ) Shell ∧
        (MeasurableSet Shell →
          k = -(∫ q in Shell, f q ∂S.measure) ∧
          (∫ q in Shell, |f q| ∂S.measure) = (∫ q, |j ψ q| ∂S.measure))) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        let Shell' := {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r}
        Shell = Shell' ∧
        IntegrableOn (j ψ) Shell' S.measure ∧
        (∀ᵐ q ∂S.measure, q ∉ Shell' → j ψ q = 0) ∧
        k = -(∫ q in Shell', j ψ q ∂S.measure) ∧
        (∀ q ∈ Shell' ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q) ∧
        ∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
          ∀ q : X, ι q = (D' t).chart z →
          q ∈ Shell' ∧ ρ q = normalRadius z ∧
          (H (ι q) ≤ 1 →
            ι q ∈ V' ∧ ψ q = ψ₀ (normalRadius z) ∧
            mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q) ∧
          (1 < H (ι q) → j ψ q = 0) ∧
          ∀ c : ℝ,
            (H (ι q) ≤ 1 →
              mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) ρ q →
              j ψ q = c) →
            (1 < H (ι q) → c = 0) →
            j ψ q = c := theRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRelativeChargeIsCarriedByTheLowPartOfThePhysicalTubeShell
