import KnotHolonomy.ProofExecution20261113.OriginalTheCompactLowAxisControlsUniformSmallTubeNeighborhoods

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

namespace KnotHolonomy.ProofExecution20261113.OriginalLowPhysicalShellsHaveTheUnweightedRadialCutoffJet

variable {K : Representative} {d : ImmersedDisk K}

private theorem equalJets (G : Completion.Geometry d)
    (f g : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (h : f =ᶠ[𝓝 q] g) :
    mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
  rfl

private theorem compositionJet (G : Completion.Geometry d)
    (R ψ : ASDGeometry.Complement G → ℝ) (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (q : ASDGeometry.Complement G)
    (hr : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q)
    (he : ψ =ᶠ[𝓝 q] g ∘ R) :
    mvfderiv (𝓡 4) ψ q = deriv g (R q) • mvfderiv (𝓡 4) R q := by
  have hd := hg.differentiable (by simp) (R q)
  apply ContinuousLinearMap.ext
  intro v
  rw [equalJets G ψ _ q he, mvfderiv_comp_apply q hd.mdifferentiableAt
    (hr.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
  change mvfderiv (𝓡 4) R q v * deriv g (R q) =
    deriv g (R q) * mvfderiv (𝓡 4) R q v
  exact mul_comm _ _

private theorem smallGerm (G : Completion.Geometry d)
    (R ψ : ASDGeometry.Complement G → ℝ) (g : ℝ → ℝ) (r : ℝ)
    (hlo : ∀ x, 0 ≤ x → x ≤ r / 2 → g x = 0)
    (q : ASDGeometry.Complement G)
    (hp : 0 < R q) (hs : R q < r / 2) (hc : ContinuousAt R q)
    (he : ψ =ᶠ[𝓝 q] g ∘ R) :
    (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0 := by
  have hi : ∀ᶠ p in 𝓝 q, R p ∈ Ioo 0 (r / 2) :=
    hc.eventually (Ioo_mem_nhds hp hs)
  have h : ψ =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hi, he] with p h₁ h₂
    exact h₂.trans (hlo _ h₁.1.le h₁.2.le)
  refine ⟨h, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  unfold mvfderiv
  rw [h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))]
  simp only [mfderiv_const, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero]

/-- Compare radii from independent existential witnesses using only the
chart laws. Neither witness is constrained off the union of the targets. -/
private theorem compareRadii (G : Completion.Geometry d)
    (D' : Completion.Surface d → AdaptedNormalChart G)
    (R₀ R₁ : Completion.Ambient d → ℝ)
    (h₀ : ∀ t, ∀ y ∈ (D' t).chart.target,
      R₀ y = normalRadius ((D' t).chart.symm y))
    (h₁ : ∀ t, ∀ z ∈ (D' t).chart.source,
      R₁ ((D' t).chart z) = normalRadius z) :
    EqOn R₀ R₁ (⋃ t, (D' t).chart.target) := by
  intro y hy
  obtain ⟨t, ht⟩ := mem_iUnion.mp hy
  have he := h₁ t _ ((D' t).chart.map_target ht)
  rw [(D' t).chart.right_inv ht] at he
  exact (h₀ t y ht).trans he.symm

open OriginalTheCompactLowAxisControlsUniformSmallTubeNeighborhoods

theorem lowPhysicalShellsHaveTheUnweightedRadialCutoffJet :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
      (∀ q ∈ Shell ∩ Low, mvfderiv (𝓡 4) ψ q ≠ 0 →
        q ∈ L ∧ deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0) ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
        ∀ q : X, ι q = (D' t).chart z → H (ι q) ≤ 1 →
        q ∈ Shell ∩ Low ∧ R q = normalRadius z ∧ ι q ∈ V' ∧
        ψ q = ψ₀ (normalRadius z) ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q ∧
        (∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (normalRadius z) * mvfderiv (𝓡 4) R q v) ∧
        (q ∈ L ↔ r / 2 ≤ normalRadius z)) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        Shell = {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r} ∧
        (∀ q ∈ Shell, R =ᶠ[𝓝 q] ρ ∧ R q = ρ q ∧
          mvfderiv (𝓡 4) R q = mvfderiv (𝓡 4) ρ q) ∧
        (∀ q ∈ Shell ∩ Low, mvfderiv (𝓡 4) ψ q ≠ 0 →
          ρ q ∈ Icc (r / 2) r ∧ deriv ψ₀ (ρ q) ≠ 0 ∧ mvfderiv (𝓡 4) ρ q ≠ 0) ∧
        ∀ q ∈ Shell ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread hend H sigmaSet X ι
    R₀ V' U σ δ ε R hΩ hrad hR hpos hVΩ hsV ho hU hcl hone hδ hε
  obtain ⟨_, _, _, R₂, _, _, h₂, _, hlow, _⟩ :=
    theCompactLowAxisControlsUniformSmallTubeNeighborhoods
      G D' W s P O L₀ hs hW hid hL hsrc hread hend
  obtain ⟨a, ha, has, hnear⟩ := hlow U ho hU
  obtain ⟨r, hr, hmin⟩ := exists_between (lt_min ha (lt_min hδ hε))
  obtain ⟨hra, hrest⟩ := lt_min_iff.mp hmin
  obtain ⟨hrδ, hrε⟩ := lt_min_iff.mp hrest
  refine ⟨r, hr, hrδ, hrε, hra.trans has, ?_⟩
  intro Shell Low L
  have hi : Continuous ι := continuous_subtype_val
  have hmem (q : X) (hq : q ∈ Shell ∩ Low) : ι q ∈ U := by
    apply hnear _ hq.1.1 hq.2
    obtain ⟨t, ht⟩ := mem_iUnion.mp hq.1.1
    rw [h₂ t _ ht, ← hrad t _ ht]
    exact le_trans hq.1.2.2 hra.le
  have hcut (q : X) (hq : q ∈ Shell ∩ Low) :
      ι q ∈ U ∧ ι q ∈ V' ∧ ι q ∈ tsupport σ ∧
      (σ ∘ ι) =ᶠ[𝓝 q] fun _ => 1 := by
    have hu := hmem q hq
    have hc := subset_closure hu
    refine ⟨hu, hcl hc, ?_, ?_⟩
    · apply subset_closure
      change σ (ι q) ≠ 0
      rw [hone _ hc]
      exact one_ne_zero
    · filter_upwards [(ho.preimage hi).mem_nhds (show q ∈ ι ⁻¹' U from hu)] with p hp
      exact hone (ι p) (subset_closure (show ι p ∈ U from hp))
  have hsub : L ⊆ Shell := by
    intro q hq
    have hqΩ := hVΩ (hsV hq.2.1)
    exact ⟨hqΩ, hpos q hqΩ, hq.2.2.2⟩
  have hLiff : L = (Shell ∩ Low) ∩ {q | r / 2 ≤ R q} := by
    ext q
    constructor
    · intro h
      exact ⟨⟨hsub h, h.1⟩, h.2.2.1⟩
    · intro h
      exact ⟨h.1.2, (hcut q h.1).2.2.1, h.2, h.1.1.2.2⟩
  refine ⟨hsub, hLiff, hcut, ?_⟩
  intro χ hχ hlo hhi ψ₀ ψ
  have hg : ContDiff ℝ ∞ ψ₀ := contDiff_const.sub hχ
  have hd (x : ℝ) : deriv ψ₀ x = -deriv χ x :=
    ((hχ.differentiable (by simp) x).hasDerivAt.const_sub 1).deriv
  have hglo (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ r / 2) : ψ₀ x = 0 := by
    change 1 - χ x = 0
    rw [hlo _ hx hx', sub_self]
  have hghi (x : ℝ) (hx : r ≤ x) : ψ₀ x = 1 := by
    change 1 - χ x = 1
    rw [hhi _ hx, sub_zero]
  have hsmooth (q : X) (hq : q ∈ Shell) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q :=
    hR.contMDiffAt ((hΩ.preimage hi).mem_nhds (show q ∈ ι ⁻¹' Ω from hq.1))
  have he (q : X) (hq : q ∈ Shell ∩ Low) : ψ =ᶠ[𝓝 q] ψ₀ ∘ R := by
    filter_upwards [(hcut q hq).2.2.2] with p hp
    change σ (ι p) = 1 at hp
    change 1 - σ (ι p) * χ (R p) = 1 - χ (R p)
    rw [hp, one_mul]
  have hjet (q : X) (hq : q ∈ Shell ∩ Low) :
      mvfderiv (𝓡 4) ψ q = deriv ψ₀ (R q) • mvfderiv (𝓡 4) R q :=
    compositionJet G R ψ ψ₀ hg q (hsmooth q hq.1) (he q hq)
  have hsmall (q : X) (hq : q ∈ Shell ∩ Low) (ht : R q < r / 2) :
      (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0 :=
    smallGerm G R ψ ψ₀ r hglo q hq.1.2.1 ht
      (hsmooth q hq.1).continuousAt (he q hq)
  refine ⟨hg, hd, hglo, hghi, ?_, hsmall, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨he q hq, (he q hq).eq_of_nhds, hsmooth q hq.1,
      equalJets G _ _ q (he q hq), hjet q hq, ?_⟩
    intro v
    exact DFunLike.congr_fun (hjet q hq) v
  · intro q hq hn
    refine ⟨?_, ?_, ?_⟩
    · rw [hLiff]
      exact ⟨hq, le_of_not_gt (fun h => hn (hsmall q hq h).2)⟩
    · intro hz
      apply hn
      rw [hjet q hq, hd, hz, neg_zero, zero_smul]
    · intro hz
      apply hn
      rw [hjet q hq, hz, smul_zero]
  · intro t z hz hz' q hq hheight
    have ht : ι q ∈ (D' t).chart.target := by
      rw [hq]
      exact (D' t).chart.map_source hz
    have hqΩ : ι q ∈ Ω := mem_iUnion.mpr ⟨t, ht⟩
    have hval : R q = normalRadius z := by
      change R₀ (ι q) = normalRadius z
      rw [hrad t _ ht, hq, (D' t).chart.left_inv hz]
    have hq' : q ∈ Shell ∩ Low :=
      ⟨⟨hqΩ, hpos q hqΩ, hval.le.trans hz'⟩, hheight⟩
    have hj : mvfderiv (𝓡 4) ψ q =
        deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q := by
      rw [hjet q hq', hval]
    refine ⟨hq', hval, (hcut q hq').2.1, ?_, hj, ?_, ?_⟩
    · exact (he q hq').eq_of_nhds.trans (congrArg ψ₀ hval)
    · intro v
      exact DFunLike.congr_fun hj v
    · rw [hLiff]
      constructor
      · intro h
        exact le_trans h.2 hval.le
      · intro h
        exact ⟨hq', le_trans h hval.ge⟩
  · intro R₁ h₁ ρ
    have hc := compareRadii G D' R₀ R₁ hrad h₁
    have hh (q : X) (hq : ι q ∈ Ω) : R q = ρ q := hc hq
    have heq (q : X) (hq : q ∈ Shell) : R =ᶠ[𝓝 q] ρ := by
      filter_upwards [(hΩ.preimage hi).mem_nhds (show q ∈ ι ⁻¹' Ω from hq.1)] with p hp
      exact hh p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext q
      constructor
      · intro h
        exact ⟨h.1, (hh q h.1) ▸ h.2.1, (hh q h.1) ▸ h.2.2⟩
      · intro h
        exact ⟨h.1, (hh q h.1).symm ▸ h.2.1, (hh q h.1).symm ▸ h.2.2⟩
    · intro q hq
      exact ⟨heq q hq, hh q hq.1, equalJets G _ _ q (heq q hq)⟩
    · intro q hq hn
      rw [← hh q hq.1.1, ← equalJets G _ _ q (heq q hq.1)]
      refine ⟨⟨le_of_not_gt (fun h => hn (hsmall q hq h).2), hq.1.2.2⟩, ?_, ?_⟩
      · intro hz
        apply hn
        rw [hjet q hq, hz, zero_smul]
      · intro hz
        apply hn
        rw [hjet q hq, hz, smul_zero]
    · intro q hq
      constructor
      · filter_upwards [he q hq, heq q hq.1] with p hp hp'
        exact hp.trans (congrArg ψ₀ hp')
      · rw [hjet q hq, hh q hq.1.1, equalJets G _ _ q (heq q hq.1)]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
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
      (∀ q ∈ Shell ∩ Low, mvfderiv (𝓡 4) ψ q ≠ 0 →
        q ∈ L ∧ deriv χ (R q) ≠ 0 ∧ mvfderiv (𝓡 4) R q ≠ 0) ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, normalRadius z ≤ r →
        ∀ q : X, ι q = (D' t).chart z → H (ι q) ≤ 1 →
        q ∈ Shell ∩ Low ∧ R q = normalRadius z ∧ ι q ∈ V' ∧
        ψ q = ψ₀ (normalRadius z) ∧
        mvfderiv (𝓡 4) ψ q = deriv ψ₀ (normalRadius z) • mvfderiv (𝓡 4) R q ∧
        (∀ v : TangentSpace (𝓡 4) q,
          mvfderiv (𝓡 4) ψ q v = deriv ψ₀ (normalRadius z) * mvfderiv (𝓡 4) R q v) ∧
        (q ∈ L ↔ r / 2 ≤ normalRadius z)) ∧
      ∀ R₁ : M → ℝ,
        (∀ t, ∀ z ∈ (D' t).chart.source, R₁ ((D' t).chart z) = normalRadius z) →
        let ρ := R₁ ∘ ι
        Shell = {q : X | ι q ∈ Ω ∧ 0 < ρ q ∧ ρ q ≤ r} ∧
        (∀ q ∈ Shell, R =ᶠ[𝓝 q] ρ ∧ R q = ρ q ∧
          mvfderiv (𝓡 4) R q = mvfderiv (𝓡 4) ρ q) ∧
        (∀ q ∈ Shell ∩ Low, mvfderiv (𝓡 4) ψ q ≠ 0 →
          ρ q ∈ Icc (r / 2) r ∧ deriv ψ₀ (ρ q) ≠ 0 ∧ mvfderiv (𝓡 4) ρ q ≠ 0) ∧
        ∀ q ∈ Shell ∩ Low, ψ =ᶠ[𝓝 q] ψ₀ ∘ ρ ∧
          mvfderiv (𝓡 4) ψ q = deriv ψ₀ (ρ q) • mvfderiv (𝓡 4) ρ q := lowPhysicalShellsHaveTheUnweightedRadialCutoffJet

end KnotHolonomy.ProofExecution20261113.OriginalLowPhysicalShellsHaveTheUnweightedRadialCutoffJet
