import KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalDropNeedsNeitherAnOverlapCoverNorARatioDenominator

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalTheSinglePhysicalDropNeedsNeitherAnOverlapCoverNorARatioDenominator
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalTailLossForcesOneEndWithBothResidualsSmall

universe u

private theorem chooseInteriorStart
    (t₀ m : ℕ) (A₀ E₀ δ l : ℝ) (hδ : 0 < δ) :
    ∃ J : ℕ, t₀ ≤ J ∧ m + 3 ≤ J ∧ A₀ + 3 < (J : ℝ) ∧
      2000 * l ^ 4 * E₀ < ((J : ℝ) - A₀ - 1) * δ ^ 2 := by
  have hd : 0 < δ ^ 2 := pow_pos hδ 2
  let B := 2000 * l ^ 4 * E₀ / δ ^ 2
  obtain ⟨s, hs⟩ := exists_nat_gt (max (A₀ + 3) (B + A₀ + 1))
  let J := max s (max t₀ (m + 3))
  have hsJ : (s : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hboth := lt_of_lt_of_le hs hsJ
  have hJ : max t₀ (m + 3) ≤ J := le_max_right _ _
  refine ⟨J, (le_max_left _ _).trans hJ, (le_max_right _ _).trans hJ,
    (le_max_left _ _).trans_lt hboth, ?_⟩
  apply (div_lt_iff₀ hd).mp
  have hB : B + A₀ + 1 < (J : ℝ) := (le_max_right _ _).trans_lt hboth
  change B < (J : ℝ) - A₀ - 1
  linarith only [hB]

private theorem eventualTailWindow
    (t : ℕ → ℕ) (R V : ℕ → ℝ) (δ : ℝ) (J : ℕ)
    (ht : Tendsto t atTop atTop) (hR : Tendsto R atTop atTop)
    (hV : Tendsto V atTop (𝓝 0)) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, J < t n ∧ (J : ℝ) ≤ R n ∧ V n < δ ^ 2 / 2 := by
  have hsmall : ∀ᶠ n in atTop, V n < δ ^ 2 / 2 :=
    (tendsto_order.1 hV).2 _ (half_pos (pow_pos hδ 2))
  exact (ht.eventually (eventually_gt_atTop J)).and
    ((hR.eventually (eventually_ge_atTop (J : ℝ))).and hsmall)

private theorem selectFixedEnd
    (P : ℕ → ℕ → Bool → Prop)
    (hp : ∀ m, ∀ᶠ n in atTop, ∃ e, P m n e) :
    ∃ (e : Bool) (σ ρ : ℕ → ℕ), StrictMono σ ∧ StrictMono ρ ∧
      ∀ n, P (ρ n) (σ n) e := by
  obtain ⟨τ, hτ, hτp⟩ := extraction_forall_of_eventually
    (P := fun m n => ∃ e, P m n e) hp
  let Q := fun (e : Bool) (m : ℕ) => P m (τ m) e
  have hq : ∃ᶠ m in atTop, ∃ e, Q e m :=
    (Eventually.of_forall hτp).frequently
  obtain ⟨e, he⟩ := (frequently_exists (p := Q)).mp hq
  obtain ⟨ρ, hρ, hρp⟩ := extraction_of_frequently_atTop he
  exact ⟨e, τ ∘ ρ, ρ, hτ.comp hρ, hρ, hρp⟩

private theorem limitsAlongOriginalStages
    (δ : ℝ) (L c u Δ : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hu : ∀ n, c n ^ 2 * u n = L n ^ 2)
    (hn : ∀ n, 0 ≤ Δ n)
    (hr : ∀ n, Δ n < δ ^ 2 / (8 * L n ^ 4))
    (hs : ∀ n, c n ^ 2 * Δ n < 1 / L n ^ 2) :
    Tendsto (fun n => c n ^ 2 * u n) atTop atTop ∧
    Tendsto Δ atTop (𝓝 0) ∧
    Tendsto (fun n => c n ^ 2 * Δ n) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hL
  have h₄ : Tendsto (fun n => L n ^ 4) atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp hL
  have hden : Tendsto (fun n => 8 * L n ^ 4) atTop atTop :=
    h₄.const_mul_atTop (by norm_num)
  have hraw : Tendsto (fun n => δ ^ 2 / (8 * L n ^ 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hscaled : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₂
  refine ⟨?_, ?_, ?_⟩
  · exact h₂.congr (fun n => (hu n).symm)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hraw hn (fun n => (hr n).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hscaled
      (fun n => mul_nonneg (sq_nonneg (c n)) (hn n)) (fun n => (hs n).le)

private theorem assembleInteriorSequence
    (t : ℕ → ℕ) (A₀ δ : ℝ) (u Δ : ℕ → Bool → ℕ → ℝ)
    (hstage : ∀ m : ℕ, ∀ᶠ n in atTop, ∃ (e : Bool) (j : ℕ) (c : ℝ),
      m + 3 ≤ j ∧ A₀ + 3 < (j : ℝ) ∧ j < t n ∧ 0 < c ∧
      c ^ 2 * u n e j = ((m : ℝ) + 1) ^ 2 ∧
      0 ≤ Δ n e j ∧ Δ n e j < δ ^ 2 / (8 * ((m : ℝ) + 1) ^ 4) ∧
      c ^ 2 * Δ n e j < 1 / ((m : ℝ) + 1) ^ 2) :
    ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
      (∀ n, 3 ≤ j n ∧ A₀ + 3 < (j n : ℝ) ∧ j n < t (σ n) ∧ 0 < c n) ∧
      Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
      Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := by
  let Q := fun (m n : ℕ) (e : Bool) (j : ℕ) (c : ℝ) =>
    m + 3 ≤ j ∧ A₀ + 3 < (j : ℝ) ∧ j < t n ∧ 0 < c ∧
    c ^ 2 * u n e j = ((m : ℝ) + 1) ^ 2 ∧
    0 ≤ Δ n e j ∧ Δ n e j < δ ^ 2 / (8 * ((m : ℝ) + 1) ^ 4) ∧
    c ^ 2 * Δ n e j < 1 / ((m : ℝ) + 1) ^ 2
  obtain ⟨e, σ, ρ, hσ, hρ, hspec⟩ :=
    selectFixedEnd (fun m n e => ∃ j c, Q m n e j c) hstage
  choose j c hc using hspec
  have hstart (n : ℕ) : ρ n + 3 ≤ j n := (hc n).1
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_right (ρ n) 3).trans (hstart n))
      hρ.tendsto_atTop
  refine ⟨e, σ, j, c, hσ, hj, ?_, ?_⟩
  · intro n
    obtain ⟨hmin, ha, ht, hp, _⟩ := hc n
    exact ⟨(Nat.le_add_left 3 (ρ n)).trans hmin, ha, ht, hp⟩
  · let L := fun n => (ρ n : ℝ) + 1
    have hcast : Tendsto (fun n => (ρ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hρ.tendsto_atTop
    have hL : Tendsto L atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hcast
    apply limitsAlongOriginalStages δ L c
      (fun n => u (σ n) e (j n)) (fun n => Δ (σ n) e (j n)) hL
    · exact fun n => (hc n).2.2.2.2.1
    · exact fun n => (hc n).2.2.2.2.2.1
    · exact fun n => (hc n).2.2.2.2.2.2.1
    · exact fun n => (hc n).2.2.2.2.2.2.2


theorem a_whole_physical_tail_loss_forces_one_end_with_both_residuals_small :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let m := S.order
    let k := m-1
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let T := ASDAdjoint.CovariantTensor E
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (y : ℕ → S.Configuration) (Y : ℕ → T 1) (t : ℕ → ℕ),
    (∀ n, Phys (y n) (Y n)) → Tendsto t atTop atTop →
    Tendsto (fun n => ∫ p in U (t n), F (y n) p ∂μ) atTop (𝓝 0) →
    ∀ (i : Fin (k+1)) (δ : ℝ) (R : ℕ → ℝ), 0 < δ → Tendsto R atTop atTop →
    (∀ n, ENNReal.ofReal δ ≤ eLpNorm ((y n).val i) 2 (μ.restrict {p : P | R n ≤ h p})) →
    ∀ (Z : Bool → Type u) [∀ e, MeasurableSpace (Z e)]
      (ν₀ : ∀ _n : ℕ, ∀ e, Measure (ℝ × Z e)) (a b : ℕ → Bool → ℝ) (A₀ E₀ : ℝ)
      (r : ∀ n e, Lp F₄ 2 (ν₀ n e)),
    (∀ n e, a n e ≤ A₀) →
    (∀ n e, ∀ᵐ p ∂ν₀ n e, p.1 ∈ Icc (a n e) (b n e)) →
    (∀ n e, (∫ p, (1 + p.1 - a n e) * ‖r n e p‖ ^ 2 ∂ν₀ n e) ≤ 25 * E₀) →
    let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r n e p‖ ^ 2 ∂ν₀ n e
    let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
    ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
      (∀ n, 3 ≤ j n ∧ A₀ + 3 < (j n : ℝ) ∧ j n < t (σ n) ∧ 0 < c n) ∧
      Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
      Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro g m k A D T Phys h Emap W F U hGeom hMeasured
    y Y t hy ht htail i δ R hδ hR hloss Z _ ν₀ a b A₀ E₀ r ha hs hw Δ u
  obtain ⟨t₀, hdrop⟩ :=
    the_single_physical_drop_needs_neither_an_overlap_cover_nor_a_ratio_denominator
      S hGeom hMeasured
  let V := fun n => ∫ p in U (t n), F (y n) p ∂μ
  apply assembleInteriorSequence t A₀ δ u Δ
  intro m₁
  let l := (m₁ : ℝ) + 1
  have hl : 0 < l := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  obtain ⟨J₁, hj₀, hj₁, hA, hgap⟩ :=
    chooseInteriorStart t₀ m₁ A₀ E₀ δ l hδ
  have hA₁ : A₀ + 1 < (J₁ : ℝ) := by linarith only [hA]
  refine (eventualTailWindow t R V δ J₁ ht hR htail hδ).mono ?_
  rintro n ⟨hjt, hjR, hsmall⟩
  obtain ⟨j, e, hj, hjt', _, hn, _, hr, hscale⟩ :=
    hdrop (y n) (Y n) (hy n) i δ (R n) hδ (hloss n)
      Z (ν₀ n) (a n) (b n) A₀ E₀ (r n) (ha n) (hs n) (hw n)
      J₁ (t n) l hl hj₀ hjt hjR hA₁ hgap hsmall
  let c := l / Real.sqrt (u n e j)
  change 0 < c ∧ c ^ 2 * u n e j = l ^ 2 ∧ c ^ 2 * Δ n e j < 1 / l ^ 2 at hscale
  have hleft : A₀ + 3 < (j : ℝ) := hA.trans_le (Nat.cast_le.mpr hj)
  exact ⟨e, j, c, hj₁.trans hj, hleft, hjt', hscale.1, hscale.2.1, hn, hr, hscale.2.2⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let m := S.order
    let k := m-1
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let T := ASDAdjoint.CovariantTensor E
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (y : ℕ → S.Configuration) (Y : ℕ → T 1) (t : ℕ → ℕ),
    (∀ n, Phys (y n) (Y n)) → Tendsto t atTop atTop →
    Tendsto (fun n => ∫ p in U (t n), F (y n) p ∂μ) atTop (𝓝 0) →
    ∀ (i : Fin (k+1)) (δ : ℝ) (R : ℕ → ℝ), 0 < δ → Tendsto R atTop atTop →
    (∀ n, ENNReal.ofReal δ ≤ eLpNorm ((y n).val i) 2 (μ.restrict {p : P | R n ≤ h p})) →
    ∀ (Z : Bool → Type u) [∀ e, MeasurableSpace (Z e)]
      (ν₀ : ∀ _n : ℕ, ∀ e, Measure (ℝ × Z e)) (a b : ℕ → Bool → ℝ) (A₀ E₀ : ℝ)
      (r : ∀ n e, Lp F₄ 2 (ν₀ n e)),
    (∀ n e, a n e ≤ A₀) →
    (∀ n e, ∀ᵐ p ∂ν₀ n e, p.1 ∈ Icc (a n e) (b n e)) →
    (∀ n e, (∫ p, (1 + p.1 - a n e) * ‖r n e p‖ ^ 2 ∂ν₀ n e) ≤ 25 * E₀) →
    let Δ := fun (n : ℕ) (e : Bool) (j : ℕ) =>
      ∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r n e p‖ ^ 2 ∂ν₀ n e
    let u := fun (n : ℕ) (e : Bool) (j : ℕ) => ∫ p in W e j 0, F (y n) p ∂μ
    ∃ (e : Bool) (σ j : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧ Tendsto j atTop atTop ∧
      (∀ n, 3 ≤ j n ∧ A₀ + 3 < (j n : ℝ) ∧ j n < t (σ n) ∧ 0 < c n) ∧
      Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
      Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := a_whole_physical_tail_loss_forces_one_end_with_both_residuals_small.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalTailLossForcesOneEndWithBothResidualsSmall
