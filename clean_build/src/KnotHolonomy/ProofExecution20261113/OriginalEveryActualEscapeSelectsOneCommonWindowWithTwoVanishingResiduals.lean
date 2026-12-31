import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalLongSeamLeavesOnlyOneInteriorBadUnit
import KnotHolonomy.ProofExecution20261113.OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop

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
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalTheOriginalLongSeamLeavesOnlyOneInteriorBadUnit
open OriginalFiveTailsPayForTheTwoActualResidualWindowsAtEverySingleDrop
local notation "F₄" => PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualEscapeSelectsOneCommonWindowWithTwoVanishingResiduals

universe u

private theorem escapeOfNoBoundedRefinement (w : ℕ → ℝ)
    (h : ¬ ∃ (τ : ℕ → ℕ) (C : ℝ), StrictMono τ ∧ ∀ n, w (τ n) ≤ C) :
    Tendsto w atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro C
  by_contra hC
  have hf : ∃ᶠ n in atTop, w n < C := by
    intro hn
    exact hC (hn.mono fun _ hge => le_of_not_gt hge)
  obtain ⟨τ, hτ, hsmall⟩ := extraction_of_frequently_atTop hf
  exact h ⟨τ, C, hτ, fun n => (hsmall n).le⟩

private theorem selectSeamEscape
    (L t φ : ℕ → ℕ) (u : ℕ → Bool → ℕ → ℝ)
    (h : ¬ ∀ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ →
      (∀ i, d i < L (φ (σ i))) →
      ∃ (τ : ℕ → ℕ) (C : ℝ), StrictMono τ ∧
        ∀ i, (L (φ (σ (τ i))) : ℝ)^2 *
          u (σ (τ i)) e (t (φ (σ (τ i))) + d (τ i)) ≤ C) :
    ∃ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ ∧
      (∀ i, d i < L (φ (σ i))) ∧
      Tendsto (fun n => (L (φ (σ n)) : ℝ)^2 *
        u (σ n) e (t (φ (σ n)) + d n)) atTop atTop := by
  by_contra hnone
  apply h
  intro σ e d hσ hd
  by_contra hunbounded
  exact hnone ⟨σ, e, d, hσ, hd, escapeOfNoBoundedRefinement
    (fun n => (L (φ (σ n)) : ℝ)^2 * u (σ n) e (t (φ (σ n)) + d n))
    hunbounded⟩

private theorem seamPositions
    (N L t : ℕ → ℕ)
    (ht : ∀ n, t n = N n - L n - 3)
    (hlarge : ∀ n, n + L n + 12 + L n ^ 6 ≤ N n)
    (n d : ℕ) (hd : d < L n) :
    n + 9 + L n ^ 6 ≤ t n + d ∧ t n + d < N n - 3 := by
  have hn := hlarge n
  rw [ht n]
  omega

private theorem seamWeight (n L j : ℕ) (A : ℝ)
    (hj : n + 9 + L ^ 6 ≤ j) (ha : A ≤ (n : ℝ)) :
    (L : ℝ) ^ 6 ≤ (j : ℝ) - A - 1 := by
  have h : (n : ℝ) + 9 + (L : ℝ) ^ 6 ≤ (j : ℝ) := by
    exact_mod_cast hj
  linarith only [h, ha]

private theorem windowEstimate
    (Z : Bool → Type u) [∀ e, MeasurableSpace (Z e)]
    (ν₀ : ∀ e, Measure (ℝ × Z e)) (a b : Bool → ℝ) (A₀ E₀ : ℝ)
    (r : ∀ e, Lp F₄ 2 (ν₀ e))
    (ha : ∀ e, a e ≤ A₀)
    (hs : ∀ e, ∀ᵐ p ∂ν₀ e, p.1 ∈ Icc (a e) (b e))
    (hw : ∀ e, (∫ p, (1 + p.1 - a e) * ‖r e p‖ ^ 2 ∂ν₀ e) ≤ 25 * E₀)
    (e : Bool) (j : ℕ) (c : ℝ) (hc : c ^ 6 ≤ (j : ℝ) - A₀ - 1) :
    let Δ := ∫ p in {p : ℝ × Z e | |p.1 - (j : ℝ)| ≤ 2}, ‖r e p‖ ^ 2 ∂ν₀ e
    0 ≤ Δ ∧ c ^ 6 * Δ ≤ 250 * E₀ := by
  intro Δ
  obtain ⟨_, hpos, _, hweight, hdrop⟩ :=
    five_tails_pay_for_the_two_actual_residual_windows_at_every_single_drop
      Z ν₀ a b A₀ E₀ r ha hs hw
  obtain ⟨hn, hd⟩ := hdrop e j
  have hle := hd.trans (sub_le_self _ (hpos (j + 1)))
  exact ⟨hn, (mul_le_mul hc hle hn
    ((show 0 ≤ c ^ 6 by positivity).trans hc)).trans (hweight j)⟩

private theorem seamResidualLimits
    (c Δ : ℕ → ℝ) (C : ℝ)
    (hc : Tendsto c atTop atTop)
    (h : ∀ᶠ n in atTop, 0 ≤ Δ n ∧ c n ^ 6 * Δ n ≤ C) :
    Tendsto Δ atTop (𝓝 0) ∧
      Tendsto (fun n => c n ^ 2 * Δ n) atTop (𝓝 0) := by
  have h₄ : Tendsto (fun n => c n ^ 4) atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp hc
  have h₆ : Tendsto (fun n => c n ^ 6) atTop atTop :=
    (tendsto_pow_atTop (n := 6) (by decide)).comp hc
  have hraw : Tendsto (fun n => C / c n ^ 6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₆
  have hscaled : Tendsto (fun n => C / c n ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₄
  have hp := hc.eventually (eventually_gt_atTop (0 : ℝ))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hraw
      (h.mono fun _ hn => hn.1) ?_
    filter_upwards [h, hp] with n hn hpos
    apply (le_div_iff₀ (pow_pos hpos 6)).2
    rw [mul_comm]
    exact hn.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (h.mono fun n hn => mul_nonneg (sq_nonneg (c n)) hn.1) ?_
    filter_upwards [h, hp] with n hn hpos
    apply (le_div_iff₀ (pow_pos hpos 4)).2
    calc
      c n ^ 2 * Δ n * c n ^ 4 = c n ^ 6 * Δ n := by ring
      _ ≤ C := hn.2


theorem every_actual_escape_selects_one_common_window_with_two_vanishing_residuals :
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
    let _N := fun p j => ASDDomains.Sobolev E J S.atlas g μ A D p j
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (N φ : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1), StrictMono φ →
      let L := fun n : ℕ => n+1
      let t := fun n => N n - L n - 3
      let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
      let q := fun n (s : ℝ) =>
        (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      (∀ i, Phys (x (φ i)) (X (φ i)) ∧ Phys (y i) (Y i)) →
      (∀ i j, ∀ᵐ p ∂μ, q (φ i) (h p) = 1 → deriv (q (φ i)) (h p) = 0 →
        op p (X (φ i) p (fun _ => v p j)) = op p (Y i p (fun _ => v p j))) →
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
        (∀ n, 3 ≤ j n ∧ j n < N (φ (σ n)) - 3 ∧ 0 < c n) ∧
        ((∀ n, j n < t (φ (σ n))) ∨
          (∀ n, t (φ (σ n)) ≤ j n ∧ c n = (L (φ (σ n)) : ℝ))) ∧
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
  intro g m k A D T _N Phys op v h Emap W F U hGeom hMeasured N φ x y X Y hφ L t θ q
    hlarge hsmall hphys hrows
    i δ R hδ hR hloss Z _ ν₀ a b A₀ E₀ r ha hs hw Δ u
  by_cases hbound : ∀ (σ : ℕ → ℕ) (e : Bool) (d : ℕ → ℕ), StrictMono σ →
      (∀ i, d i < L (φ (σ i))) →
      ∃ (τ : ℕ → ℕ) (C : ℝ), StrictMono τ ∧
        ∀ i, (L (φ (σ (τ i))) : ℝ)^2 *
          u (σ (τ i)) e (t (φ (σ (τ i))) + d (τ i)) ≤ C
  · obtain ⟨e, σ, j, c, hσ, hj, hloc, hdiv, hres⟩ :=
      the_original_long_seam_leaves_only_one_interior_bad_unit
        S hGeom hMeasured N φ x y X Y hφ hlarge hsmall hphys hrows hbound
        i δ R hδ hR hloss Z ν₀ a b A₀ E₀ r ha hs hw
    refine ⟨e, σ, j, c, hσ, hj, ?_, Or.inl ?_, hdiv, hres⟩
    · intro n
      obtain ⟨hmin, _, hbefore, hp⟩ := hloc n
      refine ⟨hmin, hbefore.trans_le ?_, hp⟩
      change N (φ (σ n)) - L (φ (σ n)) - 3 ≤ N (φ (σ n)) - 3
      exact Nat.sub_le_sub_right (Nat.sub_le _ _) _
    · exact fun n => (hloc n).2.2.1
  obtain ⟨σ, e, d, hσ, hd, hdiv⟩ := selectSeamEscape L t φ u hbound
  let s := φ ∘ σ
  let j := fun n => t (s n) + d n
  let c := fun n => (L (s n) : ℝ)
  have hsTop : Tendsto s atTop atTop := (hφ.comp hσ).tendsto_atTop
  have hloc (n : ℕ) :
      s n + 9 + L (s n) ^ 6 ≤ j n ∧ j n < N (s n) - 3 :=
    seamPositions N L t (fun _ => rfl) hlarge (s n) (d n) (hd n)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop_mono ?_ hsTop
    intro n
    have hn := (hloc n).1
    omega
  have hL (n : ℕ) : 0 < L (s n) := Nat.succ_pos _
  have hc : Tendsto c atTop atTop := by
    have hnat : Tendsto (fun n => L (s n)) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ (s n)) hsTop
    exact tendsto_natCast_atTop_atTop.comp hnat
  refine ⟨e, σ, j, c, hσ, hj, ?_, Or.inr ?_, hdiv, ?_⟩
  · intro n
    refine ⟨?_, (hloc n).2, Nat.cast_pos.mpr (hL n)⟩
    have hn := (hloc n).1
    omega
  · exact fun n => ⟨Nat.le_add_right _ _, rfl⟩
  · apply seamResidualLimits c (fun n => Δ (σ n) e (j n)) (250 * E₀) hc
    have hcast : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hsTop
    filter_upwards [hcast.eventually (eventually_ge_atTop A₀)] with n hn
    have hweight : c n ^ 6 ≤ (j n : ℝ) - A₀ - 1 :=
      seamWeight (s n) (L (s n)) (j n) A₀ (hloc n).1 hn
    exact windowEstimate Z (ν₀ (σ n)) (a (σ n)) (b (σ n)) A₀ E₀
      (r (σ n)) (ha (σ n)) (hs (σ n)) (hw (σ n)) e (j n) (c n) hweight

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
    let _N := fun p j => ASDDomains.Sobolev E J S.atlas g μ A D p j
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    let U := fun (t : ℕ) => {p : P | (t : ℝ) ≤ h p}
    S.GeometryConditions → Measured S →
    ∀ (N φ : ℕ → ℕ) (x y : ℕ → S.Configuration) (X Y : ℕ → T 1), StrictMono φ →
      let L := fun n : ℕ => n+1
      let t := fun n => N n - L n - 3
      let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
      let q := fun n (s : ℝ) =>
        (∑ i ∈ Finset.range (L n), θ (s - ((t n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
      (∀ n, (∫ p in U (N n - L n - 4), F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      (∀ i, Phys (x (φ i)) (X (φ i)) ∧ Phys (y i) (Y i)) →
      (∀ i j, ∀ᵐ p ∂μ, q (φ i) (h p) = 1 → deriv (q (φ i)) (h p) = 0 →
        op p (X (φ i) p (fun _ => v p j)) = op p (Y i p (fun _ => v p j))) →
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
        (∀ n, 3 ≤ j n ∧ j n < N (φ (σ n)) - 3 ∧ 0 < c n) ∧
        ((∀ n, j n < t (φ (σ n))) ∨
          (∀ n, t (φ (σ n)) ≤ j n ∧ c n = (L (φ (σ n)) : ℝ))) ∧
        Tendsto (fun n => (c n)^2 * u (σ n) e (j n)) atTop atTop ∧
        Tendsto (fun n => Δ (σ n) e (j n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (c n)^2 * Δ (σ n) e (j n)) atTop (𝓝 0) := every_actual_escape_selects_one_common_window_with_two_vanishing_residuals.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualEscapeSelectsOneCommonWindowWithTwoVanishingResiduals
