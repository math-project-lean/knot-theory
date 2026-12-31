import KnotHolonomy.ProofExecution20261113.OriginalPrescribedRootLiftsTheSmoothNormalRotation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter
open scoped _root_.Topology ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped Matrix
open KnotHolonomy.ProofExecution20261113.OriginalPrescribedRootLiftsTheSmoothNormalRotation

namespace KnotHolonomy.ProofExecution20261113.OriginalMatchingNormalLiftsGiveSmoothChartTransitions

/-- The base relation fixes the radius even when one point lies on the
axis.  Only the punctured case determines a particular root. -/
private theorem selectInitialRotation
    (ν : ℕ) (hν : 0 < ν) (b : Circle) (z w : Model 2)
    (hwz : coverMap ν w = normalRotation b (coverMap ν z)) :
    ‖w‖ = ‖z‖ ∧ (w = 0 ↔ z = 0) ∧
    ∃ c : Circle, c ^ ν = b ∧ w = normalRotation c z := by
  have hn : ‖w‖ = ‖z‖ := by
    calc
      ‖w‖ = ‖coverMap ν w‖ := (coverMap_norm ν w).symm
      _ = ‖normalRotation b (coverMap ν z)‖ := congrArg norm hwz
      _ = ‖coverMap ν z‖ := normalRotation_norm b _
      _ = ‖z‖ := coverMap_norm ν z
  have hziff : w = 0 ↔ z = 0 := by
    have h : ‖w‖ = 0 ↔ ‖z‖ = 0 := by rw [hn]
    simpa only [norm_eq_zero] using h
  refine ⟨hn, hziff, ?_⟩
  by_cases hz : z = 0
  · have hw := hziff.mpr hz
    let t := Complex.arg (b : ℂ) / (ν : ℝ)
    have hpos : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
    have ht : (ν : ℝ) * t = Complex.arg (b : ℂ) :=
      mul_div_cancel₀ _ hpos
    refine ⟨Circle.exp t, ?_, ?_⟩
    · rw [← Circle.exp_natCast_mul, ht, Circle.exp_arg]
    · rw [hw, hz, map_zero]
  · have hw : w ≠ 0 := mt hziff.mp hz
    have hphase : normalPhase w ^ ν = b * normalPhase z ^ ν := by
      calc
        normalPhase w ^ ν = normalPhase (coverMap ν w) :=
          (normalPhase_cover ν hw).symm
        _ = normalPhase (normalRotation b (coverMap ν z)) :=
          congrArg normalPhase hwz
        _ = b * normalPhase (coverMap ν z) :=
          normalPhase_rotation b (coverMap_ne_zero ν hz)
        _ = b * normalPhase z ^ ν := by rw [normalPhase_cover ν hz]
    refine ⟨normalPhase w / normalPhase z, ?_,
      (normalRotation_phase_quotient hz hw hn).symm⟩
    rw [div_pow, hphase, mul_div_cancel_right]

/-- A prescribed value can be recovered from its effect on a single
nonzero vector.  No phase identification is made at zero. -/
private theorem determinedOffAxis
    (z w : Model 2) (c : Circle) (hw : w = normalRotation c z)
    (hz : z ≠ 0) :
    c = normalPhase w / normalPhase z ∧
    ∀ d : Circle, w = normalRotation d z → d = c := by
  have recover (d : Circle) (hd : w = normalRotation d z) :
      d = normalPhase w / normalPhase z := by
    rw [hd, normalPhase_rotation d hz, mul_div_cancel_right]
  have hc := recover c hw
  refine ⟨hc, ?_⟩
  intro d hd
  exact (recover d hd).trans hc.symm

/-- Rotation and inverse rotation have the same radial and commutation
properties.  In particular these equations apply to every deck element. -/
private theorem inverseAndCommutation (c : Circle) :
    (∀ v : Model 2,
      normalRotation c⁻¹ (normalRotation c v) = v ∧
      normalRotation c (normalRotation c⁻¹ v) = v ∧
      ‖normalRotation c v‖ = ‖v‖ ∧
      ‖normalRotation c⁻¹ v‖ = ‖v‖) ∧
    ∀ (d : Circle) (v : Model 2),
      normalRotation c (normalRotation d v) =
        normalRotation d (normalRotation c v) ∧
      normalRotation c⁻¹ (normalRotation d v) =
        normalRotation d (normalRotation c⁻¹ v) := by
  constructor
  · intro v
    refine ⟨?_, ?_, normalRotation_norm c v, normalRotation_norm c⁻¹ v⟩
    · rw [← normalRotation_mul, inv_mul_cancel, normalRotation_one]
    · rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]
  · intro d v
    constructor
    · rw [← normalRotation_mul, mul_comm c d, normalRotation_mul]
    · rw [← normalRotation_mul, mul_comm c⁻¹ d, normalRotation_mul]

/-- Carry the base coordinate along unchanged.  Both product maps
preserve every open normal disk, with no restriction on the radius.
Inverse identities hold globally because they involve only h and its
inverse, whereas differentiability is local on the chosen base set. -/
private theorem productTransitions
    (V : Set (Model 2)) (h : Model 2 → Circle)
    (hf : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
      (V ×ˢ (univ : Set (Model 2))))
    (hi : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
      (V ×ˢ (univ : Set (Model 2)))) :
    ∃ F G : Model 2 × Model 2 → Model 2 × Model 2,
      (∀ p, F p = (p.1, normalRotation (h p.1) p.2)) ∧
      (∀ p, G p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
      LeftInverse G F ∧ RightInverse G F ∧
      ∀ r : ℝ,
        MapsTo F (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
        MapsTo G (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
        ContDiffOn ℝ ∞ F (V ×ˢ Metric.ball 0 r) ∧
        ContDiffOn ℝ ∞ G (V ×ˢ Metric.ball 0 r) := by
  let F : Model 2 × Model 2 → Model 2 × Model 2 :=
    fun p => (p.1, normalRotation (h p.1) p.2)
  let G : Model 2 × Model 2 → Model 2 × Model 2 :=
    fun p => (p.1, normalRotation (h p.1)⁻¹ p.2)
  have hGF : LeftInverse G F := by
    intro p
    exact Prod.ext rfl ((inverseAndCommutation (h p.1)).1 p.2).1
  have hFG : RightInverse G F := by
    intro p
    exact Prod.ext rfl ((inverseAndCommutation (h p.1)).1 p.2).2.1
  have hF : ContDiffOn ℝ ∞ F (V ×ˢ (univ : Set (Model 2))) :=
    contDiff_fst.contDiffOn.prodMk hf
  have hG : ContDiffOn ℝ ∞ G (V ×ˢ (univ : Set (Model 2))) :=
    contDiff_fst.contDiffOn.prodMk hi
  refine ⟨F, G, fun _ => rfl, fun _ => rfl, hGF, hFG, ?_⟩
  intro r
  have hdisk (c : Circle) (v : Model 2) (hv : v ∈ Metric.ball (0 : Model 2) r) :
      normalRotation c v ∈ Metric.ball (0 : Model 2) r := by
    rw [Metric.mem_ball, dist_zero_right, normalRotation_norm]
    rwa [Metric.mem_ball, dist_zero_right] at hv
  have hsub : V ×ˢ Metric.ball (0 : Model 2) r ⊆ V ×ˢ (univ : Set (Model 2)) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  refine ⟨?_, ?_, hF.mono hsub, hG.mono hsub⟩
  · intro p hp
    exact ⟨hp.1, hdisk (h p.1) p.2 hp.2⟩
  · intro p hp
    exact ⟨hp.1, hdisk (h p.1)⁻¹ p.2 hp.2⟩

/-- Build the transition on the entire open cylinder.  Its base is
unchanged, so composing with a subsequent base chart change requires
no choice of a new branch.  The last implication lets a common physical
chart identity be pulled back in either direction. -/
private theorem openTransition
    (ν : ℕ) (V : Set (Model 2)) (hV : IsOpen V)
    (x : Model 2) (hx : x ∈ V) (z w : Model 2)
    (g h : Model 2 → Circle) (hw : w = normalRotation (h x) z)
    (hcov : ∀ y ∈ V, ∀ v : Model 2,
      coverMap ν (normalRotation (h y) v) =
        normalRotation (g y) (coverMap ν v) ∧
      coverMap ν (normalRotation (h y)⁻¹ v) =
        normalRotation (g y)⁻¹ (coverMap ν v))
    (F G : Model 2 × Model 2 → Model 2 × Model 2)
    (hF : ∀ p, F p = (p.1, normalRotation (h p.1) p.2))
    (hG : ∀ p, G p = (p.1, normalRotation (h p.1)⁻¹ p.2))
    (hl : LeftInverse G F) (hr : RightInverse G F)
    (hf : ContDiffOn ℝ ∞ F (V ×ˢ (univ : Set (Model 2))))
    (hi : ContDiffOn ℝ ∞ G (V ×ˢ (univ : Set (Model 2)))) :
    ∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
      e.source = V ×ˢ (univ : Set (Model 2)) ∧
      e.target = V ×ˢ (univ : Set (Model 2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = (p.1, normalRotation (h p.1) p.2)) ∧
      (∀ p, e.symm p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
      (x, z) ∈ e.source ∧ (x, w) ∈ e.target ∧
      e (x, z) = (x, w) ∧ e.symm (x, w) = (x, z) ∧
      (∀ y ∈ V, e (y, 0) = (y, 0) ∧ e.symm (y, 0) = (y, 0)) ∧
      (∀ p ∈ e.source,
        ((e p).1, coverMap ν (e p).2) =
          (p.1, normalRotation (g p.1) (coverMap ν p.2))) ∧
      (∀ p ∈ e.target,
        ((e.symm p).1, coverMap ν (e.symm p).2) =
          (p.1, normalRotation (g p.1)⁻¹ (coverMap ν p.2))) ∧
      ∀ A B : Model 2 × Model 2 → Model 4,
        (∀ y ∈ V, ∀ u : Model 2, B (y, normalRotation (g y) u) = A (y, u)) →
        (∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
          A (p.1, coverMap ν p.2)) ∧
        (∀ p ∈ e.target, A ((e.symm p).1, coverMap ν (e.symm p).2) =
          B (p.1, coverMap ν p.2)) := by
  let D := V ×ˢ (univ : Set (Model 2))
  have hd : IsOpen D := hV.prod isOpen_univ
  have hFD : MapsTo F D D := by
    intro p hp
    rw [hF]
    exact ⟨hp.1, mem_univ _⟩
  have hGD : MapsTo G D D := by
    intro p hp
    rw [hG]
    exact ⟨hp.1, mem_univ _⟩
  let e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2) :=
    { toPartialEquiv := {
        toFun := F
        invFun := G
        source := D
        target := D
        map_source' := hFD
        map_target' := hGD
        left_inv' := fun p _ => hl p
        right_inv' := fun p _ => hr p }
      open_source := hd
      open_target := hd
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hi.continuousOn }
  have hxz : (x, z) ∈ e.source := ⟨hx, mem_univ _⟩
  have hmatch : e (x, z) = (x, w) := by
    change F (x, z) = (x, w)
    rw [hF, hw]
  have hmatch' : e.symm (x, w) = (x, z) := by
    rw [← hmatch, e.left_inv hxz]
  have hforward : ∀ p ∈ e.source,
      ((e p).1, coverMap ν (e p).2) =
        (p.1, normalRotation (g p.1) (coverMap ν p.2)) := by
    intro p hp
    change ((F p).1, coverMap ν (F p).2) = _
    rw [hF]
    exact Prod.ext rfl (hcov p.1 hp.1 p.2).1
  have hbackward : ∀ p ∈ e.target,
      ((e.symm p).1, coverMap ν (e.symm p).2) =
        (p.1, normalRotation (g p.1)⁻¹ (coverMap ν p.2)) := by
    intro p hp
    change ((G p).1, coverMap ν (G p).2) = _
    rw [hG]
    exact Prod.ext rfl (hcov p.1 hp.1 p.2).2
  refine ⟨e, rfl, rfl, hf, hi, hF, hG, hxz, ⟨hx, mem_univ _⟩,
    hmatch, hmatch', ?_, hforward, hbackward, ?_⟩
  · intro y _hy
    change F (y, 0) = (y, 0) ∧ G (y, 0) = (y, 0)
    simp [hF, hG]
  · intro A B hab
    have hphysical : ∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
        A (p.1, coverMap ν p.2) := by
      intro p hp
      rw [hforward p hp]
      exact hab p.1 hp.1 (coverMap ν p.2)
    refine ⟨hphysical, ?_⟩
    intro p hp
    have hpoint := hphysical (e.symm p) (e.map_target hp)
    rw [e.right_inv hp] at hpoint
    exact hpoint.symm

/-- Match the two specified lifts in the actual normal charts, including
the case in which both lie over the axis.  The rotation family is smooth
on the whole product, while its phase law is stated off the axis. -/
theorem matchingNormalLiftsGiveSmoothChartTransitions :
∀ (ν : ℕ), 0 < ν →
    ∀ (U : Set (Model 2)), IsOpen U →
    ∀ (x : Model 2), x ∈ U →
    ∀ (g : Model 2 → Circle),
    ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U →
    ∀ (z w : Model 2),
    coverMap ν w = normalRotation (g x) (coverMap ν z) →
    ∃ (V : Set (Model 2)) (h : Model 2 → Circle),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      w = normalRotation (h x) z ∧
      z = normalRotation (h x)⁻¹ w ∧
      ‖w‖ = ‖z‖ ∧ (w = 0 ↔ z = 0) ∧
      (z ≠ 0 → h x = normalPhase w / normalPhase z ∧
        ∀ d : Circle, w = normalRotation d z → d = h x) ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        coverMap ν (normalRotation (h y) v) =
          normalRotation (g y) (coverMap ν v) ∧
        coverMap ν (normalRotation (h y)⁻¹ v) =
          normalRotation (g y)⁻¹ (coverMap ν v)) ∧
      (∀ y ∈ V, ∀ v : Model 2, v ≠ 0 →
        normalRotation (h y) v ≠ 0 ∧ normalRotation (h y)⁻¹ v ≠ 0 ∧
        normalPhase (normalRotation (h y) v) = h y * normalPhase v ∧
        normalPhase (normalRotation (h y)⁻¹ v) = (h y)⁻¹ * normalPhase v) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        normalRotation (h y)⁻¹ (normalRotation (h y) v) = v ∧
        normalRotation (h y) (normalRotation (h y)⁻¹ v) = v ∧
        ‖normalRotation (h y) v‖ = ‖v‖ ∧
        ‖normalRotation (h y)⁻¹ v‖ = ‖v‖) ∧
      (∀ y ∈ V, ∀ (d : Circle) (v : Model 2),
        normalRotation (h y) (normalRotation d v) =
          normalRotation d (normalRotation (h y) v) ∧
        normalRotation (h y)⁻¹ (normalRotation d v) =
          normalRotation d (normalRotation (h y)⁻¹ v)) ∧
      (∀ ell : ℕ,
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
        ∀ y ∈ V,
          (deckGauge ell (h y) : Matrix2) =
            !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
          (deckGauge ell ((h y)⁻¹) : Matrix2) =
            !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
          deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
          (∀ d : Circle, deckGauge ell (h y * d) =
            deckGauge ell (h y) * deckGauge ell d) ∧
          ∀ v : Model 2, v ≠ 0 →
            killingGauge ell (normalRotation (h y) v) =
              deckGauge ell (h y) * killingGauge ell v ∧
            killingGauge ell (normalRotation (h y)⁻¹ v) =
              deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
            (deckGauge ell (h y) : Matrix2) 0 0 *
                ((normalPhase v : ℂ) ^ ell)⁻¹ =
              ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
            (deckGauge ell (h y) : Matrix2) 1 1 *
                (normalPhase v : ℂ) ^ ell =
              (normalPhase (normalRotation (h y) v) : ℂ) ^ ell) ∧
      (∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
        e.source = V ×ˢ (univ : Set (Model 2)) ∧
        e.target = V ×ˢ (univ : Set (Model 2)) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        (∀ p, e p = (p.1, normalRotation (h p.1) p.2)) ∧
        (∀ p, e.symm p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
        (x, z) ∈ e.source ∧ (x, w) ∈ e.target ∧
        e (x, z) = (x, w) ∧ e.symm (x, w) = (x, z) ∧
        (∀ y ∈ V, e (y, 0) = (y, 0) ∧ e.symm (y, 0) = (y, 0)) ∧
        (∀ p ∈ e.source,
          ((e p).1, coverMap ν (e p).2) =
            (p.1, normalRotation (g p.1) (coverMap ν p.2))) ∧
        (∀ p ∈ e.target,
          ((e.symm p).1, coverMap ν (e.symm p).2) =
            (p.1, normalRotation (g p.1)⁻¹ (coverMap ν p.2))) ∧
        ∀ A B : Model 2 × Model 2 → Model 4,
          (∀ y ∈ V, ∀ u : Model 2, B (y, normalRotation (g y) u) = A (y, u)) →
          (∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
            A (p.1, coverMap ν p.2)) ∧
          (∀ p ∈ e.target, A ((e.symm p).1, coverMap ν (e.symm p).2) =
            B (p.1, coverMap ν p.2))) ∧
      ∃ F G : Model 2 × Model 2 → Model 2 × Model 2,
        (∀ p, F p = (p.1, normalRotation (h p.1) p.2)) ∧
        (∀ p, G p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
        LeftInverse G F ∧ RightInverse G F ∧
        ∀ r : ℝ,
          MapsTo F (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
          MapsTo G (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
          ContDiffOn ℝ ∞ F (V ×ˢ Metric.ball 0 r) ∧
          ContDiffOn ℝ ∞ G (V ×ˢ Metric.ball 0 r) := by
  intro ν hν U hU x hx g hg z w hwz
  obtain ⟨hn, hzero, c, hc, hw⟩ := selectInitialRotation ν hν (g x) z w hwz
  obtain ⟨V, h, hV, hxV, hVU, hhx, hp, hpi, hh, hhi, hf, hi, hcov, hgauge, _ha⟩ :=
    prescribedRootLiftsTheSmoothNormalRotation ν hν U hU x hx g hg c hc
  have hforward : w = normalRotation (h x) z := by
    rw [hhx]
    exact hw
  have hbackward : z = normalRotation (h x)⁻¹ w := by
    rw [hforward]
    exact ((inverseAndCommutation (h x)).1 z).1.symm
  obtain ⟨F, G, hF, hG, hl, hr, hdisks⟩ := productTransitions V h hf hi
  have hFs : ContDiffOn ℝ ∞ F (V ×ˢ (univ : Set (Model 2))) :=
    (contDiff_fst.contDiffOn.prodMk hf).congr fun p _ => hF p
  have hGs : ContDiffOn ℝ ∞ G (V ×ˢ (univ : Set (Model 2))) :=
    (contDiff_fst.contDiffOn.prodMk hi).congr fun p _ => hG p
  have he := openTransition ν V hV x hxV z w g h hforward hcov
    F G hF hG hl hr hFs hGs
  refine ⟨V, h, hV, hxV, hVU, hforward, hbackward, hn, hzero,
    determinedOffAxis z w (h x) hforward, hp, hpi, hh, hhi, hf, hi,
    hcov, ?_, ?_, ?_, hgauge, he, F, G, hF, hG, hl, hr, hdisks⟩
  · intro y _hy v hv
    exact ⟨normalRotation_ne_zero (h y) hv,
      normalRotation_ne_zero (h y)⁻¹ hv,
      normalPhase_rotation (h y) hv,
      normalPhase_rotation (h y)⁻¹ hv⟩
  · intro y _hy
    exact (inverseAndCommutation (h y)).1
  · intro y _hy
    exact (inverseAndCommutation (h y)).2

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν →
    ∀ (U : Set (Model 2)), IsOpen U →
    ∀ (x : Model 2), x ∈ U →
    ∀ (g : Model 2 → Circle),
    ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) U →
    ∀ (z w : Model 2),
    coverMap ν w = normalRotation (g x) (coverMap ν z) →
    ∃ (V : Set (Model 2)) (h : Model 2 → Circle),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      w = normalRotation (h x) z ∧
      z = normalRotation (h x)⁻¹ w ∧
      ‖w‖ = ‖z‖ ∧ (w = 0 ↔ z = 0) ∧
      (z ≠ 0 → h x = normalPhase w / normalPhase z ∧
        ∀ d : Circle, w = normalRotation d z → d = h x) ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        coverMap ν (normalRotation (h y) v) =
          normalRotation (g y) (coverMap ν v) ∧
        coverMap ν (normalRotation (h y)⁻¹ v) =
          normalRotation (g y)⁻¹ (coverMap ν v)) ∧
      (∀ y ∈ V, ∀ v : Model 2, v ≠ 0 →
        normalRotation (h y) v ≠ 0 ∧ normalRotation (h y)⁻¹ v ≠ 0 ∧
        normalPhase (normalRotation (h y) v) = h y * normalPhase v ∧
        normalPhase (normalRotation (h y)⁻¹ v) = (h y)⁻¹ * normalPhase v) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        normalRotation (h y)⁻¹ (normalRotation (h y) v) = v ∧
        normalRotation (h y) (normalRotation (h y)⁻¹ v) = v ∧
        ‖normalRotation (h y) v‖ = ‖v‖ ∧
        ‖normalRotation (h y)⁻¹ v‖ = ‖v‖) ∧
      (∀ y ∈ V, ∀ (d : Circle) (v : Model 2),
        normalRotation (h y) (normalRotation d v) =
          normalRotation d (normalRotation (h y) v) ∧
        normalRotation (h y)⁻¹ (normalRotation d v) =
          normalRotation d (normalRotation (h y)⁻¹ v)) ∧
      (∀ ell : ℕ,
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
        ∀ y ∈ V,
          (deckGauge ell (h y) : Matrix2) =
            !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
          (deckGauge ell ((h y)⁻¹) : Matrix2) =
            !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
          deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
          (∀ d : Circle, deckGauge ell (h y * d) =
            deckGauge ell (h y) * deckGauge ell d) ∧
          ∀ v : Model 2, v ≠ 0 →
            killingGauge ell (normalRotation (h y) v) =
              deckGauge ell (h y) * killingGauge ell v ∧
            killingGauge ell (normalRotation (h y)⁻¹ v) =
              deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
            (deckGauge ell (h y) : Matrix2) 0 0 *
                ((normalPhase v : ℂ) ^ ell)⁻¹ =
              ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
            (deckGauge ell (h y) : Matrix2) 1 1 *
                (normalPhase v : ℂ) ^ ell =
              (normalPhase (normalRotation (h y) v) : ℂ) ^ ell) ∧
      (∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
        e.source = V ×ˢ (univ : Set (Model 2)) ∧
        e.target = V ×ˢ (univ : Set (Model 2)) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        (∀ p, e p = (p.1, normalRotation (h p.1) p.2)) ∧
        (∀ p, e.symm p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
        (x, z) ∈ e.source ∧ (x, w) ∈ e.target ∧
        e (x, z) = (x, w) ∧ e.symm (x, w) = (x, z) ∧
        (∀ y ∈ V, e (y, 0) = (y, 0) ∧ e.symm (y, 0) = (y, 0)) ∧
        (∀ p ∈ e.source,
          ((e p).1, coverMap ν (e p).2) =
            (p.1, normalRotation (g p.1) (coverMap ν p.2))) ∧
        (∀ p ∈ e.target,
          ((e.symm p).1, coverMap ν (e.symm p).2) =
            (p.1, normalRotation (g p.1)⁻¹ (coverMap ν p.2))) ∧
        ∀ A B : Model 2 × Model 2 → Model 4,
          (∀ y ∈ V, ∀ u : Model 2, B (y, normalRotation (g y) u) = A (y, u)) →
          (∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
            A (p.1, coverMap ν p.2)) ∧
          (∀ p ∈ e.target, A ((e.symm p).1, coverMap ν (e.symm p).2) =
            B (p.1, coverMap ν p.2))) ∧
      ∃ F G : Model 2 × Model 2 → Model 2 × Model 2,
        (∀ p, F p = (p.1, normalRotation (h p.1) p.2)) ∧
        (∀ p, G p = (p.1, normalRotation (h p.1)⁻¹ p.2)) ∧
        LeftInverse G F ∧ RightInverse G F ∧
        ∀ r : ℝ,
          MapsTo F (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
          MapsTo G (V ×ˢ Metric.ball 0 r) (V ×ˢ Metric.ball 0 r) ∧
          ContDiffOn ℝ ∞ F (V ×ˢ Metric.ball 0 r) ∧
          ContDiffOn ℝ ∞ G (V ×ˢ Metric.ball 0 r) := matchingNormalLiftsGiveSmoothChartTransitions

end KnotHolonomy.ProofExecution20261113.OriginalMatchingNormalLiftsGiveSmoothChartTransitions
