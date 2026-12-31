import KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

open OriginalTheSameHeightTailBoundsEveryUncutTimeBand

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallFullCurvatureTailsGiveEveryActualClassifiedTime

universe u

/-- One positive budget works for both signs. It applies to the doubled
tail because the slice estimate sums the costs of both ends. -/
private theorem common_budget
    (δ : ℝ) (ε : Bool → ℝ) (hδ : 0 < δ) (hε : ∀ e, 0 < ε e) :
    ∃ η : ℝ, 0 < η ∧
      ∀ L : ℝ, L < η → 2 * L < δ ∧ ∀ e, 2 * L < (ε e)^2 := by
  let b := min δ (min ((ε false)^2) ((ε true)^2))
  have hb : 0 < b :=
    lt_min hδ (lt_min (pow_pos (hε false) 2) (pow_pos (hε true) 2))
  have hbδ : b ≤ δ := min_le_left _ _
  have hbε (e : Bool) : b ≤ (ε e)^2 := by
    have h : b ≤ min ((ε false)^2) ((ε true)^2) := min_le_right _ _
    cases e
    · exact h.trans (min_le_left _ _)
    · exact h.trans (min_le_right _ _)
  refine ⟨b / 2, half_pos hb, ?_⟩
  intro L hL
  have h : 2 * L < b := by linarith only [hL]
  exact ⟨h.trans_le hbδ, fun e => h.trans_le (hbε e)⟩

/-- The actual full square is twice the real energy density. This equality
uses the restricted measure even if the set is supplied as an image. -/
private theorem full_square
    {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (T : Set X)
    (hd : Integrable (fun q => ‖f q‖^2 / (2 : ℝ)) μ) :
    (∫⁻ q in T, (ENNReal.ofReal ‖f q‖) ^ (2 : ℕ) ∂μ) =
      ENNReal.ofReal (2 * (∫ q in T, ‖f q‖^2 / (2 : ℝ) ∂μ)) := by
  let d := fun q => ‖f q‖^2 / (2 : ℝ)
  let g := fun q => (2 : ℝ) * d q
  have he (q : X) : g q = ‖f q‖^2 := by
    dsimp only [g, d]
    ring
  have hi : Integrable g (μ.restrict T) :=
    (hd.const_mul (2 : ℝ)).restrict
  have hn : 0 ≤ᵐ[μ.restrict T] g := by
    refine Eventually.of_forall fun q => ?_
    change 0 ≤ g q
    rw [he q]
    exact sq_nonneg _
  calc
    (∫⁻ q in T, (ENNReal.ofReal ‖f q‖) ^ (2 : ℕ) ∂μ) =
        ∫⁻ q in T, ENNReal.ofReal (g q) ∂μ := by
      apply lintegral_congr
      intro q
      rw [he q, ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ENNReal.ofReal (∫ q in T, g q ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = ENNReal.ofReal (2 * (∫ q in T, d q ∂μ)) :=
      congrArg ENNReal.ofReal (integral_const_mul (2 : ℝ) d)

/-- Specializing the input from the time-selection theorem at zero
removes the whole spatial correction, including its integral. -/
private theorem zero_weight
    {K : Representative} {ν : ℕ}
    (ρ : ∀ e : Bool, ℝ × EndBase K e → ℝ)
    (β : ∀ e : Bool, ℝ × EndBase K e → Triples)
    (Good : ∀ e : Bool, ∀ t : ℝ, 1 < t → Lp Triples 2 (endBaseVolume K ν e) → Prop)
    (select : ∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
      let D := fun e (z : ℝ) =>
        ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
      ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
        ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
          ∫ z in Ioc s (s+1), D false z + D true z)
    (s : ℝ) (hs : 1 ≤ s) :
    let D := fun e (z : ℝ) => ∫ y, ρ e (z,y) ∂endBaseVolume K ν e
    ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
      ‖U‖^2 ≤ ∫ z in Ioc s (s+1), D false z + D true z := by
  simpa only [zero_mul, add_zero] using select 0 s le_rfl hs

/-- All witnesses are chosen after fixing one band and one common time.
Their original local bound is kept alongside the uniform smallness test. -/
private theorem classify_band
    {K : Representative} {ν : ℕ}
    (Good Classified : ∀ e : Bool, ∀ t : ℝ, 1 < t →
      Lp Triples 2 (endBaseVolume K ν e) → Prop)
    (ε : Bool → ℝ) (hε : ∀ e, 0 < ε e)
    (classify : ∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U)
    (s B δ L : ℝ) (hB : B ≤ 2 * L) (hδ : 2 * L < δ)
    (hsmall : ∀ e, 2 * L < (ε e)^2)
    (h : ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U,
      Good e t ht U ∧ ‖U‖^2 ≤ B) :
    ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
      ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
        ∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
          ‖U e‖^2 ≤ B ∧ ‖U e‖^2 ≤ δ := by
  obtain ⟨t, htB, ht, hboth⟩ := h
  choose U hU using hboth
  refine ⟨t, htB, ht, U, ?_⟩
  intro e
  obtain ⟨hg, hloc⟩ := hU e
  have hL := hloc.trans hB
  have he : ‖U e‖^2 < (ε e)^2 := hL.trans_lt (hsmall e)
  have hnorm : ‖U e‖ < ε e := by
    by_contra! hge
    exact he.not_ge (pow_le_pow_left₀ (hε e).le hge 2)
  exact ⟨hg, hnorm, classify e t ht (U e) hg hnorm, hloc, hL.trans hδ.le⟩

/-- One threshold, independent of the cut, of the curvature, and of all
later unit bands. The selector with the original spatial correction can
be used by taking its zero-weight row. -/
theorem small_full_curvature_tails_give_every_actual_classified_time :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ c' : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c' e)) → c' = c) ∧
    ∀ (δ : ℝ) (ε : Bool → ℝ), 0 < δ → (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧
        ∀ F : ASDClosedGraph.TwoForm S.bundle,
        let d := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
        Integrable d S.measure →
        ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        L < η →
        let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
          {x | r ≤ x.2.val}
        let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
        let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
        let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
        (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
          ∂S.measure) ≤ ENNReal.ofReal δ ∧
        (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < δ) ∧
        ∀ Good Classified : ∀ e : Bool, ∀ t : ℝ, 1 < t →
          Lp Triples 2 (endBaseVolume K ν e) → Prop,
          (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
          let sample := fun s : ℝ =>
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U,
              Good e t ht U ∧ ‖U‖^2 ≤ cost s
          ((∀ β : ∀ e : Bool, ℝ × EndBase K e → Triples,
            (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
              let Dw := fun e (z : ℝ) =>
                ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
              ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
                  ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
            ∀ s ≥ r, sample s) ∧
          ((∀ s ≥ r, sample s) → ∀ s ≥ r,
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
              ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                ∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                  ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ δ)) := by
  intro K disk ν omega S c hc
  letI : MeasurableSpace (NativeP S) := borel _
  obtain ⟨hunique, _, _, htransport⟩ :=
    the_same_height_tail_bounds_every_uncut_time_band S c hc
  refine ⟨hunique, ?_⟩
  intro δ ε hδ hε
  obtain ⟨η, hη, hbudget⟩ := common_budget δ ε hδ hε
  refine ⟨η, hη, ?_⟩
  intro F d hd r hr H L hL T ρ D cost
  have hn (q : NativeP S) : 0 ≤ d q :=
    div_nonneg (sq_nonneg _) (by norm_num)
  obtain ⟨hT, hbands⟩ := (htransport d hn hd).2 r hr
  obtain ⟨hsmall, hboth⟩ := hbudget L hL
  have hcost (s : ℝ) (hs : r ≤ s) :
      0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < δ := by
    obtain ⟨_, hlow, hhigh⟩ := hbands s hs
    exact ⟨hlow, hhigh, hhigh.trans_lt hsmall⟩
  refine ⟨?_, hcost, ?_⟩
  · rw [full_square S.measure (readOriginalFullCurvature S F) T hd]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 2)).trans hsmall.le
  intro Good Classified hclass sample
  constructor
  · intro β hselect s hs
    have hs₁ : 1 ≤ s := (show (1 : ℝ) ≤ 2 by norm_num).trans (hr.trans hs)
    exact zero_weight (K := K) (ν := ν) ρ β Good hselect s hs₁
  · intro hsample s hs
    exact classify_band (K := K) (ν := ν) Good Classified ε hε hclass
      s (cost s) δ L (hcost s hs).2.1 hsmall hboth (hsample s hs)


private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ c' : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c' e)) → c' = c) ∧
    ∀ (δ : ℝ) (ε : Bool → ℝ), 0 < δ → (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧
        ∀ F : ASDClosedGraph.TwoForm S.bundle,
        let d := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
        Integrable d S.measure →
        ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        L < η →
        let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
          {x | r ≤ x.2.val}
        let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
        let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
        let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
        (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
          ∂S.measure) ≤ ENNReal.ofReal δ ∧
        (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < δ) ∧
        ∀ Good Classified : ∀ e : Bool, ∀ t : ℝ, 1 < t →
          Lp Triples 2 (endBaseVolume K ν e) → Prop,
          (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
          let sample := fun s : ℝ =>
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U,
              Good e t ht U ∧ ‖U‖^2 ≤ cost s
          ((∀ β : ∀ e : Bool, ℝ × EndBase K e → Triples,
            (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
              let Dw := fun e (z : ℝ) =>
                ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
              ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
                  ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
            ∀ s ≥ r, sample s) ∧
          ((∀ s ≥ r, sample s) → ∀ s ≥ r,
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
              ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                ∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                  ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ δ)) := small_full_curvature_tails_give_every_actual_classified_time.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmallFullCurvatureTailsGiveEveryActualClassifiedTime
