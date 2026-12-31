import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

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

open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand

universe u

section Helpers
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The read fixes even the point of the native complement, hence also the
homeomorphism onto the particular region of that complement. -/
private theorem coordinates
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) :
    (∀ c' : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c' → c' = c) ∧
    (∀ x, actualCompletedHeight disk (c x).val.val = x.2.val) ∧
    (∀ t : ℝ, 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c (endTimeCylinder K e (t,y))).val.val = t) := by
  have hp (x : NativeEndCylinder K e) :
      (c x).val.val = canonicalEndPoint (disk := disk) e x := hc.1 x
  have hheight (x : NativeEndCylinder K e) :
      actualCompletedHeight disk (c x).val.val = x.2.val := by
    rw [hp x]
    exact actualCompletedHeight_openEnd disk e
      (x.1.val, ⟨x.2.val, show (0 : ℝ) < x.2.val from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) x.2.property⟩)
  refine ⟨?_, hheight, ?_⟩
  · intro c' hc'
    apply Homeomorph.ext
    intro x
    exact Subtype.ext (Subtype.ext ((hc'.1 x).trans (hp x).symm))
  · intro t ht y
    rw [hheight]
    simp only [endTimeCylinder, dite_eq_left ht]

/-- On the part of the time axis above one, restricting the time measure
again to B gives ordinary restricted Lebesgue measure. Keeping B arbitrary
also allows comparison of half-open strips with closed outgoing tails. -/
private theorem time_restriction
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (ρ g : ℝ × Y → ℝ) (B : Set ℝ) (hm : MeasurableSet B) (hb : B ⊆ Ioi 1)
    (hρ : Integrable ρ (((volume : Measure ℝ).restrict (Ioi 1)).prod μ))
    (hg : Integrable g (((volume : Measure ℝ).restrict (Ioi 1)).prod μ))
    (hin : ∀ t ∈ B, ∀ y, g (t,y) = ρ (t,y))
    (hout : ∀ t ∈ Ioi (1 : ℝ), t ∉ B → ∀ y, g (t,y) = 0) :
    let D := fun t : ℝ => ∫ y, ρ (t,y) ∂μ
    IntegrableOn D B volume ∧
    (∫ t in B, D t) =
      ∫ x, g x ∂(((volume : Measure ℝ).restrict (Ioi 1)).prod μ) := by
  intro D
  let m := (volume : Measure ℝ).restrict (Ioi 1)
  have hmB : m.restrict B = (volume : Measure ℝ).restrict B :=
    Measure.restrict_restrict_of_subset hb
  have hD : Integrable D m := hρ.integral_prod_left
  have hi : IntegrableOn D B volume := by
    unfold IntegrableOn
    rw [← hmB]
    exact hD.integrableOn
  have hs : (fun t : ℝ => ∫ y, g (t,y) ∂μ) =ᵐ[m] B.indicator D := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB]
      exact integral_congr_ae (Eventually.of_forall (hin t htB))
    · rw [Set.indicator_of_notMem htB]
      calc
        (∫ y, g (t,y) ∂μ) = ∫ _y : Y, (0 : ℝ) ∂μ :=
          integral_congr_ae (Eventually.of_forall (hout t ht htB))
        _ = 0 := integral_zero _ _
  refine ⟨hi, ?_⟩
  rw [integral_prod g hg]
  calc
    (∫ t in B, D t) = ∫ t in B, D t ∂m := by rw [hmB]
    _ = ∫ t, B.indicator D t ∂m := (integral_indicator hm).symm
    _ = ∫ t, (∫ y, g (t,y) ∂μ) ∂m := integral_congr_ae hs.symm

/-- Transport the indicator on the physical body. Its restriction to an
end is determined by the real time, independently of the base variable. -/
private theorem one_side
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (d : NativeP S → ℝ) (hn : ∀ q, 0 ≤ d q) :
    letI : MeasurableSpace (NativeP S) := borel _
    Integrable d S.measure →
    let ρ := fun x : ℝ × EndBase K e => d (c (endTimeCylinder K e x)).val
    let D := fun t : ℝ => ∫ y, ρ (t,y) ∂endBaseVolume K ν e
    Integrable ρ (uncutRealTimeProduct K ν e) ∧
    ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 1 →
      IntegrableOn D B volume ∧
      0 ≤ (∫ t in B, D t) ∧
      (∫ t in B, D t) ≤
        ∫ q in {q : NativeP S | actualCompletedHeight disk q.val ∈ B}, d q ∂S.measure := by
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  intro hd ρ D
  have hρ : Integrable ρ (uncutRealTimeProduct K ν e) :=
    (uncut_signed_curvature_transport S e c hc d hd).1
  refine ⟨hρ, ?_⟩
  intro B hm hb
  let A := {q : NativeP S | actualCompletedHeight disk q.val ∈ B}
  have hA : MeasurableSet A := by
    have hh : Continuous (fun q : NativeP S => actualCompletedHeight disk q.val) :=
      (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    exact hh.measurable hm
  let f := A.indicator d
  have hf : Integrable f S.measure := hd.indicator hA
  have hf₀ : ∀ q, 0 ≤ f q := by
    intro q
    by_cases hq : q ∈ A
    · simpa only [f, Set.indicator_of_mem hq] using hn q
    · simp [f, hq]
  let pt := fun x : ℝ × EndBase K e => (c (endTimeCylinder K e x)).val
  let g := fun x => f (pt x)
  obtain ⟨hg, heq⟩ := uncut_signed_curvature_transport S e c hc f hf
  have hpt (t : ℝ) (ht : 1 < t) (y : EndBase K e) :
      pt (t,y) ∈ A ↔ t ∈ B := by
    change actualCompletedHeight disk (c (endTimeCylinder K e (t,y))).val.val ∈ B ↔ _
    rw [(coordinates S e c hc).2.2 t ht y]
  have hin (t : ℝ) (ht : t ∈ B) (y : EndBase K e) :
      g (t,y) = ρ (t,y) :=
    Set.indicator_of_mem ((hpt t (hb ht) y).mpr ht) d
  have hout (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) (ho : t ∉ B) (y : EndBase K e) :
      g (t,y) = 0 :=
    Set.indicator_of_notMem (mt (hpt t ht y).mp ho) d
  obtain ⟨hi, htime⟩ := time_restriction (endBaseVolume K ν e) ρ g B hm hb hρ hg hin hout
  refine ⟨hi, integral_nonneg (fun t => integral_nonneg (fun y => hn (pt (t,y)))), ?_⟩
  calc
    (∫ t in B, D t) = ∫ x, g x ∂uncutRealTimeProduct K ν e := htime
    _ = ∫ q in nativeEndRegion S.completion e, f q ∂S.measure := heq.symm
    _ ≤ ∫ q, f q ∂S.measure := setIntegral_le_integral hf (Eventually.of_forall hf₀)
    _ = ∫ q in A, d q ∂S.measure := integral_indicator hA


end Helpers

/-- A common physical cut controls every later band, including the
actual image of the outgoing cylinder used for the full-curvature test. -/
theorem the_same_height_tail_bounds_every_uncut_time_band :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ c' : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c' e)) → c' = c) ∧
    (∀ e x, actualCompletedHeight disk (c e x).val.val = x.2.val) ∧
    (∀ e (t : ℝ), 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c e (endTimeCylinder K e (t,y))).val.val = t) ∧
    ∀ d : NativeP S → ℝ, (∀ q, 0 ≤ d q) → Integrable d S.measure →
      let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      (∀ e, Integrable (ρ e) (uncutRealTimeProduct K ν e)) ∧
      ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
          {x | r ≤ x.2.val}
        (∫ q in T, d q ∂S.measure) ≤ L ∧
        ∀ s ≥ r,
          (∀ e, IntegrableOn (D e) (Ioc s (s+1)) volume ∧
            0 ≤ (∫ t in Ioc s (s+1), D e t) ∧
            (∫ t in Ioc s (s+1), D e t) ≤ L) ∧
          0 ≤ (∫ t in Ioc s (s+1), D false t + D true t) ∧
          (∫ t in Ioc s (s+1), D false t + D true t) ≤ 2 * L := by
  intro K disk ν omega S c hc
  letI : MeasurableSpace (NativeP S) := borel _
  have coord (e : Bool) := coordinates S e (c e) (hc e)
  refine ⟨?_, fun e => (coord e).2.1, fun e => (coord e).2.2, ?_⟩
  · intro c' hc'
    funext e
    exact (coord e).1 (c' e) (hc' e)
  intro d hn hd ρ D
  have side (e : Bool) := one_side S e (c e) (hc e) d hn hd
  refine ⟨fun e => (side e).1, ?_⟩
  intro r hr H L T
  have control (A : Set (NativeP S)) (ha : A ⊆ H) :
      (∫ q in A, d q ∂S.measure) ≤ L := by
    exact setIntegral_mono_set (hd.integrableOn (s := H))
      (Eventually.of_forall hn) (Eventually.of_forall fun _ h => ha h)
  have hT : T ⊆ H := by
    rintro q ⟨x,hx,rfl⟩
    change r ≤ actualCompletedHeight disk (c true x).val.val
    rw [(coord true).2.1 x]
    exact hx
  refine ⟨control T hT, ?_⟩
  intro s hs
  let B := Ioc s (s+1)
  have hB : B ⊆ Ioi (1 : ℝ) := by
    intro t ht
    exact lt_trans (show (1 : ℝ) < s by linarith) ht.1
  let A := {q : NativeP S | actualCompletedHeight disk q.val ∈ B}
  have hA : A ⊆ H := by
    intro q hq
    exact hs.trans hq.1.le
  have hside (e : Bool) :
      IntegrableOn (D e) B volume ∧
      0 ≤ (∫ t in B, D e t) ∧ (∫ t in B, D e t) ≤ L := by
    obtain ⟨hi, hlo, hhi⟩ := (side e).2 B measurableSet_Ioc hB
    exact ⟨hi, hlo, hhi.trans (control A hA)⟩
  have hsum :
      (∫ t in B, D false t + D true t) =
        (∫ t in B, D false t) + (∫ t in B, D true t) :=
    integral_add (hside false).1 (hside true).1
  refine ⟨hside, ?_, ?_⟩
  · change 0 ≤ (∫ t in B, D false t + D true t)
    rw [hsum]
    exact add_nonneg (hside false).2.1 (hside true).2.1
  · change (∫ t in B, D false t + D true t) ≤ 2 * L
    rw [hsum, two_mul]
    exact add_le_add (hside false).2.2 (hside true).2.2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ c' : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c' e)) → c' = c) ∧
    (∀ e x, actualCompletedHeight disk (c e x).val.val = x.2.val) ∧
    (∀ e (t : ℝ), 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c e (endTimeCylinder K e (t,y))).val.val = t) ∧
    ∀ d : NativeP S → ℝ, (∀ q, 0 ≤ d q) → Integrable d S.measure →
      let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      (∀ e, Integrable (ρ e) (uncutRealTimeProduct K ν e)) ∧
      ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
          {x | r ≤ x.2.val}
        (∫ q in T, d q ∂S.measure) ≤ L ∧
        ∀ s ≥ r,
          (∀ e, IntegrableOn (D e) (Ioc s (s+1)) volume ∧
            0 ≤ (∫ t in Ioc s (s+1), D e t) ∧
            (∫ t in Ioc s (s+1), D e t) ≤ L) ∧
          0 ≤ (∫ t in Ioc s (s+1), D false t + D true t) ∧
          (∫ t in Ioc s (s+1), D false t + D true t) ≤ 2 * L := the_same_height_tail_bounds_every_uncut_time_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand
