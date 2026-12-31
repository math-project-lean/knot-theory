import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.BumpFunction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Pro002V004.OriginalCompactLocalReferenceAssembly
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
import Mathlib.Order.Interval.Finset.Nat
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Pro002V004.OriginalEndFiniteOverlapEnergy
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.EndHigherSplit20261204V001.Part11

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit12

noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndFixedNestedPlateaus
universe u

/-- Two nested fixed plateaus are constructed from the original smooth
end profiles.  The inner one is one on strip 2, and the outer one is one
on its whole open neighborhood.  Their axis lifts remain literal and
deck invariant.  The outer neighborhood has fixed time width four. -/
theorem same_original_end_has_fixed_nested_compact_full_axis_plateaus
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Time := ↥Completion.PositiveTime
    let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side
    let A := fun side (n : ℕ) => (E side) ''
      {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Icc (3/2+(n:ℝ)) (3+n)}
    let B := fun side (n : ℕ) => (E side) ''
      {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Ioo (5/4+(n:ℝ)) (13/4+n)}
    let profile := fun t : ℝ =>
      Real.smoothTransition (8*(t-11/8)) * Real.smoothTransition (8*(25/8-t))
    ∀ side : Bool,
    let W := B side 2
    let O := (B side 1 ∪ B side 2) ∪ B side 3
    IsCompact (A side 2) ∧ IsOpen W ∧ IsOpen O ∧ A side 2 ⊆ W ∧ W ⊆ O ∧
    ∃ beta rho : Completion.Ambient disk → ℝ,
      (Continuous beta ∧ HasCompactSupport beta ∧ tsupport beta ⊆ W ∧
        (∀ q, 0 ≤ beta q ∧ beta q ≤ 1) ∧
        (∀ q ∈ A side 2, beta q = 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => beta q.val)) ∧
      (Continuous rho ∧ HasCompactSupport rho ∧ tsupport rho ⊆ O ∧
        (∀ q, 0 ≤ rho q ∧ rho q ≤ 1) ∧
        (∀ q ∈ W, rho q = 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => rho q.val)) ∧
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        (ContDiffOn ℝ ∞ (beta ∘ F) U ∧
          ∀ d : ℤ, EqOn ((beta ∘ F) ∘ ASDAdjoint.deckCoordinates nu d) (beta ∘ F) U) ∧
        (ContDiffOn ℝ ∞ (rho ∘ F) U ∧
          ∀ d : ℤ, EqOn ((rho ∘ F) ∘ ASDAdjoint.deckCoordinates nu d) (rho ∘ F) U)) ∧
      (∀ z : ImmersedCobordism.UnitS3 × Time,
        beta (E side z) = profile (z.2.val-2) ∧
        rho (E side z) = 1-(1-profile (z.2.val-1)) *
          (1-profile (z.2.val-2)) * (1-profile (z.2.val-3))) ∧
      O ⊆ (E side) ''
        {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Ioo (9/4) (25/4)} := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro Time E A B profile side W O
  have endHigherPacketP12L103 :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  run_tac do
    let names : Array Lean.Name := #[`hBands, `chi, `hChi, `hLift]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP12L103).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P12L103_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  let beta := chi side 2
  let rho := fun q : Completion.Ambient disk =>
    1-(1-chi side 1 q)*(1-chi side 2 q)*(1-chi side 3 q)
  let Q := (tsupport (chi side 1) ∪ tsupport (chi side 2)) ∪ tsupport (chi side 3)
  have hQ : IsCompact Q :=
    ((hChi side 1).2.1.union (hChi side 2).2.1).union (hChi side 3).2.1
  have hQO : Q ⊆ O := by
    intro q hq
    rcases hq with (h1 | h2) | h3
    · exact Or.inl (Or.inl ((hChi side 1).2.2.1 h1))
    · exact Or.inl (Or.inr ((hChi side 2).2.2.1 h2))
    · exact Or.inr ((hChi side 3).2.2.1 h3)
  have hRhoZero : ∀ q ∉ Q, rho q = 0 := by
    intro q hq
    have h1 : chi side 1 q = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hq (Or.inl (Or.inl h)))
    have h2 : chi side 2 q = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hq (Or.inl (Or.inr h)))
    have h3 : chi side 3 q = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hq (Or.inr h))
    simp only [rho,h1,h2,h3,sub_zero,mul_one,sub_self]
  have hRhoSupport : tsupport rho ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro q hq
    by_contra h
    exact hq (hRhoZero q h)
  have hRhoContinuous : Continuous rho :=
    continuous_const.sub (((continuous_const.sub (hChi side 1).1).mul
      (continuous_const.sub (hChi side 2).1)).mul (continuous_const.sub (hChi side 3).1))
  have hRhoRange (q : Completion.Ambient disk) : 0 ≤ rho q ∧ rho q ≤ 1 := by
    have h1 := (hChi side 1).2.2.2.1 q
    have h2 := (hChi side 2).2.2.2.1 q
    have h3 := (hChi side 3).2.2.2.1 q
    have h12Nonneg : 0 ≤ (1-chi side 1 q)*(1-chi side 2 q) :=
      mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2)
    have h12Le : (1-chi side 1 q)*(1-chi side 2 q) ≤ 1 := by
      calc
        _ ≤ 1*(1-chi side 2 q) := mul_le_mul_of_nonneg_right
          (by linarith [h1.1]) (sub_nonneg.mpr h2.2)
        _ ≤ 1 := by linarith [h2.1]
    have h123Nonneg : 0 ≤ (1-chi side 1 q)*(1-chi side 2 q)*(1-chi side 3 q) :=
      mul_nonneg h12Nonneg (sub_nonneg.mpr h3.2)
    have h123Le : (1-chi side 1 q)*(1-chi side 2 q)*(1-chi side 3 q) ≤ 1 := by
      calc
        _ ≤ 1*(1-chi side 3 q) := mul_le_mul_of_nonneg_right h12Le (sub_nonneg.mpr h3.2)
        _ ≤ 1 := by linarith [h3.1]
    dsimp only [rho]
    exact ⟨sub_nonneg.mpr h123Le,sub_le_self _ h123Nonneg⟩
  have hRhoOne : ∀ q ∈ W, rho q = 1 := by
    rintro q ⟨z,hz,rfl⟩
    change 5/4+(2:ℝ) < z.2.val ∧ z.2.val < 13/4+(2:ℝ) at hz
    by_cases h4 : z.2.val ≤ 4
    · have hA1 : E side z ∈ A side 1 := by
        refine ⟨z,?_,rfl⟩
        simp only [Nat.cast_one]
        change 3/2+(1:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(1:ℝ)
        constructor <;> linarith
      have hOne := (hChi side 1).2.2.2.2.1 (E side z) hA1
      simp only [rho,hOne,sub_self,zero_mul,sub_zero]
    · by_cases h5 : z.2.val ≤ 5
      · have hA2 : E side z ∈ A side 2 := by
          refine ⟨z,?_,rfl⟩
          change 3/2+(2:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(2:ℝ)
          constructor <;> linarith
        have hOne := (hChi side 2).2.2.2.2.1 (E side z) hA2
        simp only [rho,hOne,sub_self,mul_zero,zero_mul,sub_zero]
      · have hA3 : E side z ∈ A side 3 := by
          refine ⟨z,?_,rfl⟩
          change 3/2+(3:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(3:ℝ)
          constructor <;> linarith
        have hOne := (hChi side 3).2.2.2.2.1 (E side z) hA3
        simp only [rho,hOne,sub_self,mul_zero,sub_zero]
  have hRhoSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => rho q.val) :=
    contMDiff_const.sub (((contMDiff_const.sub (hChi side 1).2.2.2.2.2.2).mul
      (contMDiff_const.sub (hChi side 2).2.2.2.2.2.2)).mul
        (contMDiff_const.sub (hChi side 3).2.2.2.2.2.2))
  refine ⟨(hBands side 2).1,(hBands side 2).2.1,
    ((hBands side 1).2.1.union (hBands side 2).2.1).union (hBands side 3).2.1,
    (hBands side 2).2.2,(fun _ h => Or.inl (Or.inr h)),beta,rho,
    ⟨(hChi side 2).1,(hChi side 2).2.1,(hChi side 2).2.2.1,
      (hChi side 2).2.2.2.1,(hChi side 2).2.2.2.2.1,(hChi side 2).2.2.2.2.2.2⟩,
    ⟨hRhoContinuous,hQ.of_isClosed_subset (isClosed_tsupport rho) hRhoSupport,
      hRhoSupport.trans hQO,hRhoRange,hRhoOne,hRhoSmooth⟩,?_,?_,?_⟩
  · intro s C U F
    refine ⟨hLift s side 2,?_,?_⟩
    · exact contDiffOn_const.sub (((contDiffOn_const.sub (hLift s side 1).1).mul
        (contDiffOn_const.sub (hLift s side 2).1)).mul
          (contDiffOn_const.sub (hLift s side 3).1))
    · intro d z hz
      have h1 := (hLift s side 1).2 d hz
      have h2 := (hLift s side 2).2 d hz
      have h3 := (hLift s side 3).2 d hz
      change 1-(1-chi side 1 (F (ASDAdjoint.deckCoordinates nu d z)))*
          (1-chi side 2 (F (ASDAdjoint.deckCoordinates nu d z)))*
          (1-chi side 3 (F (ASDAdjoint.deckCoordinates nu d z))) =
        1-(1-chi side 1 (F z))*(1-chi side 2 (F z))*(1-chi side 3 (F z))
      change chi side 1 (F (ASDAdjoint.deckCoordinates nu d z)) = chi side 1 (F z) at h1
      change chi side 2 (F (ASDAdjoint.deckCoordinates nu d z)) = chi side 2 (F z) at h2
      change chi side 3 (F (ASDAdjoint.deckCoordinates nu d z)) = chi side 3 (F z) at h3
      rw [h1,h2,h3]
  · intro z
    constructor
    · simpa only [beta,Nat.cast_ofNat] using (hChi side 2).2.2.2.2.2.1 z
    · dsimp only [rho]
      rw [(hChi side 1).2.2.2.2.2.1 z,(hChi side 2).2.2.2.2.2.1 z,
        (hChi side 3).2.2.2.2.2.1 z]
      simp only [profile,Nat.cast_one,Nat.cast_ofNat]
  · intro q hq
    rcases hq with (h1 | h2) | h3
    · obtain ⟨z,hz,rfl⟩ := h1
      refine ⟨z,?_,rfl⟩
      simp only [Nat.cast_one] at hz
      change 5/4+(1:ℝ) < z.2.val ∧ z.2.val < 13/4+(1:ℝ) at hz
      change 9/4 < z.2.val ∧ z.2.val < 25/4
      constructor <;> linarith
    · obtain ⟨z,hz,rfl⟩ := h2
      refine ⟨z,?_,rfl⟩
      change 5/4+(2:ℝ) < z.2.val ∧ z.2.val < 13/4+(2:ℝ) at hz
      change 9/4 < z.2.val ∧ z.2.val < 25/4
      constructor <;> linarith
    · obtain ⟨z,hz,rfl⟩ := h3
      refine ⟨z,?_,rfl⟩
      change 5/4+(3:ℝ) < z.2.val ∧ z.2.val < 13/4+(3:ℝ) at hz
      change 9/4 < z.2.val ∧ z.2.val < 25/4
      constructor <;> linarith

#print axioms same_original_end_has_fixed_nested_compact_full_axis_plateaus

end Pro002V004.OriginalEndFixedNestedPlateaus
end
end EndHigherProofUnit12
