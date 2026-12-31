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
import Pro002V004.EndHigherSplit20261204V001.Part12

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit13

noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndFixedOuterPlateau
universe u

/-- The auxiliary plateau needed to measure the finite-window time
pullback is an actual product of five original end plateaus.  It is one
on the whole fixed outer window and supported strictly in the same end. -/
theorem same_fixed_outer_window_has_an_actual_smooth_end_plateau
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Time := ↥Completion.PositiveTime
    ∀ side : Bool,
    let E := ASDGeometry.openEndMap (d := disk) side
    let region := E '' {z : ImmersedCobordism.UnitS3 × Time | 1 < z.2.val}
    ∀ O : Set (Completion.Ambient disk),
      O ⊆ E '' {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Ioo (9/4) (25/4)} →
    ∃ psi : Completion.Ambient disk → ℝ,
      Continuous psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ region ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => psi q.val) ∧
      ∀ q ∈ O, psi q = 1 := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro Time side E region O hO
  have endHigherPacketP13L078 :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  run_tac do
    let names : Array Lean.Name := #[`_hBands, `chi, `hChi, `_hLift]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `endHigherPacketP13L078).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"endhigher_tail_P13L078_{i}"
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
  let psi := fun q : Completion.Ambient disk => 1-∏ i : Fin 5, (1-chi side i.val q)
  let Q := ⋃ i : Fin 5, tsupport (chi side i.val)
  have hQ : IsCompact Q := isCompact_iUnion (fun i : Fin 5 => (hChi side i.val).2.1)
  have hQRegion : Q ⊆ region := by
    intro q hq
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
    obtain ⟨z,hz,rfl⟩ := (hChi side i.val).2.2.1 hi
    refine ⟨z,?_,rfl⟩
    change 5/4+(i.val:ℝ) < z.2.val ∧ z.2.val < 13/4+(i.val:ℝ) at hz
    change 1 < z.2.val
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hPsiZero : ∀ q ∉ Q, psi q = 0 := by
    intro q hq
    have hZero (i : Fin 5) : chi side i.val q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hq (Set.mem_iUnion.mpr ⟨i,h⟩))
    have hProd : (∏ i : Fin 5, (1-chi side i.val q)) = 1 :=
      Finset.prod_eq_one (fun i _ => by rw [hZero i,sub_zero])
    change 1-(∏ i : Fin 5, (1-chi side i.val q)) = 0
    rw [hProd,sub_self]
  have hSupport : tsupport psi ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro q hq
    by_contra h
    exact hq (hPsiZero q h)
  have hProductContinuous (t : Finset (Fin 5)) :
      Continuous (fun q : Completion.Ambient disk => ∏ i ∈ t, (1-chi side i.val q)) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (continuous_const : Continuous (fun _ : Completion.Ambient disk => (1 : ℝ)))
    | @insert i t hi ih =>
      simpa only [Finset.prod_insert hi, Pi.mul_def, Pi.sub_apply] using (continuous_const.sub (hChi side i.val).1).mul ih
  have hProductSmooth (t : Finset (Fin 5)) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ∏ i ∈ t, (1-chi side i.val q.val)) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (1 : ℝ)))
    | @insert i t hi ih =>
      simpa only [Finset.prod_insert hi, Pi.mul_def] using
        (contMDiff_const.sub (hChi side i.val).2.2.2.2.2.2).mul ih
  refine ⟨psi,continuous_const.sub (hProductContinuous Finset.univ),
    hQ.of_isClosed_subset (isClosed_tsupport psi) hSupport,hSupport.trans hQRegion,
    contMDiff_const.sub (hProductSmooth Finset.univ),?_⟩
  intro q hq
  obtain ⟨z,hz,rfl⟩ := hO hq
  have hMember : ∃ i : Fin 5,
      z.2.val ∈ Icc (3/2+(i.val:ℝ)) (3+i.val) := by
    by_cases h3 : z.2.val ≤ 3
    · refine ⟨0,?_⟩
      change 3/2+((0 : ℕ) : ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+((0 : ℕ) : ℝ)
      simp only [Nat.cast_zero]
      constructor <;> linarith [hz.1,hz.2]
    · by_cases h4 : z.2.val ≤ 4
      · refine ⟨1,?_⟩
        change 3/2+((1 : ℕ) : ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+((1 : ℕ) : ℝ)
        simp only [Nat.cast_one]
        constructor <;> linarith
      · by_cases h5 : z.2.val ≤ 5
        · refine ⟨2,?_⟩
          change 3/2+(2:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(2:ℝ)
          constructor <;> linarith
        · by_cases h6 : z.2.val ≤ 6
          · refine ⟨3,?_⟩
            change 3/2+(3:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(3:ℝ)
            constructor <;> linarith
          · refine ⟨4,?_⟩
            change 3/2+(4:ℝ) ≤ z.2.val ∧ z.2.val ≤ 3+(4:ℝ)
            constructor <;> linarith [hz.2]
  obtain ⟨i,hi⟩ := hMember
  have hOne : chi side i.val (E z) = 1 :=
    (hChi side i.val).2.2.2.2.1 (E z) ⟨z,hi,rfl⟩
  have hProd : (∏ j : Fin 5, (1-chi side j.val (E z))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hOne,sub_self])
  change 1-(∏ j : Fin 5, (1-chi side j.val (E z))) = 1
  rw [hProd,sub_zero]

/-- Literal end profiles identify the original translated plateau with
its fixed strip-2 profile.  The actual time map is used with its exact
shift, so the identity holds for the supplied plateau family itself. -/
theorem same_actual_time_shift_reads_the_original_plateau_at_fixed_strip_two
    {K : Representative} {disk : ImmersedDisk K}
    (side : Bool) (chi : ℕ → Completion.Ambient disk → ℝ) (profile : ℝ → ℝ)
    (hRead : ∀ (m : ℕ) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime),
      chi m (ASDGeometry.openEndMap (d := disk) side z) = profile (z.2.val-(m:ℝ)))
    (n : ℕ) (hShift : 0 ≤ (n:ℝ)-2)
    (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) :
    chi n (ASDGeometry.openEndMap (d := disk) side
      (originalCylinderTimeShift ((n:ℝ)-2) hShift z)) =
      chi 2 (ASDGeometry.openEndMap (d := disk) side z) := by
  rw [hRead,hRead]
  change profile (z.2.val+((n:ℝ)-2)-(n:ℝ)) = profile (z.2.val-2)
  congr 1
  ring

#print axioms same_fixed_outer_window_has_an_actual_smooth_end_plateau
#print axioms same_actual_time_shift_reads_the_original_plateau_at_fixed_strip_two

end Pro002V004.OriginalEndFixedOuterPlateau
end
end EndHigherProofUnit13
