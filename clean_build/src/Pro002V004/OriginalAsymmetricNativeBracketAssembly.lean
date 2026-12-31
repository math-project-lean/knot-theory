import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Lean

/- Exact preserved proof unit: Pro002V004.OriginalGlobalAsymmetricNativeBracket -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Pro002V004.OriginalGlobalAsymmetricNativeBracket
universe u v

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

/-- The fixed native Sobolev estimate gives a genuine L4 operator on each
original closed jet carrier. This does not require a physical representative
or a new weighted-carrier hypothesis. -/
theorem same_original_native_slot_has_a_bounded_L4_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (p k j : ℕ) (hj : j + 1 ≤ k) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S p k;
    ∃ W : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j) 4 S.measure,
      ∀ x : X, (fun q => W x q) =ᵐ[S.measure]
        fun q => WithLp.ofLp x.val ⟨j, by omega⟩ q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let X := originalNativeSobolevSubmodule S p k
  let Z : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) p j) 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun l : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p l.val) 2 S.measure)
      ⟨j, by omega⟩).comp X.subtypeL
  obtain ⟨C,hC,hBound⟩ :=
    same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom p j
  have hZ (x : X) : eLpNorm (Z x) 4 S.measure ≤ C * ENNReal.ofReal ‖x‖ := by
    let a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k := ⟨x.val, by
      rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
      exact x.property⟩
    exact hBound k hj a
  obtain ⟨W,hW,_⟩ :=
    original_L2_clm_with_global_L4_bound_has_same_value_L4_clm S.measure Z C hC hZ
  exact ⟨W,hW⟩

/-- Every ordered Leibniz term which leaves one derivative on each factor
is the literal pointwise bilinear contraction of its original native slots. -/
theorem same_two_remaining_native_slots_have_a_bounded_L2_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (p s j r k l : ℕ) (hj : j + 1 ≤ s) (hl : l + 1 ≤ k)
    (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
      →L[ℝ] CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) r l
      →L[ℝ] H) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S p s;
    let Y := originalNativeSobolevSubmodule S r k;
    ∃ M : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure,
      ∀ (x : X) (y : Y), (fun q => M x y q) =ᵐ[S.measure]
        fun q => B (WithLp.ofLp x.val ⟨j, by omega⟩ q)
          (WithLp.ofLp y.val ⟨l, by omega⟩ q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro X Y
  obtain ⟨W,hW⟩ := same_original_native_slot_has_a_bounded_L4_read S hGeom p s j hj
  obtain ⟨V,hV⟩ := same_original_native_slot_has_a_bounded_L4_read S hGeom r k l hl
  let M : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure :=
    (B.holderL S.measure 4 4 2).bilinearComp W V
  refine ⟨M,?_⟩
  intro x y
  filter_upwards [B.coeFn_holder (r := 2) (W x) (V y), hW x, hV y]
    with q hq hx hy
  change B.holder 2 (W x) (V y) q = _
  rw [hq,hx,hy]

/-- The fixed four-remaining-derivative theorem acts on precisely the same
closed native carrier used by the L4 branch. -/
theorem same_original_native_slot_has_a_bounded_Linfty_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion)
    (p k j : ℕ) (hj : j + 4 ≤ k) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S p k;
    ∃ W : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j) ∞ S.measure,
      ∀ x : X, (fun q => W x q) =ᵐ[S.measure]
        fun q => WithLp.ofLp x.val ⟨j, by omega⟩ q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro X
  obtain ⟨C,_hC,hRead⟩ :=
    OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
      S hGeom q₀ p j
  obtain ⟨W,_hNorm,hW⟩ := hRead k hj X
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k)
  exact ⟨W,hW⟩

/-- When all derivatives fall on the solution, the undifferentiated actual
connection is read in L-infinity and the top solution slot remains in L2. -/
theorem same_original_zero_and_top_native_slots_have_a_bounded_L2_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion)
    (p s r k l : ℕ) (hs : 4 ≤ s) (hl : l ≤ k)
    (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
      →L[ℝ] CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) r l
      →L[ℝ] H) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S p s;
    let Y := originalNativeSobolevSubmodule S r k;
    ∃ M : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure,
      ∀ (x : X) (y : Y), (fun q => M x y q) =ᵐ[S.measure]
        fun q => B (WithLp.ofLp x.val ⟨0, by omega⟩ q)
          (WithLp.ofLp y.val ⟨l, by omega⟩ q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro X Y
  obtain ⟨W,hW⟩ :=
    same_original_native_slot_has_a_bounded_Linfty_read S hGeom q₀ p s 0 hs
  let V : Y →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) r l) 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) r j.val) 2 S.measure)
      ⟨l, by omega⟩).comp Y.subtypeL
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let M : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure :=
    (B.holderL S.measure ∞ 2 2).bilinearComp W V
  refine ⟨M,?_⟩
  intro x y
  filter_upwards [B.coeFn_holder (r := 2) (W x) (V y), hW x] with q hq hx
  change B.holder 2 (W x) (V y) q = _
  rw [hq,hx]
  rfl

/-- Every ordered term of total order at most k is bounded at its full
target order for H^s times H^k, with s at least four and k strictly below s.
There is no loss of a solution derivative at the endpoint. -/
theorem same_original_asymmetric_native_slots_have_their_full_order_L2_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion)
    (p r s k j l : ℕ) (hs : 4 ≤ s) (hk : k < s) (hjl : j + l ≤ k)
    (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
      →L[ℝ] CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) r l
      →L[ℝ] H) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := originalNativeSobolevSubmodule S p s;
    let Y := originalNativeSobolevSubmodule S r k;
    ∃ M : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure,
      ∀ (x : X) (y : Y), (fun q => M x y q) =ᵐ[S.measure]
        fun q => B (WithLp.ofLp x.val ⟨j, by omega⟩ q)
          (WithLp.ofLp y.val ⟨l, by omega⟩ q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  by_cases hj : j = 0
  · subst j
    exact same_original_zero_and_top_native_slots_have_a_bounded_L2_product
      S hGeom q₀ p s r k l hs (by omega) H B
  · exact same_two_remaining_native_slots_have_a_bounded_L2_product
      S hGeom p s j r k l (by omega) (by omega) H B

end Pro002V004.OriginalGlobalAsymmetricNativeBracket
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalNativeBracketFromLiteralSlotProducts -/
section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Pro002V004.OriginalNativeBracketFromLiteralSlotProducts

/-- The left word in the original ordered split is a valid native slot.
Only the weak target-order inequality is needed for this index. -/
theorem ordered_left_slot_is_in_range
    (l m n : ℕ) (hn : n ≤ l) (j : Fin (n + 1))
    (v w : List (Fin 4)) (hlen : v.length + w.length = j.val)
    (hbad : ¬ v.length < l + 1) : False := by
  have hj := j.isLt
  omega

/-- The right word is also a valid native slot at the endpoint n = m. -/
theorem ordered_right_slot_is_in_range
    (l m n : ℕ) (hn : n ≤ m) (j : Fin (n + 1))
    (v w : List (Fin 4)) (hlen : v.length + w.length = j.val)
    (hbad : ¬ w.length < m + 1) : False := by
  have hj := j.isLt
  omega

/- This auxiliary reuses the fixed parent's exact construction of the raw
ordered jet product, original orbifold core, dense closed-carrier extension,
and physical realization. It changes only the following three proof inputs:

* the two order hypotheses become weak inequalities, sufficient for indices;
* the local L4/L4 term proof is abstracted as an explicit literal slot-product
  hypothesis, to be discharged by the actual endpoint estimates;
* two arithmetic subproofs are replaced by the proved weak-index lemmas above.

The preserved parent theorem and objects are never changed. No declaration is
installed without ordinary kernel checking. The complete generated auxiliary
type and its recursive axiom report are emitted for the final audit. The final
endpoint theorem has an explicit ordinary Lean statement and discharges the
new auxiliary slot-product hypothesis; it is not a new caller assumption.
-/
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "The literal native bracket auxiliary requires kernel checking"
  let parent :=
    `KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces.the_same_original_unweighted_bracket_has_its_core_and_physical_values
  let destination :=
    `Pro002V004.OriginalNativeBracketFromLiteralSlotProducts.same_original_bracket_from_its_bounded_literal_slot_products
  let .thmInfo original ← getConstInfo parent
    | throwError "The fixed parent must contain its original theorem proof"
  let oldLeft := parent ++ `_proof_13
  let oldRight := parent ++ `_proof_14
  let newLeft :=
    `Pro002V004.OriginalNativeBracketFromLiteralSlotProducts.ordered_left_slot_is_in_range
  let newRight :=
    `Pro002V004.OriginalNativeBracketFromLiteralSlotProducts.ordered_right_slot_is_in_range
  let replaceIndices (e : Expr) : Expr :=
    e.replace fun z => match z with
      | .const name levels =>
        if name == oldLeft then some (.const newLeft levels)
        else if name == oldRight then some (.const newRight levels)
        else none
      | _ => none
  let rec exposeSlotInput (fuel : Nat) (e : Expr) : Except String (Expr × Nat) := do
    match fuel with
    | 0 => throw "The fixed parent prefix exceeded its declared bound"
    | fuel + 1 =>
      let e := e.headBeta
      match e with
      | .lam name domain body bi =>
        let (body, count) ← exposeSlotInput fuel body
        if name.eraseMacroScopes == `hl || name.eraseMacroScopes == `hm then
          let args := domain.getAppArgs
          unless args.size ≥ 2 do
            throw "The original order hypothesis is not a binary relation"
          unless domain.getAppFn.isConstOf ``Nat.lt ||
              domain.getAppFn.isConstOf ``LT.lt do
            throw "The original order hypothesis is not the pinned strict inequality"
          let domain := mkApp2 (mkConst ``Nat.le) args[args.size-2]! args[args.size-1]!
          return (.lam name domain body bi, count + 1)
        return (.lam name domain body bi, count)
      | .letE name type value body nondep =>
        if name.eraseMacroScopes == `termProduct then
          return (.lam name type (replaceIndices body) .default, 0)
        let (body, count) ← exposeSlotInput fuel body
        return (.letE name type value body nondep, count)
      | .mdata data body =>
        let (body, count) ← exposeSlotInput fuel body
        return (.mdata data body, count)
      | _ => throw "The fixed parent no longer has the expected literal termProduct prefix"
  let (value, changedOrderBinders) ← match exposeSlotInput 256 original.value with
    | .ok x => pure x
    | .error e => throwError "Exact parent proof derivation failed: {e}"
  unless changedOrderBinders == 2 do
    throwError "Expected exactly two original order hypotheses"
  if value.hasLooseBVars || value.hasFVar || value.hasMVar then
    throwError "The derived proof contains an unresolved variable"
  let type ← inferType value
  if type.hasLooseBVars || type.hasFVar || type.hasMVar then
    throwError "The derived type contains an unresolved variable"
  logInfo m!"V004_NATIVE_BRACKET_PARENT {parent}"
  logInfo m!"V004_NATIVE_BRACKET_UNIVERSES {original.levelParams}"
  logInfo "V004_NATIVE_BRACKET_EXACT_CHANGES weak_order_binders=2 abstracted_literal_term_product=1 arithmetic_subproofs=2"
  withOptions (fun o => ((o.setBool `pp.universes true).set `pp.maxDepth (10000 : Nat)).set `pp.maxSteps (2000000 : Nat)) do
    logInfo m!"V004_NATIVE_BRACKET_AUXILIARY_TYPE_BEGIN\n{← ppExpr type}\nV004_NATIVE_BRACKET_AUXILIARY_TYPE_END"
  addDecl <| .thmDecl {
    name := destination
    levelParams := original.levelParams
    type := type
    value := value }
  let .thmInfo checked ← getConstInfo destination
    | throwError "The derived result was not installed as a theorem"
  unless checked.type == type && checked.value == value &&
      checked.levelParams == original.levelParams do
    throwError "The installed theorem differs from the checked proof expression"
  logInfo "V004_NATIVE_BRACKET_AUXILIARY_KERNEL_CHECKED"

#print axioms same_original_bracket_from_its_bounded_literal_slot_products

end Pro002V004.OriginalNativeBracketFromLiteralSlotProducts
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalAsymmetricNativeBracketClosure -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open Pro002V004.OriginalGlobalAsymmetricNativeBracket
open Pro002V004.OriginalNativeBracketFromLiteralSlotProducts
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private fixedCFCBracketTerm from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

namespace Pro002V004.OriginalAsymmetricNativeBracketClosure
universe u

/-- The original native bracket closes at the full solution order k when
the actual connection has order s≥4 and k<s. Its smooth core and physical
value are exactly the original covariant tensor commutator. No additional
bounded-product or regularity hypothesis is imposed on the caller. -/
theorem same_original_asymmetric_bracket_has_its_core_and_physical_values
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion)
    (p r s k : ℕ) (hs : 4 ≤ s) (hk : k < s) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let Core := fun p k => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k;
    let coreJet := fun p k (a : Core p k) => ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∃ B : X p s →L[ℝ] X r k →L[ℝ] X (p+r) k,
      ∃ block : Tensor p → Tensor r → Tensor (p+r),
        (∀ (a : Tensor p) (b : Tensor r) (q : ASDGeometry.Complement S.completion)
          (v : Fin p → TangentSpace (𝓡 4) q) (w : Fin r → TangentSpace (𝓡 4) q),
          block a b q (Fin.append v w) =
            originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) ∧
        (∀ (a : Core p s) (b : Core r k) (x : X p s) (y : X r k),
          x.val = coreJet p s a → y.val = coreJet r k b →
          ∃ c : Core (p+r) k, (B x y).val = coreJet (p+r) k c ∧
            c.val.val = block a.val.val b.val.val) ∧
        (∀ (x : X p s) (y : X r k) (a : Tensor p) (b : Tensor r),
          Phys p s x a → Phys r k y b → Phys (p+r) k (B x y) (block a b)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  apply same_original_bracket_from_its_bounded_literal_slot_products
    S hGeom (fun p k => originalNativeSobolevSubmodule S p k)
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S)
    p r s k k (Nat.le_of_lt hk) (le_refl k)
  intro i j hij α β
  obtain ⟨L,hL⟩ :=
    same_original_asymmetric_native_slots_have_their_full_order_L2_product
      S hGeom q₀ p r s k i j hs hk hij
      (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension))
      (fixedCFCBracketTerm ASDDomains.coefficientDimension p r i j
        ASDDomains.coefficientBasis α β)
  refine ⟨L,?_⟩
  intro x y
  have hi : i ≤ s := by omega
  have hj : j ≤ k := by omega
  simpa only [dif_pos hi, dif_pos hj, ContinuousLinearMap.coe_domRestrict, Set.domRestrict_apply,
    PiLp.proj_apply] using hL x y

#print axioms same_original_asymmetric_bracket_has_its_core_and_physical_values

end Pro002V004.OriginalAsymmetricNativeBracketClosure
end -- original noncomputable section
end -- isolated proof unit
