import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceGenericRealTimeInverse
open KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalEnds

/-- The R/C hypotheses used in the original contract yield the exact signed
constant-cylinder inverse. In particular the R kernel is shifted, never removed. -/
theorem actual_signed_rc_hessian_has_its_constant_cylinder_inverse
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hSelf : T.adjoint = T)
    (isR : Prop) [Decidable isR] (sig delta eta : ℝ)
    (hSig : sig = 1 ∨ sig = -1) (hEta : 0 < eta)
    (hGap : ∀ u : T.domain,
      (∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0) →
      eta * ‖(u : E)‖ ≤ ‖T u‖)
    (hR : isR ↔ ∃ z : T.domain, T z = 0 ∧ (z : E) ≠ 0)
    (hDelta : isR → 0 < delta) (hSmall : isR → delta < eta / 2) :
    let shift := if isR then -sig * delta else 0
    let kap := if isR then delta else eta
    EndSlotBounds E T shift kap ∧ ConstantEndInverse E T sig shift kap := by
  let shift := if isR then -sig * delta else 0
  let kap := if isR then delta else eta
  have hk : 0 < kap := by
    by_cases hr : isR
    · simpa only [kap, ite_eq_left hr] using hDelta hr
    · simpa only [kap, ite_eq_right hr] using hEta
  have hc : ∀ u : T.domain,
      kap * ‖(u : E)‖ ≤ ‖T u + shift • (u : E)‖ := by
    intro u
    by_cases hr : isR
    · have hs : shift = delta ∨ shift = -delta := by
        rcases hSig with hs | hs
        · right; simp [shift, hr, hs]
        · left; simp [shift, hr, hs]
      simpa only [kap, ite_eq_left hr] using
        SourceGenericEndpointShiftCoercivity.endpoint_shift_coercivity E T
          (LinearPMap.isSelfAdjoint_def.mpr hSelf) eta hEta hGap
          delta (hDelta hr) (hSmall hr) shift hs u
    · have ho : ∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0 := by
        intro z hz
        have hzero : (z : E) = 0 := by
          by_contra hne
          exact hr (hR.mpr ⟨z, hz, hne⟩)
        rw [hzero, inner_zero_right]
      simpa only [kap, shift, ite_eq_right hr, zero_smul, add_zero] using hGap u ho
  refine ⟨⟨hk, hc, ?_⟩, ?_⟩
  · intro a ha
    exact real_resolvent_from_shifted_bound E T hSelf shift kap hk hc a ha
  · exact source_constant_end_inverse E T hSelf sig shift kap hSig hk hc

/-- Exact graph, expression and two inverse equations for the same signed
Hessian. This uses no abstract local inverse as an additional input. -/
theorem actual_signed_rc_hessian_supplies_its_closed_cylinder_and_both_inverse_equations
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hSelf : T.adjoint = T)
    (isR : Prop) [Decidable isR] (sig delta eta : ℝ)
    (hSig : sig = 1 ∨ sig = -1) (hEta : 0 < eta)
    (hGap : ∀ u : T.domain,
      (∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0) →
      eta * ‖(u : E)‖ ≤ ‖T u‖)
    (hR : isR ↔ ∃ z : T.domain, T z = 0 ∧ (z : E) ≠ 0)
    (hDelta : isR → 0 < delta) (hSmall : isR → delta < eta / 2) :
    let shift := if isR then -sig * delta else 0
    let kap := if isR then delta else eta
    let L := TimeL2 E
    ∃ X : ClosedSubmodule ℝ (L × L × L),
      (∀ v : L × L × L, v ∈ X.toSubmodule ↔
        Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
        (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ T.graph)) ∧
      ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
        (∀ v : X, let u := (v : L × L × L)
          P v = sig • u.2.1 + u.2.2 + shift • u.1) ∧
        R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ L ∧
        (∀ f : L, let v := (R f : L × L × L)
          ‖v.1‖ ≤ kap⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
          ‖v.2.2 + shift • v.1‖ ≤ ‖f‖) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) := by
  exact closed_cylinder_jet_from_inverse E T sig
    (if isR then -sig * delta else 0) (if isR then delta else eta)
    (actual_signed_rc_hessian_has_its_constant_cylinder_inverse E T hSelf
      isR sig delta eta hSig hEta hGap hR hDelta hSmall).2


universe u

/-- Direct application to the two actual Hessians in the V002 input, preserving
the original endpoint, base point, time sign and weight. -/
theorem original_two_end_hessians_supply_their_exact_closed_cylinders :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (isR : Bool → Prop),
    S.EndWeightConditions isR →
    letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _
    ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
    let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e
    let EndH := fun e : Bool =>
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ)
    let EndT := fun e : Bool =>
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
        (EndK e) hν (zEnd e) (S.boundary e).val
          (S.boundary e).property.1 (S.boundary e).property.2
    let σEnd := ASDGeometry.endTimeSign
    let shiftEnd := fun e : Bool => if isR e then -(σEnd e) * S.delta e else 0
    let kapEnd := fun e : Bool => if isR e then S.delta e else ηEnd e
    (∀ e : Bool,
      (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
      (∀ v : (EndT e).domain,
        (∀ z : (EndT e).domain, EndT e z = 0 →
          inner ℝ (v : EndH e) (z : EndH e) = 0) →
        ηEnd e * ‖(v : EndH e)‖ ≤ ‖EndT e v‖) ∧
      (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
      (isR e → S.delta e < ηEnd e / 2)) →
    ∀ e : Bool,
      let LE := TimeL2 (EndH e)
      ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),
        (∀ v : LE × LE × LE, v ∈ XE.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative (EndH e) v.1 v.2.1 ∧
          (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ (EndT e).graph)) ∧
        ∃ (Pe : XE →L[ℝ] LE) (Re : LE →L[ℝ] XE),
          (∀ v : XE, let j := (v : LE × LE × LE)
            Pe v = σEnd e • j.2.1 + j.2.2 + shiftEnd e • j.1) ∧
          Re.comp Pe = ContinuousLinearMap.id ℝ XE ∧
          Pe.comp Re = ContinuousLinearMap.id ℝ LE ∧
          (∀ f : LE, let j := (Re f : LE × LE × LE)
            ‖j.1‖ ≤ (kapEnd e)⁻¹ * ‖f‖ ∧ ‖j.2.1‖ ≤ ‖f‖ ∧
            ‖j.2.2 + shiftEnd e • j.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ XE - Re.comp Pe) : XE →L[ℝ] XE) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ LE - Pe.comp Re) : LE →L[ℝ] LE) := by
  classical
  intro K disk ν omega S isR hEnd hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd kapEnd hSpec e
  have hSig : σEnd e = 1 ∨ σEnd e = -1 := by
    cases e <;> simp [σEnd, ASDGeometry.endTimeSign]
  have hDelta : isR e → 0 < S.delta e := by
    intro he
    exact hEnd.1.2.2.1 e he
  exact actual_signed_rc_hessian_supplies_its_closed_cylinder_and_both_inverse_equations
    (EndH e) (EndT e) (hSpec e).1 (isR e) (σEnd e) (S.delta e) (ηEnd e)
    hSig (hSpec e).2.1 (hSpec e).2.2.1 (hSpec e).2.2.2.1 hDelta (hSpec e).2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalEnds
