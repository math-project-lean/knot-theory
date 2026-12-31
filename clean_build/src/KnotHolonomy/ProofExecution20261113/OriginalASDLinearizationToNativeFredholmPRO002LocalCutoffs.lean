import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalEnds

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalEnds
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalCutoffs

universe u


/-- Literal cutoff and half-line L² maps for the same signed R/C cylinder. -/
theorem actual_signed_rc_hessian_supplies_its_exact_cutoff_graphs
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
    let LE := TimeL2 E
    ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),
      (∀ v : LE × LE × LE, v ∈ XE.toSubmodule ↔
        Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
        (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ T.graph)) ∧
      ∃ (Pe : XE →L[ℝ] LE) (Re : LE →L[ℝ] XE),
        (∀ v : XE, let j := (v : LE × LE × LE)
          Pe v = sig • j.2.1 + j.2.2 + shift • j.1) ∧
        Re.comp Pe = ContinuousLinearMap.id ℝ XE ∧
        Pe.comp Re = ContinuousLinearMap.id ℝ LE ∧
        (∀ f : LE, let j := (Re f : LE × LE × LE)
          ‖j.1‖ ≤ (kap)⁻¹ * ‖f‖ ∧ ‖j.2.1‖ ≤ ‖f‖ ∧
          ‖j.2.2 + shift • j.1‖ ≤ ‖f‖) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ XE - Re.comp Pe) : XE →L[ℝ] XE) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ LE - Pe.comp Re) : LE →L[ℝ] LE) ∧
        (∀ (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → (∀ t, |chi t| ≤ 1) →
          HasCompactSupport (deriv chi) →
          ∃ (Xchi : XE →L[ℝ] XE) (Mchi : LE →L[ℝ] LE) (Cchi : XE →L[ℝ] LE),
            (∀ f : LE, (fun t : ℝ => Mchi f t) =ᵐ[volume] fun t => chi t • f t) ∧
            (∀ v : XE, let j := (v : LE × LE × LE); let w := (Xchi v : LE × LE × LE)
              (fun t : ℝ => w.1 t) =ᵐ[volume] (fun t => chi t • j.1 t) ∧
              (fun t : ℝ => w.2.1 t) =ᵐ[volume]
                (fun t => chi t • j.2.1 t + deriv chi t • j.1 t) ∧
              (fun t : ℝ => w.2.2 t) =ᵐ[volume] (fun t => chi t • j.2.2 t)) ∧
            (∀ v : XE, (fun t : ℝ => Cchi v t) =ᵐ[volume]
              fun t => (sig * deriv chi t) • (v : LE × LE × LE).1 t) ∧
            Pe.comp Xchi = Mchi.comp Pe + Cchi ∧
            (∀ t0 : ℝ, 0 < t0 → (∀ t ≤ t0, chi t = 0) →
              let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
              let Lpos := Lp E 2 muPos
              ∃ (extend : Lpos →L[ℝ] LE) (restrict : LE →L[ℝ] Lpos)
                (extendJet : XE →L[ℝ] XE),
                (∀ f : Lpos, (fun t : ℝ => extend f t) =ᵐ[volume]
                  fun t => if 0 < t then chi t • f t else 0) ∧
                (∀ f : LE, (fun t : ℝ => restrict f t) =ᵐ[muPos] fun t => f t) ∧
                extend.comp restrict = Mchi ∧ extendJet = Xchi)) := by
  intro shift kap LE
  obtain ⟨XE, hXE, Pe, Re, hPe, hRP, hPR, hest, hcl, hcr⟩ :=
    actual_signed_rc_hessian_supplies_its_closed_cylinder_and_both_inverse_equations
      E T hSelf isR sig delta eta hSig hEta hGap hR hDelta hSmall
  refine ⟨XE, hXE, Pe, Re, hPe, hRP, hPR, hest, hcl, hcr, ?_⟩
  intro chi hchi hb hc
  obtain ⟨Xchi, Mchi, Cchi, hM, hjet, hC, hcomm⟩ :=
    cutoff_jet_maps_and_exact_commutator E T sig shift XE hXE Pe hPe chi hchi hb hc
  refine ⟨Xchi, Mchi, Cchi, hM, hjet, hC, hcomm, ?_⟩
  intro t0 ht0 hz
  obtain ⟨extend, restrict, he, hr, heq⟩ :=
    cutoff_half_cylinder_maps E chi Mchi hM t0 ht0 hz
  exact ⟨extend, restrict, Xchi, he, hr, heq, rfl⟩

/-- The original Raw end Hessians, signs, shifts and R/C classification are
preserved. Native global reads/returns and spatial Rellich remain separate. -/
theorem original_two_end_hessians_supply_their_exact_cutoff_graphs :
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
          IsCompactOperator ((ContinuousLinearMap.id ℝ LE - Pe.comp Re) : LE →L[ℝ] LE) ∧
          (∀ (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → (∀ t, |chi t| ≤ 1) →
            HasCompactSupport (deriv chi) →
            ∃ (Xchi : XE →L[ℝ] XE) (Mchi : LE →L[ℝ] LE) (Cchi : XE →L[ℝ] LE),
              (∀ f : LE, (fun t : ℝ => Mchi f t) =ᵐ[volume] fun t => chi t • f t) ∧
              (∀ v : XE, let j := (v : LE × LE × LE); let w := (Xchi v : LE × LE × LE)
                (fun t : ℝ => w.1 t) =ᵐ[volume] (fun t => chi t • j.1 t) ∧
                (fun t : ℝ => w.2.1 t) =ᵐ[volume]
                  (fun t => chi t • j.2.1 t + deriv chi t • j.1 t) ∧
                (fun t : ℝ => w.2.2 t) =ᵐ[volume] (fun t => chi t • j.2.2 t)) ∧
              (∀ v : XE, (fun t : ℝ => Cchi v t) =ᵐ[volume]
                fun t => (σEnd e * deriv chi t) • (v : LE × LE × LE).1 t) ∧
              Pe.comp Xchi = Mchi.comp Pe + Cchi ∧
              (∀ t0 : ℝ, 0 < t0 → (∀ t ≤ t0, chi t = 0) →
                let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
                let Lpos := Lp (EndH e) 2 muPos
                ∃ (extend : Lpos →L[ℝ] LE) (restrict : LE →L[ℝ] Lpos)
                  (extendJet : XE →L[ℝ] XE),
                  (∀ f : Lpos, (fun t : ℝ => extend f t) =ᵐ[volume]
                    fun t => if 0 < t then chi t • f t else 0) ∧
                  (∀ f : LE, (fun t : ℝ => restrict f t) =ᵐ[muPos] fun t => f t) ∧
                  extend.comp restrict = Mchi ∧ extendJet = Xchi)) := by
  classical
  intro K disk ν omega S isR hEnd hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd kapEnd hSpec e
  have hSig : σEnd e = 1 ∨ σEnd e = -1 := by
    cases e <;> simp [σEnd, ASDGeometry.endTimeSign]
  have hDelta : isR e → 0 < S.delta e := by
    intro he
    exact hEnd.1.2.2.1 e he
  exact actual_signed_rc_hessian_supplies_its_exact_cutoff_graphs
    (EndH e) (EndT e) (hSpec e).1 (isR e) (σEnd e) (S.delta e) (ηEnd e)
    hSig (hSpec e).2.1 (hSpec e).2.2.1 (hSpec e).2.2.2.1 hDelta (hSpec e).2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalCutoffs
