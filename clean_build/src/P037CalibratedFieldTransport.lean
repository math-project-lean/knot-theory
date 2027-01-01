import P037CalibratedHodge
import P037MatchingTensorTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
open P037Hodge P030GG42Retained
universe u v w
variable {E : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Hodge intertwining is discharged from the actual geometric matching,
including the sign of each native chart, before restricting to genuine SD. -/
theorem calibratedHodge_pullback (b : Module.Basis (Fin 4) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E) (J : V ≃ₗᵢ[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*T.toLinearMap.det*si)
    (hmetric : ∀ v w, h (T v) (T w)=g v w)
    (A : E [⋀^Fin 2]→L[ℝ] V) :
    calibratedHodge b g si (alternatingPullbackEquiv 2 T J A) =
      alternatingPullbackEquiv 2 T J (calibratedHodge b h sj A) := by
  let P := alternatingPullbackEquiv 2 T J A
  have hc := calibratedHodge_covariant b g h T J.symm.toContinuousLinearEquiv.toContinuousLinearMap
    si sj hi hj hcal hmetric P A (fun v w => by
      change A ![T v,T w] = J.symm (J (A (fun k => T (![v,w] k))))
      rw [LinearIsometryEquiv.symm_apply_apply]
      congr 1
      funext k
      fin_cases k <;> rfl)
  apply ContinuousAlternatingMap.ext
  intro v
  have he := congrArg (fun B : E [⋀^Fin 2]→L[ℝ] V => J (B v)) hc
  change J (calibratedHodge b h sj A (fun k => T (v k))) =
    J (J.symm (calibratedHodge b g si P v)) at he
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact he.symm

/-- All three physical degrees share one actual base derivative and one
actual fibre isometry. The two-form factor is genuine Hodge-fixed. -/
def calibratedScalarOneSD (b : Module.Basis (Fin 4) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E) (J : V ≃ₗᵢ[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*T.toLinearMap.det*si)
    (hmetric : ∀ v w, h (T v) (T w)=g v w) :
    (V × (E →L[ℝ] V) × {A : E [⋀^Fin 2]→L[ℝ] V // calibratedHodge b h sj A=A}) ≃
      (W × (E →L[ℝ] W) × {A : E [⋀^Fin 2]→L[ℝ] W // calibratedHodge b g si A=A}) :=
  scalarOneSDTransportEquiv T J (calibratedHodge b h sj) (calibratedHodge b g si)
    (calibratedHodge_pullback b g h T J si sj hi hj hcal hmetric)

theorem calibratedScalarOneSD_scalar (b : Module.Basis (Fin 4) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E) (J : V ≃ₗᵢ[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*T.toLinearMap.det*si)
    (hmetric : ∀ v w, h (T v) (T w)=g v w)
    (s : V × (E →L[ℝ] V) × {A : E [⋀^Fin 2]→L[ℝ] V // calibratedHodge b h sj A=A}) :
    (calibratedScalarOneSD b g h T J si sj hi hj hcal hmetric s).1=J s.1 := rfl

theorem calibratedScalarOneSD_one_slot (b : Module.Basis (Fin 4) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E) (J : V ≃ₗᵢ[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*T.toLinearMap.det*si)
    (hmetric : ∀ v w, h (T v) (T w)=g v w)
    (s : V × (E →L[ℝ] V) × {A : E [⋀^Fin 2]→L[ℝ] V // calibratedHodge b h sj A=A}) (v : E) :
    (calibratedScalarOneSD b g h T J si sj hi hj hcal hmetric s).2.1 v=J (s.2.1 (T v)) := rfl

theorem calibratedScalarOneSD_two_slots (b : Module.Basis (Fin 4) ℝ E)
    (g h : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E) (J : V ≃ₗᵢ[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*T.toLinearMap.det*si)
    (hmetric : ∀ v w, h (T v) (T w)=g v w)
    (s : V × (E →L[ℝ] V) × {A : E [⋀^Fin 2]→L[ℝ] V // calibratedHodge b h sj A=A}) (v : Fin 2 → E) :
    (calibratedScalarOneSD b g h T J si sj hi hj hcal hmetric s).2.2.val v=
      J (s.2.2.val (fun k => T (v k))) := rfl

#print axioms calibratedHodge_pullback
#print axioms calibratedScalarOneSD
#print axioms calibratedScalarOneSD_two_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
