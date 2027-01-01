import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01RelativeKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open SC01
universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
variable (hD : ∀ k, (D (k+1)).comp (D k) = 0) (hE : ∀ k, (E (k+1)).comp (E k) = 0)
variable (T : ∀ k, V k →ₗ[ℂ] W k)
variable (hT : ∀ k, (E k).comp (T k) = (T (k+1)).comp (D k))
local notation "DR" => relativeD D E T hT
local notation "HR" => relativeD_square D E T hT hD
local notation "BQ" => Boundaries DR HR

def traceLiftDerivative (k : ℕ) (a : V k) (ha : E k (T k a) = 0) : Cycles DR (k+1) :=
  ⟨⟨D k a,(LinearMap.congr_fun (hT k) a).symm.trans ha⟩,
    Subtype.ext (LinearMap.congr_fun (hD k) a)⟩

theorem traceLiftDerivative_diff_boundary (k : ℕ) (a b : V k)
    (ha : E k (T k a) = 0) (hb : E k (T k b) = 0) (h : T k a = T k b) :
    traceLiftDerivative D E hD T hT k a ha - traceLiftDerivative D E hD T hT k b hb ∈ BQ (k+1) := by
  let v : Relative T k := ⟨a-b,by
    change T k (a-b) = 0
    rw [map_sub,h,sub_self]⟩
  refine ⟨v,Subtype.ext (Subtype.ext ?_)⟩
  exact map_sub (D k) a b

variable (L : ∀ k, W k →ₗ[ℂ] V k) (hL : ∀ k a, T k (L k a) = a)
include hL

theorem rawTraceLift_closedTrace (k : ℕ) (a : Cycles E k) : E k (T k (L k a.val)) = 0 :=
  (congrArg (E k) (hL k a.val)).trans a.property

def traceLiftDerivativeL (k : ℕ) : Cycles E k →ₗ[ℂ] Cycles DR (k+1) :=
  let d := (D k).comp ((L k).comp (Cycles E k).subtype)
  let d' := d.codRestrict (Relative T (k+1)) (fun a =>
    (LinearMap.congr_fun (hT k) (L k a.val)).symm.trans (rawTraceLift_closedTrace E T L hL k a))
  d'.codRestrict (Cycles DR (k+1)) (fun a =>
    Subtype.ext (LinearMap.congr_fun (hD k) (L k a.val)))

theorem traceConnecting_kills_boundaries (k : ℕ) :
    Boundaries E hE k ≤ LinearMap.ker ((BQ (k+1)).mkQ.comp (traceLiftDerivativeL D E hD T hT L hL k)) := by
  cases k with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨b,rfl⟩
    let a := dToCycles E hE m b
    let w := D m (L m b)
    have hTw : T (m+1) w = a.val := by
      exact (LinearMap.congr_fun (hT m) (L m b)).symm.trans (congrArg (E m) (hL m b))
    have hAw : E (m+1) (T (m+1) w) = 0 := (congrArg (E (m+1)) hTw).trans a.property
    have hW : traceLiftDerivative D E hD T hT (m+1) w hAw = 0 :=
      Subtype.ext (Subtype.ext (LinearMap.congr_fun (hD m) (L m b)))
    have h := traceLiftDerivative_diff_boundary D E hD T hT (m+1) (L (m+1) a.val) w
      (rawTraceLift_closedTrace E T L hL (m+1) a) hAw ((hL _ _).trans hTw.symm)
    rw [hW,sub_zero] at h
    change (BQ (m+2)).mkQ (traceLiftDerivativeL D E hD T hT L hL (m+1) a) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr h

def traceConnecting (k : ℕ) :
    Cohomology E hE k →ₗ[ℂ] Cohomology DR HR (k+1) :=
  (Boundaries E hE k).liftQ _ (traceConnecting_kills_boundaries D E hD hE T hT L hL k)

theorem traceConnecting_mk (k : ℕ) (a : Cycles E k) :
    traceConnecting D E hD hE T hT L hL k ((Boundaries E hE k).mkQ a) =
      (BQ (k+1)).mkQ (traceLiftDerivative D E hD T hT k (L k a.val)
        (rawTraceLift_closedTrace E T L hL k a)) := rfl

#print axioms traceConnecting_mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
