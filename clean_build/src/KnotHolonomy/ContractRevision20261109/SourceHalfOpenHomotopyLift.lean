import Mathlib.Topology.Homotopy.Lifting

/-!
Jointly continuous lifting on [0,1), derived from the actual covering homotopy
lifting theorem by using t itself as a parameter in the path s ↦ H(st,a).
No compatible interval lifts or endpoint limits are supplied as assumptions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceHalfOpenHomotopyLift

abbrev OpenTime := Ico (0:ℝ) 1

def openTimeZero : OpenTime := ⟨0,le_rfl,zero_lt_one⟩

def scaleOpenTime (s : unitInterval) (t : OpenTime) : OpenTime :=
  ⟨s.val*t.val,mul_nonneg s.property.1 t.property.1,
   lt_of_le_of_lt (mul_le_of_le_one_left t.property.1 s.property.2) t.property.2⟩

@[simp] theorem scaleOpenTime_zero (t : OpenTime) : scaleOpenTime 0 t=openTimeZero := by
  apply Subtype.ext
  simp [scaleOpenTime,openTimeZero]

@[simp] theorem scaleOpenTime_one (t : OpenTime) : scaleOpenTime 1 t=t := by
  apply Subtype.ext
  simp [scaleOpenTime]

@[simp] theorem scaleOpenTime_right_zero (s : unitInterval) :
    scaleOpenTime s openTimeZero=openTimeZero := by
  apply Subtype.ext
  simp [scaleOpenTime,openTimeZero]

theorem scaleOpenTime_continuous :
    Continuous (fun q : unitInterval×OpenTime => scaleOpenTime q.1 q.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
   (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E→X}

def scaledHomotopy (H : C(OpenTime×A,X)) : C(unitInterval×(OpenTime×A),X) where
  toFun q := H (scaleOpenTime q.1 q.2.1,q.2.2)
  continuous_toFun := H.continuous.comp
    ((scaleOpenTime_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
     continuous_snd.snd)

def scaledInitialLift (f : C(A,E)) : C(OpenTime×A,E) where
  toFun q := f q.2
  continuous_toFun := f.continuous.comp continuous_snd

theorem scaledHomotopy_zero (H : C(OpenTime×A,X)) (f : C(A,E))
    (h0 : ∀a,H (openTimeZero,a)=p (f a)) (q : OpenTime×A) :
    scaledHomotopy H (0,q)=p (scaledInitialLift f q) := by
  change H (scaleOpenTime 0 q.1,q.2)=p (f q.2)
  rw [scaleOpenTime_zero]
  exact h0 q.2

def halfOpenLift (cov : IsCoveringMap p) (H : C(OpenTime×A,X)) (f : C(A,E))
    (h0 : ∀a,H (openTimeZero,a)=p (f a)) : C(OpenTime×A,E) where
  toFun q := cov.liftHomotopy (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0) (1,q)
  continuous_toFun := (cov.liftHomotopy (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0)).continuous.comp (continuous_const.prodMk continuous_id)

theorem halfOpenLift_projection (cov : IsCoveringMap p) (H : C(OpenTime×A,X))
    (f : C(A,E)) (h0 : ∀a,H (openTimeZero,a)=p (f a)) (q : OpenTime×A) :
    p (halfOpenLift cov H f h0 q)=H q := by
  have h := congr_fun (cov.liftHomotopy_lifts (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0)) (1,q)
  simpa only [halfOpenLift,Function.comp_apply,scaledHomotopy,ContinuousMap.coe_mk,
    scaleOpenTime_one] using h

theorem halfOpenLift_fixed (cov : IsCoveringMap p) (H : C(OpenTime×A,X))
    (f : C(A,E)) (h0 : ∀a,H (openTimeZero,a)=p (f a)) (a : A)
    (ha : ∀t,H (t,a)=p (f a)) (t : OpenTime) : halfOpenLift cov H f h0 (t,a)=f a := by
  let L := cov.liftHomotopy (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0)
  have hp (s : unitInterval) : p (L (s,(t,a)))=p (f a) := by
    have h := congr_fun (cov.liftHomotopy_lifts (scaledHomotopy H) (scaledInitialLift f)
      (scaledHomotopy_zero H f h0)) (s,(t,a))
    exact h.trans (ha (scaleOpenTime s t))
  have hconst := cov.const_of_comp
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s u => (hp s).trans (hp u).symm) (1:unitInterval) 0
  exact hconst.trans (cov.liftHomotopy_zero (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0) (t,a))

theorem halfOpenLift_zero (cov : IsCoveringMap p) (H : C(OpenTime×A,X))
    (f : C(A,E)) (h0 : ∀a,H (openTimeZero,a)=p (f a)) (a : A) :
    halfOpenLift cov H f h0 (openTimeZero,a)=f a := by
  let L := cov.liftHomotopy (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0)
  have hp (s : unitInterval) : p (L (s,(openTimeZero,a)))=p (f a) := by
    have h := congr_fun (cov.liftHomotopy_lifts (scaledHomotopy H) (scaledInitialLift f)
      (scaledHomotopy_zero H f h0)) (s,(openTimeZero,a))
    change p (L (s,(openTimeZero,a)))=H (scaleOpenTime s openTimeZero,a) at h
    rw [scaleOpenTime_right_zero] at h
    exact h.trans (h0 a)
  have hconst := cov.const_of_comp
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s u => (hp s).trans (hp u).symm) (1:unitInterval) 0
  exact hconst.trans (cov.liftHomotopy_zero (scaledHomotopy H) (scaledInitialLift f)
    (scaledHomotopy_zero H f h0) (openTimeZero,a))

#print axioms halfOpenLift
#print axioms halfOpenLift_zero
#print axioms halfOpenLift_fixed
end KnotHolonomy.ContractRevision20261109.SourceHalfOpenHomotopyLift
