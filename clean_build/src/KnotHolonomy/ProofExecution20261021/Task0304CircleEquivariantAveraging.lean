import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
SOURCE ONLY: full proof scripts below are unelaborated; native/printer/kernel0.
For an actual jointly continuous period-one real action, an ordinary degree+1
hypothesis on every orbit is consumed to construct an equivariant circle map
with one continuous REAL correction of the given map. No desired family lift,
equivariant map, correction, global frame or normal geometry is an input.

The actual covering homotopy lift constructs one joint lift of the orbit
DEFECT; no continuous family of representatives for f is selected. Only the
real time slices are preconnected. The parameter Y has only its topology,
and may be empty or disconnected. Compactness of the integration interval,
not compactness/metric/local path connectedness of Y, supplies continuity of
the actual interval average through the pinned parameter integral API.

This generic conditional tool does not discharge its hDegree for the original
packet. The SAME actual map/action/tube and arbitrary-c meridian sign bridge
remain later consumers. No framing, exact polar/coherent germ, W/unit-ball
margin/Gauss/core or03.06 completion follows from this source draft alone.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Function unitInterval MeasureTheory
open scoped Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304CircleEquivariantAveraging

/-- The contraction homotopy gives a genuine joint normalized real lift. -/
private theorem exists_normalized_real_circle_family_lift
    {Y : Type u} [TopologicalSpace Y]
    (D : C(ℝ × Y, AddCircle (1 : ℝ)))
    (hD0 : ∀ x : Y, D (0,x) = 0) :
    ∃ q : C(ℝ × Y, ℝ),
      (∀ z : ℝ × Y, (q z : AddCircle (1 : ℝ)) = D z) ∧
      (∀ x : Y, q (0,x) = 0) := by
  let p : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have hp : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H : C(I × (ℝ × Y), AddCircle (1 : ℝ)) :=
    { toFun := fun z => D ((z.1 : ℝ) * z.2.1, z.2.2)
      continuous_toFun := D.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)) }
  let f : C(ℝ × Y, ℝ) := ContinuousMap.const (ℝ × Y) 0
  have hH0 : ∀ a : ℝ × Y, H (0,a) = p (f a) := by
    intro a
    change D ((0 : ℝ) * a.1, a.2) = ((0 : ℝ) : AddCircle (1 : ℝ))
    simpa only [zero_mul, AddCircle.coe_zero] using hD0 a.2
  let L : C(I × (ℝ × Y), ℝ) := hp.liftHomotopy H f hH0
  have hLift : p ∘ L = H := hp.liftHomotopy_lifts H f hH0
  let q : C(ℝ × Y, ℝ) :=
    L.comp ((ContinuousMap.const (ℝ × Y) (1 : I)).prodMk
      (ContinuousMap.id (ℝ × Y)))
  refine ⟨q, ?_, ?_⟩
  · intro z
    have hz := congr_fun hLift ((1 : I),z)
    change p (q z) = D ((1 : ℝ) * z.1,z.2) at hz
    simpa only [one_mul] using hz
  · intro x
    let Γ : I → ℝ := fun s => L (s,((0 : ℝ),x))
    have hΓ : Continuous Γ :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have hΓproj : ∀ s : I, p (Γ s) = 0 := by
      intro s
      have hs := congr_fun hLift (s,((0 : ℝ),x))
      change p (Γ s) = D ((s : ℝ) * 0,x) at hs
      simpa only [mul_zero, hD0 x] using hs
    have hΓconstant : ∀ s s' : I, p (Γ s) = p (Γ s') :=
      fun s s' => (hΓproj s).trans (hΓproj s').symm
    have hΓ0 : Γ (0 : I) = 0 := by
      change L ((0 : I),((0 : ℝ),x)) = 0
      exact hp.liftHomotopy_zero H f hH0 ((0 : ℝ),x)
    calc
      q (0,x) = Γ (1 : I) := rfl
      _ = Γ (0 : I) := hp.const_of_comp hΓ hΓconstant (1 : I) (0 : I)
      _ = 0 := hΓ0

/-- Two actual lifts are compared only on the connected real time slice. -/
private theorem defect_lift_cocycle
    {Y : Type u} [TopologicalSpace Y] (ρ : ℝ → Y → Y)
    (hadd : ∀ s t : ℝ, ∀ x : Y, ρ (s + t) x = ρ s (ρ t x))
    (f : C(Y, AddCircle (1 : ℝ))) (q : C(ℝ × Y, ℝ))
    (hq : ∀ t : ℝ, ∀ x : Y,
      (q (t,x) : AddCircle (1 : ℝ)) =
        f (ρ t x) - f x - (t : AddCircle (1 : ℝ)))
    (hq0 : ∀ x : Y, q (0,x) = 0) :
    ∀ t r : ℝ, ∀ x : Y,
      q (t,ρ r x) = q (t + r,x) - q (r,x) := by
  intro t r x
  have hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hproj :
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (fun s : ℝ => q (s,ρ r x)) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘
        (fun s : ℝ => q (s + r,x) - q (r,x)) := by
    funext s
    simp only [Function.comp_apply, AddCircle.coe_sub, hq,
      AddCircle.coe_add, hadd]
    abel
  have hsame : (fun s : ℝ => q (s,ρ r x)) =
      (fun s : ℝ => q (s + r,x) - q (r,x)) := by
    have hbase : q (0,ρ r x) = q ((0 : ℝ) + r,x) - q (r,x) := by
      rw [hq0, zero_add, sub_self]
    exact hp.eq_of_comp_eq
      (q.continuous.comp (continuous_id.prodMk continuous_const))
      ((q.continuous.comp
        ((continuous_id.add continuous_const).prodMk continuous_const)).sub
          continuous_const) hproj (0 : ℝ) hbase
  exact congr_fun hsame t

/-- The degree assumption is used with an actual ordinary orbit lift.
The real representative of f x is selected only for this fixed x. -/
private theorem defect_lift_one_eq_zero
    {Y : Type u} [TopologicalSpace Y] (ρ : ℝ → Y → Y)
    (f : C(Y, AddCircle (1 : ℝ))) (q : C(ℝ × Y, ℝ))
    (hq : ∀ t : ℝ, ∀ x : Y,
      (q (t,x) : AddCircle (1 : ℝ)) =
        f (ρ t x) - f x - (t : AddCircle (1 : ℝ)))
    (hq0 : ∀ x : Y, q (0,x) = 0)
    (hDegree : ∀ x : Y, ∀ ell : C(unitInterval, ℝ),
      (∀ t : unitInterval, (ell t : AddCircle (1 : ℝ)) = f (ρ (t : ℝ) x)) →
      ell 1 - ell 0 = 1) :
    ∀ x : Y, q (1,x) = 0 := by
  intro x
  have hsurj : Function.Surjective
      (fun a : ℝ => (a : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.mk_surjective
  obtain ⟨a,ha⟩ := hsurj (f x)
  change (a : AddCircle (1 : ℝ)) = f x at ha
  let ell : C(unitInterval, ℝ) :=
    ⟨fun t => a + (t : ℝ) + q ((t : ℝ),x),
      (continuous_const.add continuous_subtype_val).add
        (q.continuous.comp (continuous_subtype_val.prodMk continuous_const))⟩
  have hell : ∀ t : unitInterval,
      (ell t : AddCircle (1 : ℝ)) = f (ρ (t : ℝ) x) := by
    intro t
    change ((a + (t : ℝ) + q ((t : ℝ),x) : ℝ) :
      AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, AddCircle.coe_add, hq, ha]
    abel
  have hinc := hDegree x ell hell
  change (a + 1 + q (1,x)) - (a + 0 + q (0,x)) = 1 at hinc
  rw [hq0 x] at hinc
  linarith

private theorem defect_lift_periodic
    {Y : Type u} [TopologicalSpace Y] (ρ : ℝ → Y → Y)
    (hone : ∀ x : Y, ρ 1 x = x) (q : C(ℝ × Y, ℝ))
    (hcocycle : ∀ t r : ℝ, ∀ x : Y,
      q (t,ρ r x) = q (t + r,x) - q (r,x))
    (hq1 : ∀ x : Y, q (1,x) = 0) :
    ∀ x : Y, Function.Periodic (fun t : ℝ => q (t,x)) 1 := by
  intro x t
  have h := hcocycle t 1 x
  rw [hone x, hq1 x, sub_zero] at h
  exact h.symm

/-- The pinned interval API has only TopologicalSpace Y; its measure guards
are actual NullSingletonClass and local finiteness of Lebesgue volume. -/
private theorem average_continuous
    {Y : Type u} [TopologicalSpace Y] (q : C(ℝ × Y, ℝ)) :
    Continuous (fun x : Y => ∫ t in (0 : ℝ)..1, q (t,x)) := by
  have hflip : Continuous
      (Function.uncurry (fun x : Y => fun t : ℝ => q (t,x))) := by
    change Continuous (fun xt : Y × ℝ => q (xt.2,xt.1))
    exact q.continuous.comp (continuous_snd.prodMk continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hflip 0 1

private theorem average_shift
    {Y : Type u} [TopologicalSpace Y] (q : C(ℝ × Y, ℝ))
    (hperiod : ∀ x : Y, Function.Periodic (fun t : ℝ => q (t,x)) 1)
    (r : ℝ) (x : Y) :
    (∫ t in (0 : ℝ)..1, q (t + r,x)) =
      ∫ t in (0 : ℝ)..1, q (t,x) := by
  calc
    (∫ t in (0 : ℝ)..1, q (t + r,x)) =
        ∫ t in r..r + 1, q (t,x) := by
      simpa only [zero_add, add_comm (1 : ℝ) r] using
        (intervalIntegral.integral_comp_add_right
          (fun t : ℝ => q (t,x)) (a := 0) (b := 1) r)
    _ = ∫ t in (0 : ℝ)..1, q (t,x) := by
      simpa only [zero_add] using (hperiod x).intervalIntegral_add_eq r 0

private theorem average_cocycle
    {Y : Type u} [TopologicalSpace Y] (ρ : ℝ → Y → Y)
    (q : C(ℝ × Y, ℝ))
    (hcocycle : ∀ t r : ℝ, ∀ x : Y,
      q (t,ρ r x) = q (t + r,x) - q (r,x))
    (hperiod : ∀ x : Y, Function.Periodic (fun t : ℝ => q (t,x)) 1) :
    ∀ r : ℝ, ∀ x : Y,
      (∫ t in (0 : ℝ)..1, q (t,ρ r x)) =
        (∫ t in (0 : ℝ)..1, q (t,x)) - q (r,x) := by
  intro r x
  have hshiftInt : IntervalIntegrable
      (fun t : ℝ => q (t + r,x)) volume 0 1 :=
    (q.continuous.comp
      ((continuous_id.add continuous_const).prodMk continuous_const)).intervalIntegrable 0 1
  have hconstInt : IntervalIntegrable
      (fun _t : ℝ => q (r,x)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  calc
    (∫ t in (0 : ℝ)..1, q (t,ρ r x)) =
        ∫ t in (0 : ℝ)..1, q (t + r,x) - q (r,x) := by
      apply intervalIntegral.integral_congr
      intro t _ht
      exact hcocycle t r x
    _ = (∫ t in (0 : ℝ)..1, q (t + r,x)) - q (r,x) := by
      simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
        intervalIntegral.integral_sub hshiftInt hconstInt
    _ = (∫ t in (0 : ℝ)..1, q (t,x)) - q (r,x) := by
      rw [average_shift q hperiod r x]

/-- Degree-one orbit maps have an actual continuous real correction whose
sum with the SAME given f is equivariant for the SAME given real action. -/
theorem exists_circle_equivariant_real_correction :
∀ (Y : Type u) [TopologicalSpace Y] (ρ : ℝ → Y → Y)
    (hρ : Continuous (fun tx : ℝ × Y => ρ tx.1 tx.2))
    (hzero : ∀ x : Y, ρ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x : Y, ρ (s + t) x = ρ s (ρ t x))
    (hone : ∀ x : Y, ρ 1 x = x)
    (f : C(Y, AddCircle (1 : ℝ)))
    (hDegree : ∀ x : Y, ∀ ell : C(unitInterval, ℝ),
      (∀ t : unitInterval, (ell t : AddCircle (1 : ℝ)) = f (ρ (t : ℝ) x)) →
      ell 1 - ell 0 = 1),
∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
  (∀ x : Y, g x = f x + (Q x : AddCircle (1 : ℝ))) ∧
  ∀ t : ℝ, ∀ x : Y, g (ρ t x) = (t : AddCircle (1 : ℝ)) + g x := by
  intro Y _ ρ hρ hzero hadd hone f hDegree
  have hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let D : C(ℝ × Y, AddCircle (1 : ℝ)) :=
    ⟨fun tx => f (ρ tx.1 tx.2) - f tx.2 - (tx.1 : AddCircle (1 : ℝ)),
      ((f.continuous.comp hρ).sub
        (f.continuous.comp continuous_snd)).sub
          (hp.continuous.comp continuous_fst)⟩
  have hD0 : ∀ x : Y, D (0,x) = 0 := by
    intro x
    change f (ρ 0 x) - f x - ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hzero x, AddCircle.coe_zero]
    abel
  obtain ⟨q,hqD,hq0⟩ := exists_normalized_real_circle_family_lift D hD0
  have hq : ∀ t : ℝ, ∀ x : Y,
      (q (t,x) : AddCircle (1 : ℝ)) =
        f (ρ t x) - f x - (t : AddCircle (1 : ℝ)) := by
    intro t x
    exact hqD (t,x)
  have hcocycle := defect_lift_cocycle ρ hadd f q hq hq0
  have hq1 := defect_lift_one_eq_zero ρ f q hq hq0 hDegree
  have hperiod := defect_lift_periodic ρ hone q hcocycle hq1
  let Q : C(Y, ℝ) :=
    ⟨fun x => ∫ t in (0 : ℝ)..1, q (t,x), average_continuous q⟩
  have hQ : ∀ t : ℝ, ∀ x : Y, Q (ρ t x) = Q x - q (t,x) :=
    average_cocycle ρ q hcocycle hperiod
  let g : C(Y, AddCircle (1 : ℝ)) :=
    ⟨fun x => f x + (Q x : AddCircle (1 : ℝ)),
      f.continuous.add (hp.continuous.comp Q.continuous)⟩
  refine ⟨Q,g,fun _x => rfl,?_⟩
  intro t x
  change f (ρ t x) + (Q (ρ t x) : AddCircle (1 : ℝ)) =
    (t : AddCircle (1 : ℝ)) + (f x + (Q x : AddCircle (1 : ℝ)))
  rw [hQ t x, AddCircle.coe_sub, hq t x]
  abel

end KnotHolonomy.ProofExecution20261021.Task0304CircleEquivariantAveraging
