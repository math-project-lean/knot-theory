import SmoothColumn
import CutPacket
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1300000
open Set Filter Topology
open scoped ContDiff
namespace Knot036.Gaussian

variable {Y : Type*} [TopologicalSpace Y]

/-- A finite linear combination of fixed polynomials with continuous coefficients.
No topology on all multivariate polynomials is needed. -/
inductive ParamPoly (U : Set Y) : (Y → Poly) → Prop where
  | const (p : Poly) : ParamPoly U (fun _ => p)
  | add {p q : Y → Poly} (hp : ParamPoly U p) (hq : ParamPoly U q) :
      ParamPoly U (fun y => p y + q y)
  | scale {p : Y → Poly} (hp : ParamPoly U p) {a : Y → ℝ} (ha : ContinuousOn a U) :
      ParamPoly U (fun y => a y • p y)

namespace ParamPoly
variable {U : Set Y} {p q : Y → Poly}

theorem mono (hp : ParamPoly U p) {K : Set Y} (h : K ⊆ U) : ParamPoly K p := by
  induction hp with
  | const t => exact .const t
  | add _ _ i j => exact i.add j
  | scale _ ha i => exact i.scale (ha.mono h)

theorem sum {I : Type*} (s : Finset I) (p : I → Y → Poly) (h : ∀ i ∈ s, ParamPoly U (p i)) :
    ParamPoly U (fun y => ∑ i ∈ s, p i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (ParamPoly.const (U:=U) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem constant_smul (hp : ParamPoly U p) (r : ℝ) : ParamPoly U (fun y => r • p y) :=
  hp.scale continuousOn_const

theorem neg (hp : ParamPoly U p) : ParamPoly U (fun y => -p y) := by
  simpa only [neg_one_smul] using hp.constant_smul (-1)

theorem sub (hp : ParamPoly U p) (hq : ParamPoly U q) : ParamPoly U (fun y => p y - q y) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem mul (hp : ParamPoly U p) (hq : ParamPoly U q) : ParamPoly U (fun y => p y * q y) := by
  induction hp with
  | const r =>
    induction hq with
    | const s => exact .const _
    | add _ _ i j =>
      simp only [mul_add]
      exact i.add j
    | scale _ ha i =>
      simp only [Algebra.mul_smul_comm]
      exact i.scale ha
  | add _ _ i j =>
    simp only [add_mul]
    exact i.add j
  | scale _ ha i =>
    simp only [smul_mul_assoc]
    exact i.scale ha

theorem gradient (hp : ParamPoly U p) (j : Fin 4) : ParamPoly U (fun y => grad j (p y)) := by
  induction hp with
  | const r => exact .const _
  | @add p q _ _ i k =>
    have he (y : Y) : grad j (p y + q y) = grad j (p y) + grad j (q y) := by
      simp only [grad,map_add,mul_add,smul_add]
      abel
    simp only [he]
    exact i.add k
  | @scale p _ a ha i =>
    have he (y : Y) : grad j (a y • p y) = a y • grad j (p y) := by
      simp only [grad, Derivation.map_smul, Algebra.mul_smul_comm,smul_sub]
      rw [smul_comm ((1:ℝ) / 2) (a y)]
    simp only [he]
    exact i.scale ha

theorem solve (hp : ParamPoly U p) (m : ℕ) (hm : 0 < m) :
    ∃ q : Y → Poly, ParamPoly U q ∧ ∀ y, transport m (q y) = p y := by
  induction hp with
  | const t =>
    obtain ⟨v,hv⟩ := transport_surjective m hm t
    exact ⟨_, .const v, fun _ => hv⟩
  | add _ _ i j =>
    obtain ⟨v,hv,ev⟩ := i
    obtain ⟨w,hw,ew⟩ := j
    exact ⟨_, hv.add hw, fun y => (transport_add m _ _).trans (congrArg₂ (· + ·) (ev y) (ew y))⟩
  | scale _ ha i =>
    obtain ⟨v,hv,ev⟩ := i
    exact ⟨_, hv.scale ha, fun y => by rw [transport_smul,ev]⟩

end ParamPoly
#print axioms ParamPoly
#print axioms ParamPoly.mono
#print axioms ParamPoly.sum
#print axioms ParamPoly.constant_smul
#print axioms ParamPoly.neg
#print axioms ParamPoly.sub
#print axioms ParamPoly.mul
#print axioms ParamPoly.gradient
#print axioms ParamPoly.solve
end Knot036.Gaussian
end
