import KnotHolonomy.ContractRevision20261031.FixedContinuousThreeRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
One literal three-coordinate potential calculation. Continuous coefficients
and their finite rectangle identities suffice for exact coordinate
increments. No derivative of the coefficients is assumed or taken. This is
the local step used by the actual boundary representative, not a global
de Rham or Hodge theorem. SOURCE_ONLY pending native and axiom checks.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.FixedContinuousBoxPotential

abbrev ThreeCoordinates := Fin 3 → ℝ

def coordinateBox (lo hi : ThreeCoordinates) : Set ThreeCoordinates :=
  {p | ∀ i, p i ∈ Ioo (lo i) (hi i)}

@[simp] theorem vector_mem_coordinateBox (lo hi : ThreeCoordinates) (x y z : ℝ) :
    ![x,y,z] ∈ coordinateBox lo hi ↔
      x ∈ Ioo (lo 0) (hi 0) ∧ y ∈ Ioo (lo 1) (hi 1) ∧ z ∈ Ioo (lo 2) (hi 2) := by
  simp [coordinateBox,Fin.forall_fin_succ]

private theorem line0_intervalIntegrable
    (lo hi : ThreeCoordinates) (f : ThreeCoordinates → ℝ)
    (hf : ContinuousOn f (coordinateBox lo hi)) (y z a b : ℝ)
    (hy : y ∈ Ioo (lo 1) (hi 1)) (hz : z ∈ Ioo (lo 2) (hi 2))
    (ha : a ∈ Ioo (lo 0) (hi 0)) (hb : b ∈ Ioo (lo 0) (hi 0)) :
    IntervalIntegrable (fun t => f ![t,y,z]) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hf.comp (show ContinuousOn (fun t : ℝ => ![t,y,z]) (uIcc a b) from
    (by fun_prop : Continuous (fun t : ℝ => ![t,y,z])).continuousOn)
  intro t ht
  exact (vector_mem_coordinateBox lo hi t y z).mpr
    ⟨ordConnected_Ioo.uIcc_subset ha hb ht,hy,hz⟩

private theorem line1_intervalIntegrable
    (lo hi : ThreeCoordinates) (f : ThreeCoordinates → ℝ)
    (hf : ContinuousOn f (coordinateBox lo hi)) (x z a b : ℝ)
    (hx : x ∈ Ioo (lo 0) (hi 0)) (hz : z ∈ Ioo (lo 2) (hi 2))
    (ha : a ∈ Ioo (lo 1) (hi 1)) (hb : b ∈ Ioo (lo 1) (hi 1)) :
    IntervalIntegrable (fun t => f ![x,t,z]) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hf.comp (show ContinuousOn (fun t : ℝ => ![x,t,z]) (uIcc a b) from
    (by fun_prop : Continuous (fun t : ℝ => ![x,t,z])).continuousOn)
  intro t ht
  exact (vector_mem_coordinateBox lo hi x t z).mpr
    ⟨hx,ordConnected_Ioo.uIcc_subset ha hb ht,hz⟩

private theorem line2_intervalIntegrable
    (lo hi : ThreeCoordinates) (f : ThreeCoordinates → ℝ)
    (hf : ContinuousOn f (coordinateBox lo hi)) (x y a b : ℝ)
    (hx : x ∈ Ioo (lo 0) (hi 0)) (hy : y ∈ Ioo (lo 1) (hi 1))
    (ha : a ∈ Ioo (lo 2) (hi 2)) (hb : b ∈ Ioo (lo 2) (hi 2)) :
    IntervalIntegrable (fun t => f ![x,y,t]) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hf.comp (show ContinuousOn (fun t : ℝ => ![x,y,t]) (uIcc a b) from
    (by fun_prop : Continuous (fun t : ℝ => ![x,y,t])).continuousOn)
  intro t ht
  exact (vector_mem_coordinateBox lo hi x y t).mpr
    ⟨hx,hy,ordConnected_Ioo.uIcc_subset ha hb ht⟩

def BoxRectangles (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ) : Prop :=
  (∀ x0 x1 y0 y1 z,
    x0 ∈ Ioo (lo 0) (hi 0) → x1 ∈ Ioo (lo 0) (hi 0) →
    y0 ∈ Ioo (lo 1) (hi 1) → y1 ∈ Ioo (lo 1) (hi 1) → z ∈ Ioo (lo 2) (hi 2) →
    (∫ t in y0..y1, u 1 ![x1,t,z]-u 1 ![x0,t,z]) =
      ∫ t in x0..x1, u 0 ![t,y1,z]-u 0 ![t,y0,z]) ∧
  (∀ x0 x1 y z0 z1,
    x0 ∈ Ioo (lo 0) (hi 0) → x1 ∈ Ioo (lo 0) (hi 0) → y ∈ Ioo (lo 1) (hi 1) →
    z0 ∈ Ioo (lo 2) (hi 2) → z1 ∈ Ioo (lo 2) (hi 2) →
    (∫ t in z0..z1, u 2 ![x1,y,t]-u 2 ![x0,y,t]) =
      ∫ t in x0..x1, u 0 ![t,y,z1]-u 0 ![t,y,z0]) ∧
  (∀ x y0 y1 z0 z1,
    x ∈ Ioo (lo 0) (hi 0) → y0 ∈ Ioo (lo 1) (hi 1) → y1 ∈ Ioo (lo 1) (hi 1) →
    z0 ∈ Ioo (lo 2) (hi 2) → z1 ∈ Ioo (lo 2) (hi 2) →
    (∫ t in z0..z1, u 2 ![x,y1,t]-u 2 ![x,y0,t]) =
      ∫ t in y0..y1, u 1 ![x,t,z1]-u 1 ![x,t,z0])

def orderedPotential (u : Fin 3 → ThreeCoordinates → ℝ) (c p : ThreeCoordinates) : ℝ :=
  (∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
    (∫ t in c 1..p 1, u 1 ![p 0,t,c 2]) +
    (∫ t in c 2..p 2, u 2 ![p 0,p 1,t])

@[simp] theorem orderedPotential_base (u : Fin 3 → ThreeCoordinates → ℝ)
    (c : ThreeCoordinates) : orderedPotential u c c = 0 := by
  simp [orderedPotential]

theorem orderedPotential_increment_two
    (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi))
    (c p : ThreeCoordinates) (hc : c ∈ coordinateBox lo hi) (hp : p ∈ coordinateBox lo hi)
    (v : ℝ) (hv : v ∈ Ioo (lo 2) (hi 2)) :
    orderedPotential u c (update p 2 v)-orderedPotential u c p =
      ∫ t in p 2..v, u 2 ![p 0,p 1,t] := by
  have ha := line2_intervalIntegrable lo hi (u 2) (hu 2) (p 0) (p 1) (c 2) v
    (hp 0) (hp 1) (hc 2) hv
  have hb := line2_intervalIntegrable lo hi (u 2) (hu 2) (p 0) (p 1) (c 2) (p 2)
    (hp 0) (hp 1) (hc 2) (hp 2)
  have h := intervalIntegral.integral_interval_sub_left ha hb
  change ((∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..p 1, u 1 ![p 0,t,c 2]) + (∫ t in c 2..v, u 2 ![p 0,p 1,t])) -
    ((∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..p 1, u 1 ![p 0,t,c 2]) + (∫ t in c 2..p 2, u 2 ![p 0,p 1,t])) = _
  linarith

theorem orderedPotential_increment_one
    (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi)) (hr : BoxRectangles lo hi u)
    (c p : ThreeCoordinates) (hc : c ∈ coordinateBox lo hi) (hp : p ∈ coordinateBox lo hi)
    (v : ℝ) (hv : v ∈ Ioo (lo 1) (hi 1)) :
    orderedPotential u c (update p 1 v)-orderedPotential u c p =
      ∫ t in p 1..v, u 1 ![p 0,t,p 2] := by
  have hbase := intervalIntegral.integral_interval_sub_left
    (line1_intervalIntegrable lo hi (u 1) (hu 1) (p 0) (c 2) (c 1) v
      (hp 0) (hc 2) (hc 1) hv)
    (line1_intervalIntegrable lo hi (u 1) (hu 1) (p 0) (c 2) (c 1) (p 1)
      (hp 0) (hc 2) (hc 1) (hp 1))
  have hrectangle := hr.2.2 (p 0) (p 1) v (c 2) (p 2)
    (hp 0) (hp 1) hv (hc 2) (hp 2)
  rw [intervalIntegral.integral_sub
    (line2_intervalIntegrable lo hi (u 2) (hu 2) (p 0) v (c 2) (p 2)
      (hp 0) hv (hc 2) (hp 2))
    (line2_intervalIntegrable lo hi (u 2) (hu 2) (p 0) (p 1) (c 2) (p 2)
      (hp 0) (hp 1) (hc 2) (hp 2)),
    intervalIntegral.integral_sub
    (line1_intervalIntegrable lo hi (u 1) (hu 1) (p 0) (p 2) (p 1) v
      (hp 0) (hp 2) (hp 1) hv)
    (line1_intervalIntegrable lo hi (u 1) (hu 1) (p 0) (c 2) (p 1) v
      (hp 0) (hc 2) (hp 1) hv)] at hrectangle
  change ((∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..v, u 1 ![p 0,t,c 2]) + (∫ t in c 2..p 2, u 2 ![p 0,v,t])) -
    ((∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..p 1, u 1 ![p 0,t,c 2]) + (∫ t in c 2..p 2, u 2 ![p 0,p 1,t])) = _
  linarith

theorem orderedPotential_increment_zero
    (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi)) (hr : BoxRectangles lo hi u)
    (c p : ThreeCoordinates) (hc : c ∈ coordinateBox lo hi) (hp : p ∈ coordinateBox lo hi)
    (v : ℝ) (hv : v ∈ Ioo (lo 0) (hi 0)) :
    orderedPotential u c (update p 0 v)-orderedPotential u c p =
      ∫ t in p 0..v, u 0 ![t,p 1,p 2] := by
  have hbase := intervalIntegral.integral_interval_sub_left
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (c 1) (c 2) (c 0) v
      (hc 1) (hc 2) (hc 0) hv)
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (c 1) (c 2) (c 0) (p 0)
      (hc 1) (hc 2) (hc 0) (hp 0))
  have h01 := hr.1 (p 0) v (c 1) (p 1) (c 2) (hp 0) hv (hc 1) (hp 1) (hc 2)
  rw [intervalIntegral.integral_sub
    (line1_intervalIntegrable lo hi (u 1) (hu 1) v (c 2) (c 1) (p 1)
      hv (hc 2) (hc 1) (hp 1))
    (line1_intervalIntegrable lo hi (u 1) (hu 1) (p 0) (c 2) (c 1) (p 1)
      (hp 0) (hc 2) (hc 1) (hp 1)),
    intervalIntegral.integral_sub
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (p 1) (c 2) (p 0) v
      (hp 1) (hc 2) (hp 0) hv)
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (c 1) (c 2) (p 0) v
      (hc 1) (hc 2) (hp 0) hv)] at h01
  have h02 := hr.2.1 (p 0) v (p 1) (c 2) (p 2) (hp 0) hv (hp 1) (hc 2) (hp 2)
  rw [intervalIntegral.integral_sub
    (line2_intervalIntegrable lo hi (u 2) (hu 2) v (p 1) (c 2) (p 2)
      hv (hp 1) (hc 2) (hp 2))
    (line2_intervalIntegrable lo hi (u 2) (hu 2) (p 0) (p 1) (c 2) (p 2)
      (hp 0) (hp 1) (hc 2) (hp 2)),
    intervalIntegral.integral_sub
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (p 1) (p 2) (p 0) v
      (hp 1) (hp 2) (hp 0) hv)
    (line0_intervalIntegrable lo hi (u 0) (hu 0) (p 1) (c 2) (p 0) v
      (hp 1) (hc 2) (hp 0) hv)] at h02
  change ((∫ t in c 0..v, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..p 1, u 1 ![v,t,c 2]) + (∫ t in c 2..p 2, u 2 ![v,p 1,t])) -
    ((∫ t in c 0..p 0, u 0 ![t,c 1,c 2]) +
      (∫ t in c 1..p 1, u 1 ![p 0,t,c 2]) + (∫ t in c 2..p 2, u 2 ![p 0,p 1,t])) = _
  linarith

theorem orderedPotential_coordinate_increment
    (lo hi : ThreeCoordinates) (u : Fin 3 → ThreeCoordinates → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (coordinateBox lo hi)) (hr : BoxRectangles lo hi u)
    (c p : ThreeCoordinates) (hc : c ∈ coordinateBox lo hi) (hp : p ∈ coordinateBox lo hi)
    (i : Fin 3) (v : ℝ) (hv : v ∈ Ioo (lo i) (hi i)) :
    orderedPotential u c (update p i v)-orderedPotential u c p =
      ∫ t in p i..v, u i (update p i t) := by
  fin_cases i
  · change orderedPotential u c (update p 0 v)-orderedPotential u c p =
      ∫ t in p 0..v, u 0 (update p 0 t)
    apply (orderedPotential_increment_zero lo hi u hu hr c p hc hp v hv).trans
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (u (0 : Fin 3))
    change ![t,p 1,p 2] = update p 0 t
    ext j; fin_cases j <;> rfl
  · change orderedPotential u c (update p 1 v)-orderedPotential u c p =
      ∫ t in p 1..v, u 1 (update p 1 t)
    apply (orderedPotential_increment_one lo hi u hu hr c p hc hp v hv).trans
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (u (1 : Fin 3))
    change ![p 0,t,p 2] = update p 1 t
    ext j; fin_cases j <;> rfl
  · change orderedPotential u c (update p 2 v)-orderedPotential u c p =
      ∫ t in p 2..v, u 2 (update p 2 t)
    apply (orderedPotential_increment_two lo hi u hu c p hc hp v hv).trans
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (u (2 : Fin 3))
    change ![p 0,p 1,t] = update p 2 t
    ext j; fin_cases j <;> rfl

#print axioms vector_mem_coordinateBox
#print axioms line0_intervalIntegrable
#print axioms line1_intervalIntegrable
#print axioms line2_intervalIntegrable
#print axioms orderedPotential_base
#print axioms orderedPotential_increment_two
#print axioms orderedPotential_increment_one
#print axioms orderedPotential_increment_zero
#print axioms orderedPotential_coordinate_increment
end KnotHolonomy.ContractRevision20261031.FixedContinuousBoxPotential
end
