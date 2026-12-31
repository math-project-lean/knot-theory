import ActualMirrorSignedDisk12.SignedImages

/-! Extended signed costs minimize over ALL actual representatives. Reflection
exchanges positive and auxiliary negative costs and preserves unsigned cost. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open ClaspNumber OrthogonalDiskTransport
open ActualTranEqualBoxAmbient12

/-- Auxiliary negative cost in precisely the fixed collared disk model. -/
def collaredNegativeClaspCost (k : Knot) : ℕ∞ :=
  leastCount (fun d : DiskWitness k => negativeDoublePointCount d.disk)

theorem negativeCost_le_of_disk {k : Knot} (K : Representative)
    (hK : mk K=k) (D : ImmersedDisk K) :
    collaredNegativeClaspCost k≤(negativeDoublePointCount D : ℕ∞) :=
  leastCount_le _ ⟨K,hK,D⟩

theorem le_negativeCost_iff (k : Knot) (n : ℕ∞) :
    n≤collaredNegativeClaspCost k ↔ ∀ K : Representative, mk K=k →
      ∀ D : ImmersedDisk K, n≤(negativeDoublePointCount D : ℕ∞) := by
  rw [collaredNegativeClaspCost,le_leastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K,hK,D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

theorem negativeCost_le_totalCost (k : Knot) :
    collaredNegativeClaspCost k≤collaredClaspCost k :=
  leastCount_mono _ _ (fun d => negativeDoublePointCount_le_total d.disk)

/-- An actual reflected disk witness, retaining the exact fixed mirror knot. -/
def reflectedWitness {k : Knot} (d : DiskWitness k) : DiskWitness (mirrorKnot k) where
  representative := mirrorRepresentative d.representative
  knot_eq := (mirrorKnot_mk d.representative).symm.trans (congrArg mirrorKnot d.knot_eq)
  disk := reflectedDisk d.disk

@[simp] theorem reflectedWitness_map {k : Knot} (d : DiskWitness k) :
    (reflectedWitness d).disk.map=reflection ∘ d.disk.map := reflectedDisk_map d.disk

@[simp] theorem reflectedWitness_positive {k : Knot} (d : DiskWitness k) :
    positiveDoublePointCount (reflectedWitness d).disk=negativeDoublePointCount d.disk :=
  reflectedDisk_positive d.disk

@[simp] theorem reflectedWitness_negative {k : Knot} (d : DiskWitness k) :
    negativeDoublePointCount (reflectedWitness d).disk=positiveDoublePointCount d.disk :=
  reflectedDisk_negative d.disk

@[simp] theorem reflectedWitness_total {k : Knot} (d : DiskWitness k) :
    totalDoublePointCount (reflectedWitness d).disk=totalDoublePointCount d.disk :=
  reflectedDisk_total d.disk

theorem positiveMirror_le_negative (k : Knot) :
    collaredPositiveClaspCost (mirrorKnot k)≤collaredNegativeClaspCost k := by
  apply (le_negativeCost_iff k _).mpr
  intro K hK D
  have hnew : mk (mirrorRepresentative K)=mirrorKnot k :=
    (mirrorKnot_mk K).symm.trans (congrArg mirrorKnot hK)
  simpa only [reflectedDisk_positive] using
    (positiveCost_le_of_disk (mirrorRepresentative K) hnew (reflectedDisk D))

theorem negativeMirror_le_positive (k : Knot) :
    collaredNegativeClaspCost (mirrorKnot k)≤collaredPositiveClaspCost k := by
  apply (le_positiveCost_iff k _).mpr
  intro K hK D
  have hnew : mk (mirrorRepresentative K)=mirrorKnot k :=
    (mirrorKnot_mk K).symm.trans (congrArg mirrorKnot hK)
  simpa only [reflectedDisk_negative] using
    (negativeCost_le_of_disk (mirrorRepresentative K) hnew (reflectedDisk D))

/-- Equality follows in both directions over the entire witness classes,
including empty classes; positive cost is not declared mirror-invariant. -/
theorem positiveCost_mirror (k : Knot) :
    collaredPositiveClaspCost (mirrorKnot k)=collaredNegativeClaspCost k := by
  apply le_antisymm (positiveMirror_le_negative k)
  simpa only [mirrorKnot_involutive k] using negativeMirror_le_positive (mirrorKnot k)

theorem negativeCost_mirror (k : Knot) :
    collaredNegativeClaspCost (mirrorKnot k)=collaredPositiveClaspCost k := by
  apply le_antisymm (negativeMirror_le_positive k)
  simpa only [mirrorKnot_involutive k] using positiveMirror_le_negative (mirrorKnot k)

theorem totalCost_mirror (k : Knot) :
    collaredClaspCost (mirrorKnot k)=collaredClaspCost k := by
  rw [← reflection_knot_exact]
  exact collaredClaspCost_transport reflection k

theorem diskWitness_nonempty_mirror_iff (k : Knot) :
    Nonempty (DiskWitness (mirrorKnot k)) ↔ Nonempty (DiskWitness k) := by
  constructor
  · rintro ⟨d⟩
    have h : Nonempty (DiskWitness (mirrorKnot (mirrorKnot k))) := ⟨reflectedWitness d⟩
    simpa only [mirrorKnot_involutive k] using h
  · rintro ⟨d⟩
    exact ⟨reflectedWitness d⟩

theorem negativeCost_ne_top_iff (k : Knot) :
    collaredNegativeClaspCost k≠⊤ ↔ Nonempty (DiskWitness k) :=
  leastCount_ne_top_iff _

theorem negativeCost_eq_top_iff (k : Knot) :
    collaredNegativeClaspCost k=⊤ ↔ IsEmpty (DiskWitness k) :=
  leastCount_eq_top_iff _

theorem negativeCost_le_nat_iff (k : Knot) (n : ℕ) :
    collaredNegativeClaspCost k≤(n : ℕ∞) ↔ ∃ K : Representative,
      ∃ _hK : mk K=k, ∃ D : ImmersedDisk K, negativeDoublePointCount D≤n := by
  rw [collaredNegativeClaspCost,leastCount_le_nat_iff]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d.representative,d.knot_eq,d.disk,hd⟩
  · rintro ⟨K,hK,D,hd⟩
    exact ⟨⟨K,hK,D⟩,hd⟩

theorem negativeCost_eq_nat_iff (k : Knot) (n : ℕ) :
    collaredNegativeClaspCost k=(n : ℕ∞) ↔
      (∃ d : DiskWitness k, negativeDoublePointCount d.disk=n) ∧
      ∀ d : DiskWitness k, n≤negativeDoublePointCount d.disk :=
  leastCount_eq_nat_iff _ n

theorem exists_negative_minimizer (k : Knot) (h : Nonempty (DiskWitness k)) :
    ∃ d : DiskWitness k, (negativeDoublePointCount d.disk : ℕ∞)=collaredNegativeClaspCost k :=
  exists_minimizer _ h

/-- The literal reflected map sends an actual negative minimizer to an actual
positive minimizer of the fixed mirror class. -/
theorem reflected_negative_minimizer {k : Knot} (d : DiskWitness k)
    (hd : (negativeDoublePointCount d.disk : ℕ∞)=collaredNegativeClaspCost k) :
    (positiveDoublePointCount (reflectedWitness d).disk : ℕ∞)=
      collaredPositiveClaspCost (mirrorKnot k) := by
  rw [reflectedWitness_positive,positiveCost_mirror]
  exact hd

theorem reflected_positive_minimizer {k : Knot} (d : DiskWitness k)
    (hd : (positiveDoublePointCount d.disk : ℕ∞)=collaredPositiveClaspCost k) :
    (negativeDoublePointCount (reflectedWitness d).disk : ℕ∞)=
      collaredNegativeClaspCost (mirrorKnot k) := by
  rw [reflectedWitness_negative,negativeCost_mirror]
  exact hd

theorem reflected_total_minimizer {k : Knot} (d : DiskWitness k)
    (hd : (totalDoublePointCount d.disk : ℕ∞)=collaredClaspCost k) :
    (totalDoublePointCount (reflectedWitness d).disk : ℕ∞)=collaredClaspCost (mirrorKnot k) := by
  rw [reflectedWitness_total,totalCost_mirror]
  exact hd

/-- Precisely the missing lower input for the positive cost of a mirror. -/
theorem le_positiveMirror_iff (k : Knot) (n : ℕ∞) :
    n≤collaredPositiveClaspCost (mirrorKnot k) ↔ ∀ K : Representative, mk K=k →
      ∀ D : ImmersedDisk K, n≤(negativeDoublePointCount D : ℕ∞) := by
  rw [positiveCost_mirror,le_negativeCost_iff]

end ActualMirrorSignedDisk12