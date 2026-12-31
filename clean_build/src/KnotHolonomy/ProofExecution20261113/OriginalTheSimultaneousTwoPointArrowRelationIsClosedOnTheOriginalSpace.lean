import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

noncomputable section
open Set Function Filter TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open scoped _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace

universe u

theorem the_simultaneous_two_point_arrow_relation_is_closed_on_the_original_space :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    let Pair := fun a b c d : S.Configuration =>
      ∃ u : S.Gauge, weakArrow S u a b ∧ weakArrow S u c d
    IsClosed {p : (S.Configuration × S.Configuration) × (S.Configuration × S.Configuration) |
      Pair p.1.1 p.1.2 p.2.1 p.2.2} ∧
    ∀ (X : Type) [TopologicalSpace X] (incl : X → S.Configuration), Continuous incl →
      let Both := fun f : X → X => ∀ x y, Pair (incl x) (incl (f x)) (incl y) (incl (f y))
      IsClosed {f : X → X | Both f} ∧
      ∀ (f : ℕ → X → X) (g : X → X), (∀ n, Both (f n)) →
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Both g := by
  classical
  intro K disk ν omega S hGeom hM Pair
  obtain ⟨_,_,_,hex⟩ :=
    the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair S hGeom hM
  let R : Set ((S.Configuration × S.Configuration) × (S.Configuration × S.Configuration)) :=
    {p | Pair p.1.1 p.1.2 p.2.1 p.2.2}
  have hR : IsClosed R := by
    apply isSeqClosed_iff_isClosed.mp
    intro p q hp ht
    have hw : ∀ n, ∃ u : S.Gauge,
        weakArrow S u (p n).1.1 (p n).1.2 ∧ weakArrow S u (p n).2.1 (p n).2.2 := hp
    choose w h₁ h₂ using hw
    obtain ⟨φ,hφ,z,_,hz,pass⟩ :=
      hex w (fun n => (p n).1.1) (fun n => (p n).1.2) q.1.1 q.1.2
        h₁ ht.fst_nhds.fst_nhds ht.fst_nhds.snd_nhds
    exact ⟨z,hz,pass (fun n => (p (φ n)).2.1) (fun n => (p (φ n)).2.2)
      q.2.1 q.2.2 (fun n => h₂ (φ n))
      (ht.snd_nhds.fst_nhds.comp hφ.tendsto_atTop)
      (ht.snd_nhds.snd_nhds.comp hφ.tendsto_atTop)⟩
  refine ⟨hR,?_⟩
  intro X inst incl hi Both
  let ev := fun (x : X) (f : X → X) => (incl x, incl (f x))
  have hev (x : X) : Continuous (ev x) := by
    have h : Continuous (fun f : X → X => f x) := continuous_apply x
    exact continuous_const.prodMk (hi.comp h)
  have hB : IsClosed {f : X → X | Both f} := by
    have heq : {f : X → X | Both f} =
        ⋂ x : X, ⋂ y : X, (fun f : X → X => (ev x f,ev y f)) ⁻¹' R := by
      ext f
      constructor
      · intro hf
        exact mem_iInter.mpr fun x => mem_iInter.mpr fun y => hf x y
      · intro hf x y
        exact mem_iInter.mp (mem_iInter.mp hf x) y
    rw [heq]
    exact isClosed_iInter (fun x => isClosed_iInter (fun y =>
      hR.preimage ((hev x).prodMk (hev y))))
  refine ⟨hB,?_⟩
  intro f g hf ht
  have htg : Tendsto f atTop (𝓝 g) := tendsto_pi_nhds.mpr ht
  exact hB.mem_of_tendsto htg (Eventually.of_forall hf)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    let Pair := fun a b c d : S.Configuration =>
      ∃ u : S.Gauge, weakArrow S u a b ∧ weakArrow S u c d
    IsClosed {p : (S.Configuration × S.Configuration) × (S.Configuration × S.Configuration) |
      Pair p.1.1 p.1.2 p.2.1 p.2.2} ∧
    ∀ (X : Type) [TopologicalSpace X] (incl : X → S.Configuration), Continuous incl →
      let Both := fun f : X → X => ∀ x y, Pair (incl x) (incl (f x)) (incl y) (incl (f y))
      IsClosed {f : X → X | Both f} ∧
      ∀ (f : ℕ → X → X) (g : X → X), (∀ n, Both (f n)) →
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Both g := the_simultaneous_two_point_arrow_relation_is_closed_on_the_original_space.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace
