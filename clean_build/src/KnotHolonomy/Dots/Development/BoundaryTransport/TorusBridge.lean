import KnotHolonomy.Dots.Development.BoundaryTransport.Descent
import KnotHolonomy.Topology.CircleFundamentalGroup
import KnotHolonomy.Family.KnotBoundaryTorus

/-!
# Topological bridge to the actual framed boundary torus

The plane lattice quotient receives its genuine quotient topology. Its first
coordinate maps to the actual meridian circle and its second to the actual
framed-longitude circle. This coordinate identification does not identify the
chosen framing with a preferred longitude and does not descend a smooth
connection or establish an exterior flat connection.
-/
noncomputable section
open Function Topology
namespace KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus

instance periodicBaseTopology : TopologicalSpace PeriodicBase := inferInstanceAs
  (TopologicalSpace (Quotient (translationSetoid deckEmbedding)))

/-- Coordinate swap required by the fixed actual boundary parameterization. -/
def planeToTorus (p : Plane) : TorusSource := (Circle.exp p.2, Circle.exp p.1)

theorem planeToTorus_continuous : Continuous planeToTorus :=
  (Circle.exp.continuous.comp continuous_snd).prodMk
    (Circle.exp.continuous.comp continuous_fst)

theorem planeToTorus_surjective : Surjective planeToTorus := by
  rintro ⟨s, z⟩
  obtain ⟨x, hx⟩ := Circle.exp_surjective z
  obtain ⟨y, hy⟩ := Circle.exp_surjective s
  exact ⟨(x, y), Prod.ext hy hx⟩

/-- Equality in the actual torus is exactly the frozen plane lattice relation. -/
theorem planeToTorus_eq_iff (p q : Plane) :
    planeToTorus p = planeToTorus q ↔ (translationSetoid deckEmbedding).r p q := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd h.symm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h.symm)
    refine ⟨(m, n), Prod.ext ?_ ?_⟩
    · simpa [deckEmbedding, mul_comm] using hm
    · simpa [deckEmbedding, mul_comm] using hn
  · rintro ⟨⟨m, n⟩, rfl⟩
    apply Prod.ext <;> apply Eq.symm <;> apply Circle.exp_eq_exp.mpr
    · exact ⟨n, by simp [deckEmbedding, mul_comm]⟩
    · exact ⟨m, by simp [deckEmbedding, mul_comm]⟩

def quotientToTorus : PeriodicBase → TorusSource :=
  Quotient.lift planeToTorus (fun p q h => (planeToTorus_eq_iff p q).mpr h)

@[simp] theorem quotientToTorus_project (p : Plane) :
    quotientToTorus (project p) = planeToTorus p := rfl

theorem quotientToTorus_bijective : Bijective quotientToTorus := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h p =>
      induction y using Quotient.inductionOn with | h q =>
        intro h
        exact Quotient.sound ((planeToTorus_eq_iff p q).mp h)
  · intro z
    obtain ⟨p, hp⟩ := planeToTorus_surjective z
    exact ⟨project p, hp⟩

theorem project_continuous : Continuous project := continuous_quotient_mk'

theorem quotientToTorus_continuous : Continuous quotientToTorus :=
  continuous_quot_lift _ planeToTorus_continuous

theorem planeToTorus_isOpenMap : IsOpenMap planeToTorus := by
  exact (Circle.isCoveringMap_exp.isOpenMap.prodMap
    Circle.isCoveringMap_exp.isOpenMap).comp (Homeomorph.prodComm ℝ ℝ).isOpenMap

theorem planeToTorus_isQuotientMap : IsQuotientMap planeToTorus :=
  planeToTorus_isOpenMap.isQuotientMap planeToTorus_continuous planeToTorus_surjective

/-- Homeomorphism for the quotient topology, with the actual coordinate order. -/
def quotientTorusHomeomorph : PeriodicBase ≃ₜ TorusSource where
  toEquiv := Equiv.ofBijective quotientToTorus quotientToTorus_bijective
  continuous_toFun := quotientToTorus_continuous
  continuous_invFun := by
    apply planeToTorus_isQuotientMap.continuous_iff.mpr
    convert project_continuous using 1
    funext p
    exact (Equiv.ofBijective quotientToTorus quotientToTorus_bijective).injective
      (by simp)

@[simp] theorem quotientTorusHomeomorph_project (p : Plane) :
    quotientTorusHomeomorph (project p) = (Circle.exp p.2, Circle.exp p.1) := rfl

end KnotHolonomy.Dots.Development.BoundaryTransport
