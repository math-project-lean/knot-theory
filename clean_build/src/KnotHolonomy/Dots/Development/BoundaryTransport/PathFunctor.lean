import KnotHolonomy.Dots.Development.BoundaryTransport.TorusPaths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! Transport of actual continuous paths respects the native path homotopy
quotient. The resulting functor acts on the canonical SU(2) fibers by left
multiplication. All coordinates remain those of the chosen framed torus;
no preferred longitude, faithful holonomy, or exterior extension is asserted. -/
noncomputable section
open Function Topology unitInterval CategoryTheory
namespace KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus

/-- The previously constructed covering lift as a native Mathlib path. -/
def liftedTorusPath {x y : TorusSource} (γ : Path x y) (p : Plane)
    (hp : x = planeToTorus p) : Path p (liftTorusPath γ p (γ.source.trans hp) 1) where
  toContinuousMap := liftTorusPath γ p (γ.source.trans hp)
  source' := liftTorusPath_zero ..
  target' := rfl

theorem liftedTorusPath_projects {x y : TorusSource} (γ : Path x y) (p : Plane)
    (hp : x = planeToTorus p) (t : I) :
    planeToTorus (liftedTorusPath γ p hp t) = γ t :=
  liftTorusPath_projects γ p (γ.source.trans hp) t

/-- Homotopies relative to endpoints have the same lifted endpoint, by the
actual circle covering homotopy lifting theorem in each swapped coordinate. -/
theorem liftTorusPath_endpoint_homotopic {x y : TorusSource} {γ η : Path x y}
    (h : γ.Homotopic η) (p : Plane) (hp : x = planeToTorus p) :
    liftTorusPath γ p (γ.source.trans hp) 1 =
      liftTorusPath η p (η.source.trans hp) 1 := by
  apply Prod.ext
  · exact Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (h.map (ContinuousMap.snd : C(TorusSource, Circle))) p.1 _ _
  · exact Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (h.map (ContinuousMap.fst : C(TorusSource, Circle))) p.2 _ _

theorem actualTorusArrow_homotopic {x y : TorusSource} {γ η : Path x y}
    (h : γ.Homotopic η) : actualTorusArrow γ = actualTorusArrow η := by
  obtain ⟨p, hp⟩ := planeToTorus_surjective x
  rw [actualTorusArrow_eq γ p (γ.source.trans hp.symm),
    actualTorusArrow_eq η p (η.source.trans hp.symm)]
  unfold torusPathArrow
  rw [liftTorusPath_endpoint_homotopic h p hp.symm]

theorem actualTorusTransport_homotopic (ω v : ℝ) {x y : TorusSource}
    {γ η : Path x y} (h : γ.Homotopic η) :
    actualTorusTransport ω v γ = actualTorusTransport ω v η :=
  congrArg (descendedTransport ω v) (actualTorusArrow_homotopic h)

@[simp] theorem actualTorusArrow_refl (p : Plane) :
    actualTorusArrow (Path.refl (planeToTorus p)) = liftedArrow p p := by
  exact actualTorusArrow_of_lift _ (ContinuousMap.const I p) (fun _ => rfl)

@[simp] theorem actualTorusTransport_refl (ω v : ℝ) (x : TorusSource) :
    actualTorusTransport ω v (Path.refl x) = 1 := by
  obtain ⟨p, rfl⟩ := planeToTorus_surjective x
  simp [actualTorusTransport]

/-- Reversing an actual path reverses the endpoints of any genuine lift. -/
theorem actualTorusArrow_symm_of_lift {x y : TorusSource} (γ : Path x y)
    {p q : Plane} (δ : Path p q) (hδ : ∀ t, planeToTorus (δ t) = γ t) :
    actualTorusArrow γ.symm = liftedArrow q p := by
  simpa using actualTorusArrow_of_lift γ.symm δ.symm.toContinuousMap
    (fun t => hδ (unitInterval.symm t))

/-- Concatenation uses one matched intermediate lifted endpoint. -/
theorem actualTorusArrow_trans_of_lifts {x y z : TorusSource}
    (γ : Path x y) (η : Path y z) {p q r : Plane}
    (δ : Path p q) (ε : Path q r)
    (hδ : ∀ t, planeToTorus (δ t) = γ t)
    (hε : ∀ t, planeToTorus (ε t) = η t) :
    actualTorusArrow (γ.trans η) = liftedArrow p r := by
  have h : ∀ t, planeToTorus ((δ.trans ε) t) = (γ.trans η) t := by
    intro t
    simp only [Path.trans_apply]
    split_ifs <;> simp only [hδ, hε]
  simpa using actualTorusArrow_of_lift (γ.trans η) (δ.trans ε).toContinuousMap h

theorem actualTorusTransport_trans (ω v : ℝ) {x y z : TorusSource}
    (γ : Path x y) (η : Path y z) :
    actualTorusTransport ω v (γ.trans η) =
      actualTorusTransport ω v η * actualTorusTransport ω v γ := by
  obtain ⟨p, hp⟩ := planeToTorus_surjective x
  let δ := liftedTorusPath γ p hp.symm
  have hδ := liftedTorusPath_projects γ p hp.symm
  let q := liftTorusPath γ p (γ.source.trans hp.symm) 1
  have hq : y = planeToTorus q := γ.target.symm.trans (hδ 1).symm
  let ε := liftedTorusPath η q hq
  have hε := liftedTorusPath_projects η q hq
  unfold actualTorusTransport
  rw [actualTorusArrow_trans_of_lifts γ η δ ε hδ hε,
    actualTorusArrow_of_lift γ δ.toContinuousMap hδ,
    actualTorusArrow_of_lift η ε.toContinuousMap hε]
  change descendedTransport ω v (liftedArrow p (ε 1)) =
    descendedTransport ω v (liftedArrow (ε 0) (ε 1)) *
    descendedTransport ω v (liftedArrow (δ 0) (δ 1))
  rw [ε.source, δ.source]
  exact (descendedTransport_comp ω v p q (ε 1)).symm

theorem actualTorusTransport_symm (ω v : ℝ) {x y : TorusSource} (γ : Path x y) :
    actualTorusTransport ω v γ.symm = (actualTorusTransport ω v γ)⁻¹ := by
  have h := actualTorusTransport_homotopic ω v (Path.Homotopic.trans_symm γ)
  rw [actualTorusTransport_trans, actualTorusTransport_refl] at h
  exact mul_eq_one_iff_eq_inv.mp h

/-- Reversal on winding-retaining arrows is well-defined on the simultaneous
lattice quotient. -/
def reverseArrow : TransportArrow → TransportArrow := Quotient.lift
  (fun a : Plane × Plane => liftedArrow a.2 a.1)
  (by
    rintro a b ⟨k, rfl⟩
    exact (liftedArrow_deck a.2 a.1 k).symm)

@[simp] theorem reverseArrow_liftedArrow (p q : Plane) :
    reverseArrow (liftedArrow p q) = liftedArrow q p := rfl

theorem actualTorusArrow_symm {x y : TorusSource} (γ : Path x y) :
    actualTorusArrow γ.symm = reverseArrow (actualTorusArrow γ) := by
  obtain ⟨p, hp⟩ := planeToTorus_surjective x
  let δ := liftedTorusPath γ p hp.symm
  have hδ := liftedTorusPath_projects γ p hp.symm
  rw [actualTorusArrow_symm_of_lift γ δ hδ,
    actualTorusArrow_of_lift γ δ.toContinuousMap hδ]
  change liftedArrow (δ 1) p = liftedArrow (δ 1) (δ 0)
  rw [δ.source]

/-- The winding-retaining arrow itself descends through native path homotopy. -/
def homotopyArrow {x y : TorusSource} (γ : Path.Homotopic.Quotient x y) : TransportArrow :=
  γ.lift (fun γ : Path x y => actualTorusArrow γ)
    (fun _ _ h => actualTorusArrow_homotopic h)

@[simp] theorem homotopyArrow_mk {x y : TorusSource} (γ : Path x y) :
    homotopyArrow ⟦γ⟧ = actualTorusArrow γ := rfl

/-- Representative-free transport on Mathlib's native endpoint-relative path classes. -/
def homotopyTransport (ω v : ℝ) {x y : TorusSource}
    (γ : Path.Homotopic.Quotient x y) : SU2 :=
  γ.lift (fun γ : Path x y => actualTorusTransport ω v γ)
    (fun _ _ h => actualTorusTransport_homotopic ω v h)

@[simp] theorem homotopyTransport_mk (ω v : ℝ) {x y : TorusSource} (γ : Path x y) :
    homotopyTransport ω v ⟦γ⟧ = actualTorusTransport ω v γ := rfl

/-- Genuine fundamental-groupoid representation on the canonical SU(2) fibers.
Chronological path composition acts by later transport on the left. -/
def torusTransportFunctor (ω v : ℝ) : FundamentalGroupoid TorusSource ⥤ Type _ where
  obj _ := SU2
  map γ := TypeCat.ofHom (fun u => homotopyTransport ω v γ * u)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro u
    change actualTorusTransport ω v (Path.refl x.as) * u = u
    rw [actualTorusTransport_refl, one_mul]
  map_comp := by
    rintro x y z ⟨γ⟩ ⟨η⟩
    apply ConcreteCategory.hom_ext
    intro u
    change actualTorusTransport ω v (γ.trans η) * u =
      actualTorusTransport ω v η * (actualTorusTransport ω v γ * u)
    rw [actualTorusTransport_trans, mul_assoc]

@[simp] theorem torusTransportFunctor_map_path (ω v : ℝ) {x y : TorusSource}
    (γ : Path x y) (u : SU2) :
    (torusTransportFunctor ω v).map (FundamentalGroupoid.fromPath ⟦γ⟧) u =
      actualTorusTransport ω v γ * u := rfl

/-- The genuine based fundamental-group representation. Mathlib multiplies
loop classes in reverse concatenation order, exactly matching chronological
left transport. This is not claimed to be faithful. -/
def torusHolonomyRepresentation (ω v : ℝ) (x : TorusSource) :
    FundamentalGroup TorusSource x →* SU2 where
  toFun := homotopyTransport ω v
  map_one' := actualTorusTransport_refl ω v x
  map_mul' := by
    rintro ⟨γ⟩ ⟨η⟩
    exact actualTorusTransport_trans ω v η γ

@[simp] theorem torusHolonomyRepresentation_path (ω v : ℝ) (x : TorusSource)
    (γ : Path x x) :
    torusHolonomyRepresentation ω v x (FundamentalGroup.fromPath ⟦γ⟧) =
      actualTorusTransport ω v γ := rfl

end KnotHolonomy.Dots.Development.BoundaryTransport
