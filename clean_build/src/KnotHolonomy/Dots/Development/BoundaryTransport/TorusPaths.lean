import KnotHolonomy.Dots.Development.BoundaryTransport.TorusBridge
import KnotHolonomy.Dots.Development.BoundaryTransport.Gauge

/-! Actual continuous torus paths have genuine real-plane lifts, obtained
coordinatewise from the frozen circle covering. Transport below retains the
lifted arrow. The actual knot boundary map uses the chosen normal framing;
no preferred-longitude or exterior-connection assertion is made. -/
noncomputable section
open Function Topology unitInterval
namespace KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement

/-- Genuine continuous lift with a prescribed initial plane point. -/
def liftTorusPath (γ : C(I, TorusSource)) (p : Plane) (hp : γ 0 = planeToTorus p) :
    C(I, Plane) :=
  (Circle.isCoveringMap_exp.liftPath ((ContinuousMap.snd : C(TorusSource, Circle)).comp γ) p.1
    (congrArg Prod.snd hp)).prodMk
  (Circle.isCoveringMap_exp.liftPath ((ContinuousMap.fst : C(TorusSource, Circle)).comp γ) p.2
    (congrArg Prod.fst hp))

@[simp] theorem liftTorusPath_zero (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) : liftTorusPath γ p hp 0 = p := by
  apply Prod.ext <;> apply Circle.isCoveringMap_exp.liftPath_zero

theorem liftTorusPath_projects (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) (t : I) : planeToTorus (liftTorusPath γ p hp t) = γ t := by
  apply Prod.ext
  · exact congr_fun (Circle.isCoveringMap_exp.liftPath_lifts
      ((ContinuousMap.fst : C(TorusSource, Circle)).comp γ) p.2 (congrArg Prod.fst hp)) t
  · exact congr_fun (Circle.isCoveringMap_exp.liftPath_lifts
      ((ContinuousMap.snd : C(TorusSource, Circle)).comp γ) p.1 (congrArg Prod.snd hp)) t

/-- Uniqueness is inherited from actual circle covering lifts, not assumed. -/
theorem liftTorusPath_unique (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) (δ : C(I, Plane))
    (hδ : ∀ t, planeToTorus (δ t) = γ t) (hzero : δ 0 = p) :
    δ = liftTorusPath γ p hp := by
  have h₁ := (Circle.isCoveringMap_exp.eq_liftPath_iff'
    (congrArg Prod.snd hp)).mpr
    (show Circle.exp ∘ ((ContinuousMap.fst : C(Plane, ℝ)).comp δ) =
      ((ContinuousMap.snd : C(TorusSource, Circle)).comp γ) ∧
      ((ContinuousMap.fst : C(Plane, ℝ)).comp δ) 0 = p.1 from
      ⟨funext (fun t => congrArg Prod.snd (hδ t)), congrArg Prod.fst hzero⟩)
  have h₂ := (Circle.isCoveringMap_exp.eq_liftPath_iff'
    (congrArg Prod.fst hp)).mpr
    (show Circle.exp ∘ ((ContinuousMap.snd : C(Plane, ℝ)).comp δ) =
      ((ContinuousMap.fst : C(TorusSource, Circle)).comp γ) ∧
      ((ContinuousMap.snd : C(Plane, ℝ)).comp δ) 0 = p.2 from
      ⟨funext (fun t => congrArg Prod.fst (hδ t)), congrArg Prod.snd hzero⟩)
  ext t
  · exact congrArg (fun f : C(I, ℝ) => f t) h₁
  · exact congrArg (fun f : C(I, ℝ) => f t) h₂

/-- Endpoint arrow of a genuine torus path with its specified initial lift. -/
def torusPathArrow (γ : C(I, TorusSource)) (p : Plane) (hp : γ 0 = planeToTorus p) :
    TransportArrow := liftedArrow p (liftTorusPath γ p hp 1)

@[simp] theorem torusPathArrow_source (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) :
    quotientToTorus (source (torusPathArrow γ p hp)) = γ 0 := hp.symm

@[simp] theorem torusPathArrow_target (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) :
    quotientToTorus (target (torusPathArrow γ p hp)) = γ 1 :=
  liftTorusPath_projects γ p hp 1

/-- Translate a genuine lift by one fixed deck vector. -/
def shiftPlanePath (δ : C(I, Plane)) (k : ℤ × ℤ) : C(I, Plane) :=
  ⟨fun t => δ t + deckEmbedding k, δ.continuous.add continuous_const⟩

theorem planeToTorus_deck (p : Plane) (k : ℤ × ℤ) :
    planeToTorus (p + deckEmbedding k) = planeToTorus p :=
  ((planeToTorus_eq_iff p (p + deckEmbedding k)).mpr ⟨k, rfl⟩).symm

/-- Changing the initial lift changes the entire actual lift by the same deck vector. -/
theorem liftTorusPath_deck (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) (k : ℤ × ℤ)
    (hk : γ 0 = planeToTorus (p + deckEmbedding k)) :
    liftTorusPath γ (p + deckEmbedding k) hk = shiftPlanePath (liftTorusPath γ p hp) k := by
  symm
  apply liftTorusPath_unique
  · intro t
    change planeToTorus (liftTorusPath γ p hp t + deckEmbedding k) = _
    rw [planeToTorus_deck, liftTorusPath_projects]
  · change liftTorusPath γ p hp 0 + deckEmbedding k = _
    rw [liftTorusPath_zero]

/-- The winding-retaining arrow is independent of the choice of initial lift. -/
theorem torusPathArrow_independent (γ : C(I, TorusSource)) (p q : Plane)
    (hp : γ 0 = planeToTorus p) (hq : γ 0 = planeToTorus q) :
    torusPathArrow γ p hp = torusPathArrow γ q hq := by
  obtain ⟨k, rfl⟩ := (planeToTorus_eq_iff p q).mp (hp.symm.trans hq)
  unfold torusPathArrow
  rw [liftTorusPath_deck γ p hp k hq]
  exact (liftedArrow_deck p (liftTorusPath γ p hp 1) k).symm

/-- Canonical arrow of an actual continuous torus path; choice independence is proved. -/
def actualTorusArrow (γ : C(I, TorusSource)) : TransportArrow :=
  torusPathArrow γ (planeToTorus_surjective (γ 0)).choose
    (planeToTorus_surjective (γ 0)).choose_spec.symm

theorem actualTorusArrow_eq (γ : C(I, TorusSource)) (p : Plane)
    (hp : γ 0 = planeToTorus p) : actualTorusArrow γ = torusPathArrow γ p hp :=
  torusPathArrow_independent γ _ p _ hp

/-- Compute the actual torus arrow from any continuous real-plane lift. -/
theorem actualTorusArrow_of_lift (γ : C(I, TorusSource)) (δ : C(I, Plane))
    (hδ : ∀ t, planeToTorus (δ t) = γ t) :
    actualTorusArrow γ = liftedArrow (δ 0) (δ 1) := by
  rw [actualTorusArrow_eq γ (δ 0) (hδ 0).symm]
  unfold torusPathArrow
  rw [← liftTorusPath_unique γ (δ 0) (hδ 0).symm δ hδ rfl]

/-- Actual continuous-path transport in the fixed torus coordinates. -/
def actualTorusTransport (ω v : ℝ) (γ : C(I, TorusSource)) : SU2 :=
  descendedTransport ω v (actualTorusArrow γ)

theorem actualTorusTransport_of_lift (ω v : ℝ) (γ : C(I, TorusSource))
    (δ : C(I, Plane)) (hδ : ∀ t, planeToTorus (δ t) = γ t) :
    actualTorusTransport ω v γ = normalizedTransport ω v (δ 0) (δ 1) := by
  unfold actualTorusTransport
  rw [actualTorusArrow_of_lift γ δ hδ]
  rfl

/-- Lattice endpoint displacement computes actual torus-path holonomy. -/
theorem actualTorusTransport_deck (ω v : ℝ) (γ : C(I, TorusSource))
    (δ : C(I, Plane)) (hδ : ∀ t, planeToTorus (δ t) = γ t)
    (k : ℤ × ℤ) (hk : δ 1 = δ 0 + deckEmbedding k) :
    actualTorusTransport ω v γ = deckHolonomy ω v (Multiplicative.ofAdd k) := by
  unfold actualTorusTransport
  rw [actualTorusArrow_of_lift γ δ hδ, hk, descendedTransport_deck_loop]

/-- Actual boundary parameterization now factors through the genuine lattice quotient. -/
def quotientToComplement (K : Representative) : PeriodicBase → Complement K :=
  boundaryToComplement K ∘ quotientToTorus

theorem quotientToComplement_continuous (K : Representative) :
    Continuous (quotientToComplement K) :=
  (boundaryToComplement_continuous K).comp quotientToTorus_continuous

theorem quotientToComplement_injective (K : Representative) :
    Injective (quotientToComplement K) :=
  (boundaryToComplement_injective K).comp quotientToTorus_bijective.1

@[simp] theorem quotientToComplement_project (K : Representative) (p : Plane) :
    quotientToComplement K (project p) =
      boundaryToComplement K (Circle.exp p.2, Circle.exp p.1) := rfl

/-- The first plane axis is literally the fixed actual meridian parameter. -/
theorem plane_first_axis_meridian (K : Representative) (t : ℝ) :
    quotientToComplement K (project (t, 0)) = meridian K 1 (Circle.exp t) := by
  simp [quotientToComplement, planeToTorus, meridian]

/-- The second plane axis is the chosen framed longitude, not a preferred longitude. -/
theorem plane_second_axis_framedLongitude (K : Representative) (t : ℝ) :
    quotientToComplement K (project (0, t)) = framedLongitude K 1 (Circle.exp t) := by
  simp [quotientToComplement, planeToTorus, framedLongitude]

open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Positive actual meridian parameter loop, reusing the frozen positive circle loop. -/
def positiveMeridianTorusLoop : C(I, TorusSource) :=
  (ContinuousMap.const I (1 : Circle)).prodMk positiveLoop.toContinuousMap

/-- Positive chosen framed-longitude parameter loop, with no preferred framing claim. -/
def positiveFramedLongitudeTorusLoop : C(I, TorusSource) :=
  positiveLoop.toContinuousMap.prodMk (ContinuousMap.const I (1 : Circle))

/-- Reuse the frozen positively normalized real circle lift in the meridian axis. -/
def positiveMeridianPlaneLift : C(I, Plane) :=
  positiveLift.toContinuousMap.prodMk (ContinuousMap.const I (0 : ℝ))

def positiveFramedLongitudePlaneLift : C(I, Plane) :=
  (ContinuousMap.const I (0 : ℝ)).prodMk positiveLift.toContinuousMap

theorem positiveMeridianPlaneLift_projects (t : I) :
    planeToTorus (positiveMeridianPlaneLift t) = positiveMeridianTorusLoop t := by
  apply Prod.ext <;> simp [planeToTorus, positiveMeridianPlaneLift,
    positiveMeridianTorusLoop, positiveLift, positiveLoop]

theorem positiveFramedLongitudePlaneLift_projects (t : I) :
    planeToTorus (positiveFramedLongitudePlaneLift t) = positiveFramedLongitudeTorusLoop t := by
  apply Prod.ext <;> simp [planeToTorus, positiveFramedLongitudePlaneLift,
    positiveFramedLongitudeTorusLoop, positiveLift, positiveLoop]

/-- Actual meridian parameter holonomy is the first frozen deck generator. -/
theorem positiveMeridianTorusLoop_holonomy (ω v : ℝ) :
    actualTorusTransport ω v positiveMeridianTorusLoop =
      deckHolonomy ω v (Multiplicative.ofAdd (1, 0)) := by
  apply actualTorusTransport_deck ω v _ positiveMeridianPlaneLift
    positiveMeridianPlaneLift_projects (1, 0)
  ext <;> simp [positiveMeridianPlaneLift, positiveLift, deckEmbedding]

/-- Actual framed-longitude parameter holonomy is the second deck generator.
The parameter v has not been identified with a preferred-longitude holonomy. -/
theorem positiveFramedLongitudeTorusLoop_holonomy (ω v : ℝ) :
    actualTorusTransport ω v positiveFramedLongitudeTorusLoop =
      deckHolonomy ω v (Multiplicative.ofAdd (0, 1)) := by
  apply actualTorusTransport_deck ω v _ positiveFramedLongitudePlaneLift
    positiveFramedLongitudePlaneLift_projects (0, 1)
  ext <;> simp [positiveFramedLongitudePlaneLift, positiveLift, deckEmbedding]

@[simp] theorem positiveMeridianTorusLoop_actual (K : Representative) (t : I) :
    boundaryToComplement K (positiveMeridianTorusLoop t) =
      meridian K 1 (positiveLoop t) := rfl

@[simp] theorem positiveFramedLongitudeTorusLoop_actual (K : Representative) (t : I) :
    boundaryToComplement K (positiveFramedLongitudeTorusLoop t) =
      framedLongitude K 1 (positiveLoop t) := rfl

/-- Periodic gauges descend continuously when the actual supplied gauge is continuous. -/
theorem gaugeOnBase_continuous (g : PeriodicGauge) (hg : Continuous g.val) :
    Continuous (gaugeOnBase g) := continuous_quot_lift _ hg

def gaugeOnTorus (g : PeriodicGauge) : TorusSource → SU2 :=
  gaugeOnBase g ∘ quotientTorusHomeomorph.symm

@[simp] theorem gaugeOnTorus_plane (g : PeriodicGauge) (p : Plane) :
    gaugeOnTorus g (planeToTorus p) = g.val p := by
  change gaugeOnBase g (quotientTorusHomeomorph.symm
    (quotientTorusHomeomorph (project p))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem gaugeOnTorus_continuous (g : PeriodicGauge) (hg : Continuous g.val) :
    Continuous (gaugeOnTorus g) :=
  (gaugeOnBase_continuous g hg).comp quotientTorusHomeomorph.symm.continuous

end KnotHolonomy.Dots.Development.BoundaryTransport
