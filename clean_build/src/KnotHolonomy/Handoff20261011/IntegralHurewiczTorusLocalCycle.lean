import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusProductChart
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-!
# The fixed square cycle in the original native local homology pair

At an interior point the original quotient square has one preimage. This gives
the actual map of punctured pairs. The same ordered B minus A chain becomes a
relative cycle in the square, and its relative pushforward is exactly the
absolute-to-relative image of the original torus class. Comparison with the
independently positive plane generator is a subsequent boundary calculation.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity Set
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open TargetLinkingGaussMap (LoopCircle Torus)
open IntegralSingularLoopClass IntegralTorusGaussCycle
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology

abbrev SquareZ := unitInterval × unitInterval

/-- Strict interior in both original ordered real coordinates. -/
def squareInteriorZ (p : SquareZ) : Prop :=
  (p.1 : ℝ) ∈ Ioo 0 1 ∧ (p.2 : ℝ) ∈ Ioo 0 1

/-- An interior clock value has exactly one preimage in the original interval. -/
theorem circleClock_interior_fibreZ (s t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo 0 1) (h : circleClock s = circleClock t) : s = t := by
  by_cases hs : (s : ℝ) < 1
  · apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show (s : ℝ) ∈ Ico 0 (0 + 1) from ⟨s.property.1, by simpa using hs⟩)
      (show (t : ℝ) ∈ Ico 0 (0 + 1) from ⟨ht.1.le, by simpa using ht.2⟩)).mp h
  · have hs' : s = 1 := Subtype.ext (le_antisymm s.property.2 (le_of_not_gt hs))
    have hz : circleClock t = 0 := by
      rw [hs', circleClock_one] at h
      exact h.symm
    have hm : (t : ℝ) ∈ Ioo 0 (0 + 1) := ⟨ht.1, by simpa using ht.2⟩
    have hn := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).map_source hm
    change circleClock t ≠ 0 at hn
    exact False.elim (hn hz)

/-- No other point of the closed square maps to the same interior torus point. -/
theorem torusSquare_interior_fibreZ (p q : SquareZ) (hp : squareInteriorZ p)
    (h : torusSquare q = torusSquare p) : q = p := by
  exact Prod.ext
    (circleClock_interior_fibreZ q.1 p.1 hp.1 (congrArg Prod.fst h))
    (circleClock_interior_fibreZ q.2 p.2 hp.2 (congrArg Prod.snd h))

/-- The original quotient map is an actual map of these same punctured pairs. -/
theorem torusSquare_punctured_mapsToZ (p : SquareZ) (hp : squareInteriorZ p) :
    MapsTo torusSquare ({p}ᶜ : Set SquareZ) ({torusSquare p}ᶜ : Set Torus) := by
  intro q hq
  change q ≠ p at hq
  change torusSquare q ≠ torusSquare p
  exact fun h => hq (torusSquare_interior_fibreZ p q hp h)

def squareSimplexAZ : (singularSet SquareZ) _⦋2⦌ := singularSimplex triangleSquareA
def squareSimplexBZ : (singularSet SquareZ) _⦋2⦌ := singularSimplex triangleSquareB

/-- B minus A before applying either original quotient clock. -/
def square2ChainZ : integerCoefficient.{0} ⟶ (chainComplexZ SquareZ).X 2 :=
  (singularSet SquareZ).ιChainComplex squareSimplexBZ -
    (singularSet SquareZ).ιChainComplex squareSimplexAZ

theorem square2ChainZ_torusSquare :
    square2ChainZ ≫ (chainMapZ torusSquare).f 2 = torus2ChainZ := by
  rw [square2ChainZ, Preadditive.sub_comp, chainMapZ,
    SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  rfl

/-- The same diagonal face cancels already in the square. -/
theorem squareSimplexB_face_oneZ :
    (singularSet SquareZ).δ (1 : Fin 3) squareSimplexBZ =
      (singularSet SquareZ).δ (1 : Fin 3) squareSimplexAZ := by
  rw [squareSimplexBZ, squareSimplexAZ, singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  change triangleSquareB (faceMap 1 t) = triangleSquareA (faceMap 1 t)
  rw [triangleSquareB_face_one, triangleSquareA_face_one]

/-- The literal six signed faces before projecting to the actual relative complex. -/
theorem square2ChainZ_boundary_literal :
    square2ChainZ ≫ (chainComplexZ SquareZ).d 2 1 =
      ((singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexBZ) -
        (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (1 : Fin 3) squareSimplexBZ) +
        (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexBZ)) -
      ((singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexAZ) -
        (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (1 : Fin 3) squareSimplexAZ) +
        (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexAZ)) := by
  rw [square2ChainZ, Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

/-- The original cokernel projection, with its original chain complexes explicit. -/
def nativeRelativeProjectionZ {X : Type} [TopologicalSpace X] (A : Set X) :
    chainComplexZ X ⟶ integralRelativeChains A :=
  (integralRelativeChainSequence A).g

/-- A simplex lying in the specified subspace vanishes in its original cokernel. -/
theorem singularSimplex_relative_zeroZ {X : Type} [TopologicalSpace X]
    (n : ℕ) (A : Set X) (σ : C(StdSimplex ℝ (Fin (n + 1)), X))
    (hσ : ∀ t, σ t ∈ A) :
    (singularSet X).ιChainComplex (singularSimplex σ) ≫
      (nativeRelativeProjectionZ A).f n = 0 := by
  let lift : C(StdSimplex ℝ (Fin (n + 1)), A) :=
    ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk _⟩
  have hmap : (singularSet A).ιChainComplex (singularSimplex lift) ≫
      (chainMapZ (singularSubspaceInclusion A)).f n =
        (singularSet X).ιChainComplex (singularSimplex σ) := by
    rw [chainMapZ, SSet.ι_chainComplexMap_f]
    rfl
  have hz : (chainMapZ (singularSubspaceInclusion A)).f n ≫
      (nativeRelativeProjectionZ A).f n = 0 := by
    exact congrArg (fun k : chainComplexZ A ⟶ integralRelativeChains A => k.f n)
      (integralRelativeChainSequence A).zero
  rw [← hmap, Category.assoc, hz, Limits.comp_zero]

def squareRelative2ChainZ (p : SquareZ) :
    integerCoefficient.{0} ⟶ (integralRelativeChains ({p}ᶜ : Set SquareZ)).X 2 :=
  square2ChainZ ≫ (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 2

theorem squareRelativeA_face_zeroZ (p : SquareZ) (hp : squareInteriorZ p) :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexAZ) ≫
      (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareA.comp (faceMap (0 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareA (faceMap 0 t) ≠ p
  rw [triangleSquareA_face_zero]
  intro h
  have he : (1 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
  exact (ne_of_lt hp.2.2) he.symm

theorem squareRelativeA_face_twoZ (p : SquareZ) (hp : squareInteriorZ p) :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexAZ) ≫
      (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareA.comp (faceMap (2 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareA (faceMap 2 t) ≠ p
  rw [triangleSquareA_face_two]
  intro h
  have he : (0 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
  exact (ne_of_lt hp.1.1) he

theorem squareRelativeB_face_zeroZ (p : SquareZ) (hp : squareInteriorZ p) :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexBZ) ≫
      (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareB.comp (faceMap (0 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareB (faceMap 0 t) ≠ p
  rw [triangleSquareB_face_zero]
  intro h
  have he : (1 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
  exact (ne_of_lt hp.1.2) he.symm

theorem squareRelativeB_face_twoZ (p : SquareZ) (hp : squareInteriorZ p) :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexBZ) ≫
      (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareB.comp (faceMap (2 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareB (faceMap 2 t) ≠ p
  rw [triangleSquareB_face_two]
  intro h
  have he : (0 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
  exact (ne_of_lt hp.2.1) he

/-- Outer edges avoid the original interior point and the common diagonal cancels. -/
theorem squareRelative2ChainZ_boundary (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2ChainZ p ≫ (integralRelativeChains ({p}ᶜ : Set SquareZ)).d 2 1 = 0 := by
  rw [squareRelative2ChainZ, Category.assoc, HomologicalComplex.Hom.comm,
    ← Category.assoc, square2ChainZ_boundary_literal]
  simp only [Preadditive.sub_comp, Preadditive.add_comp,
    squareRelativeA_face_zeroZ p hp, squareRelativeA_face_twoZ p hp,
    squareRelativeB_face_zeroZ p hp, squareRelativeB_face_twoZ p hp,
    squareSimplexB_face_oneZ, zero_sub, add_zero, sub_self]

def squareRelative2CycleZ (p : SquareZ) (hp : squareInteriorZ p) :
    integerCoefficient.{0} ⟶ (integralRelativeChains ({p}ᶜ : Set SquareZ)).cycles 2 :=
  (integralRelativeChains ({p}ᶜ : Set SquareZ)).liftCycles
    (squareRelative2ChainZ p) 1 (by simp) (squareRelative2ChainZ_boundary p hp)

@[simp] theorem squareRelative2CycleZ_iCycles (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2CycleZ p hp ≫ (integralRelativeChains ({p}ᶜ : Set SquareZ)).iCycles 2 =
      squareRelative2ChainZ p := by
  simp [squareRelative2CycleZ]

def squareRelative2ClassMapZ (p : SquareZ) (hp : squareInteriorZ p) :
    integerCoefficient.{0} ⟶ integralRelativeHomology 2 ({p}ᶜ : Set SquareZ) :=
  squareRelative2CycleZ p hp ≫ (integralRelativeChains ({p}ᶜ : Set SquareZ)).homologyπ 2

def squareRelative2ClassZ (p : SquareZ) (hp : squareInteriorZ p) :
    integralRelativeHomology 2 ({p}ᶜ : Set SquareZ) :=
  (squareRelative2ClassMapZ p hp).hom (ULift.up (1 : ℤ))

/-- Commutation uses the original sequence map of the actual punctured quotient. -/
theorem squareRelative2ChainZ_torusSquare (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2ChainZ p ≫
      (integralRelativeChainMap torusSquare (torusSquare_punctured_mapsToZ p hp)).f 2 =
    torus2ChainZ ≫ (nativeRelativeProjectionZ ({torusSquare p}ᶜ : Set Torus)).f 2 := by
  have h : (chainMapZ torusSquare).f 2 ≫
      (nativeRelativeProjectionZ ({torusSquare p}ᶜ : Set Torus)).f 2 =
      (nativeRelativeProjectionZ ({p}ᶜ : Set SquareZ)).f 2 ≫
        (integralRelativeChainMap torusSquare (torusSquare_punctured_mapsToZ p hp)).f 2 := by
    exact congrArg
      (fun k : chainComplexZ SquareZ ⟶ integralRelativeChains ({torusSquare p}ᶜ : Set Torus) => k.f 2)
      (integralRelativeSequenceMap torusSquare (torusSquare_punctured_mapsToZ p hp)).comm₂₃
  rw [squareRelative2ChainZ, Category.assoc, ← h, ← Category.assoc,
    square2ChainZ_torusSquare]

theorem squareRelative2CycleZ_torusSquare (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2CycleZ p hp ≫ HomologicalComplex.cyclesMap
      (integralRelativeChainMap torusSquare (torusSquare_punctured_mapsToZ p hp)) 2 =
    torus2CycleZ ≫ HomologicalComplex.cyclesMap
      (nativeRelativeProjectionZ ({torusSquare p}ᶜ : Set Torus)) 2 := by
  apply (cancel_mono ((integralRelativeChains ({torusSquare p}ᶜ : Set Torus)).iCycles 2)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
  rw [← Category.assoc, squareRelative2CycleZ_iCycles,
    ← Category.assoc, torus2CycleZ_iCycles]
  exact squareRelative2ChainZ_torusSquare p hp

theorem squareRelative2ClassMapZ_torusSquare (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2ClassMapZ p hp ≫ HomologicalComplex.homologyMap
      (integralRelativeChainMap torusSquare (torusSquare_punctured_mapsToZ p hp)) 2 =
    torus2ClassMapZ ≫ HomologicalComplex.homologyMap
      (nativeRelativeProjectionZ ({torusSquare p}ᶜ : Set Torus)) 2 := by
  rw [squareRelative2ClassMapZ, torus2ClassMapZ]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, squareRelative2CycleZ_torusSquare, Category.assoc]

/-- Exact native local image of the fixed B minus A torus class, without a sign premise. -/
theorem squareRelative2ClassZ_torusSquare (p : SquareZ) (hp : squareInteriorZ p) :
    integralRelativeHomologyMap 2 torusSquare (torusSquare_punctured_mapsToZ p hp)
      (squareRelative2ClassZ p hp) =
    integralAbsoluteToRelative 2 ({torusSquare p}ᶜ : Set Torus) torus2ClassZ := by
  exact congrArg
    (fun k : integerCoefficient.{0} ⟶ integralRelativeHomology 2 ({torusSquare p}ᶜ : Set Torus) =>
      k.hom (ULift.up (1 : ℤ))) (squareRelative2ClassMapZ_torusSquare p hp)

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
