import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

/-! First-variable additivity of the literal integral B-minus-A torus class.
The three tetrahedra are constructed in the actual standard simplex before any
continuous target map is composed with them. -/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (LoopCircle Torus closedLoopMap closedLoopMap_apply)

/-- The literal ordered pair of the original quotient loop clocks. -/
def loopPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) : C(Torus, X × Y) :=
  ⟨fun q => (closedLoopMap alpha q.1, closedLoopMap beta q.2),
    ((closedLoopMap alpha).continuous.comp continuous_fst).prodMk
      ((closedLoopMap beta).continuous.comp continuous_snd)⟩

private def simplexPush {n m : ℕ} (v : Fin (n + 1) → Fin (m + 1)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (m + 1))) :=
  ⟨StdSimplex.map v, StdSimplex.continuous_map ℝ v⟩

private def intervalPush {n : ℕ} (v : Fin (n + 1) → Fin 2) :
    C(StdSimplex ℝ (Fin (n + 1)), unitInterval) :=
  ⟨fun p => oneSimplexHomeomorph (StdSimplex.map v p),
    oneSimplexHomeomorph.continuous.comp (StdSimplex.continuous_map ℝ v)⟩

private def parameter {n : ℕ} (v : Fin (n + 1) → Fin 3)
    (t : Fin (n + 1) → Fin 2) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin 3) × unitInterval) :=
  (simplexPush v).prodMk (intervalPush t)

/-- Functoriality proves the whole affine face map, not merely its vertices. -/
private theorem parameter_face {n : ℕ} (v : Fin (n + 2) → Fin 3)
    (t : Fin (n + 2) → Fin 2) (i : Fin (n + 2)) :
    (parameter v t).comp (faceMap i) =
      parameter (v ∘ Fin.succAbove i) (t ∘ Fin.succAbove i) := by
  apply ContinuousMap.ext
  intro p
  apply Prod.ext
  · change StdSimplex.map v (StdSimplex.map (SimplexCategory.δ i) p) =
      StdSimplex.map (v ∘ Fin.succAbove i) p
    rw [← StdSimplex.map_comp]
    rfl
  · change oneSimplexHomeomorph
        (StdSimplex.map t (StdSimplex.map (SimplexCategory.δ i) p)) =
      oneSimplexHomeomorph (StdSimplex.map (t ∘ Fin.succAbove i) p)
    rw [← StdSimplex.map_comp]
    rfl

private def lowClock : Fin 3 → Fin 2 := ![0, 0, 1]
private def highClock : Fin 3 → Fin 2 := ![0, 1, 1]

private def edgeA (i : Fin 3) :
    C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter (Fin.succAbove i ∘ lowClock) highClock

private def edgeB (i : Fin 3) :
    C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter (Fin.succAbove i ∘ highClock) lowClock

private def bottom :
    C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter id (fun _ => 0)

private def top :
    C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter id (fun _ => 1)

-- U=[(0,0),(1,0),(2,0),(2,1)].
private def prismU :
    C(StdSimplex ℝ (Fin 4), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter ![0, 1, 2, 2] ![0, 0, 0, 1]

-- V=[(0,0),(1,0),(1,1),(2,1)].
private def prismV :
    C(StdSimplex ℝ (Fin 4), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter ![0, 1, 1, 2] ![0, 0, 1, 1]

-- W=[(0,0),(0,1),(1,1),(2,1)].
private def prismW :
    C(StdSimplex ℝ (Fin 4), StdSimplex ℝ (Fin 3) × unitInterval) :=
  parameter ![0, 0, 1, 2] ![0, 1, 1, 1]

-- These ten equalities account for all twelve faces: two internal pairs,
-- six edge triangles, and the two endpoint triangles.
private theorem prismU_face_zero : prismU.comp (faceMap 0) = edgeB 0 := by
  simp only [prismU, parameter_face, edgeB]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem prismU_face_one : prismU.comp (faceMap 1) = edgeB 1 := by
  simp only [prismU, parameter_face, edgeB]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismU_face_two :
    prismU.comp (faceMap 2) = prismV.comp (faceMap 2) := by
  simp only [prismU, prismV, parameter_face]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismU_face_three : prismU.comp (faceMap 3) = bottom := by
  simp only [prismU, parameter_face, bottom]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismV_face_zero : prismV.comp (faceMap 0) = edgeA 0 := by
  simp only [prismV, parameter_face, edgeA]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem prismV_face_one :
    prismV.comp (faceMap 1) = prismW.comp (faceMap 1) := by
  simp only [prismV, prismW, parameter_face]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismV_face_three : prismV.comp (faceMap 3) = edgeB 2 := by
  simp only [prismV, parameter_face, edgeB]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismW_face_zero : prismW.comp (faceMap 0) = top := by
  simp only [prismW, parameter_face, top]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismW_face_two : prismW.comp (faceMap 2) = edgeA 1 := by
  simp only [prismW, parameter_face, edgeA]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem prismW_face_three : prismW.comp (faceMap 3) = edgeA 2 := by
  simp only [prismW, parameter_face, edgeA]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

private theorem lowClock_value (p : StdSimplex ℝ (Fin 3)) :
    (intervalPush lowClock p : ℝ) = p.weights 2 := by
  change (oneSimplexHomeomorph (StdSimplex.map lowClock p) : ℝ) = _
  simp [oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe,
    StdSimplex.weights_map, Finsupp.mapDomain_fintype, lowClock,
    Fin.sum_univ_succ]

private theorem highClock_value (p : StdSimplex ℝ (Fin 3)) :
    (intervalPush highClock p : ℝ) = p.weights 1 + p.weights 2 := by
  change (oneSimplexHomeomorph (StdSimplex.map highClock p) : ℝ) = _
  simp [oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe,
    StdSimplex.weights_map, Finsupp.mapDomain_fintype, highClock,
    Fin.sum_univ_succ]

private theorem clocks_triangleA (p : StdSimplex ℝ (Fin 3)) :
    (intervalPush lowClock p, intervalPush highClock p) = triangleSquareA p := by
  apply Prod.ext <;> apply Subtype.ext
  · change (intervalPush lowClock p : ℝ) = p.weights 2
    exact lowClock_value p
  · change (intervalPush highClock p : ℝ) = p.weights 1 + p.weights 2
    exact highClock_value p

private theorem clocks_triangleB (p : StdSimplex ℝ (Fin 3)) :
    (intervalPush highClock p, intervalPush lowClock p) = triangleSquareB p := by
  apply Prod.ext <;> apply Subtype.ext
  · change (intervalPush highClock p : ℝ) = p.weights 1 + p.weights 2
    exact highClock_value p
  · change (intervalPush lowClock p : ℝ) = p.weights 2
    exact lowClock_value p


section Composition
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : Y}

private def evaluation (sigma : C(StdSimplex ℝ (Fin 3), X)) (beta : Path b b) :
    C(StdSimplex ℝ (Fin 3) × unitInterval, X × Y) :=
  ⟨fun q => (sigma q.1, beta q.2),
    (sigma.continuous.comp continuous_fst).prodMk
      (beta.continuous.comp continuous_snd)⟩

private def prismSimplex (sigma : C(StdSimplex ℝ (Fin 3), X)) (beta : Path b b)
    (p : C(StdSimplex ℝ (Fin 4), StdSimplex ℝ (Fin 3) × unitInterval)) :
    (singularSet (X × Y)) _⦋3⦌ :=
  singularSimplex ((evaluation sigma beta).comp p)

private theorem prismSimplex_face (sigma : C(StdSimplex ℝ (Fin 3), X))
    (beta : Path b b)
    (p : C(StdSimplex ℝ (Fin 4), StdSimplex ℝ (Fin 3) × unitInterval)) (i : Fin 4) :
    (singularSet (X × Y)).δ i (prismSimplex sigma beta p) =
      singularSimplex ((evaluation sigma beta).comp (p.comp (faceMap i))) := by
  rw [prismSimplex, singularSimplex_face]
  rfl

private theorem evaluation_top_bottom (sigma : C(StdSimplex ℝ (Fin 3), X))
    (beta : Path b b) :
    singularSimplex ((evaluation sigma beta).comp top) =
      singularSimplex ((evaluation sigma beta).comp bottom) := by
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change beta (oneSimplexHomeomorph (StdSimplex.map (fun _ : Fin 3 => (1 : Fin 2)) p)) =
      beta (oneSimplexHomeomorph (StdSimplex.map (fun _ : Fin 3 => (0 : Fin 2)) p))
    simp [oneSimplexHomeomorph]

private theorem evaluation_edgeA (sigma : C(StdSimplex ℝ (Fin 3), X))
    (beta : Path b b) (i : Fin 3) {a : X} (gamma : Path a a)
    (hi : ∀ p, sigma (faceMap i p) = gamma (oneSimplexHomeomorph p)) :
    singularSimplex ((evaluation sigma beta).comp (edgeA i)) =
      mappedTorusSimplexA (loopPairMap gamma beta) := by
  unfold mappedTorusSimplexA
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  change
    (sigma (StdSimplex.map (Fin.succAbove i ∘ lowClock) p),
      beta (intervalPush highClock p)) =
    (closedLoopMap gamma (((triangleSquareA p).1 : ℝ) : LoopCircle),
      closedLoopMap beta (((triangleSquareA p).2 : ℝ) : LoopCircle))
  rw [StdSimplex.map_comp]
  change
    (sigma (faceMap i (StdSimplex.map lowClock p)), beta (intervalPush highClock p)) = _
  rw [hi, closedLoopMap_apply, closedLoopMap_apply]
  exact congrArg (fun q : unitInterval × unitInterval => (gamma q.1, beta q.2))
    (clocks_triangleA p)

private theorem evaluation_edgeB (sigma : C(StdSimplex ℝ (Fin 3), X))
    (beta : Path b b) (i : Fin 3) {a : X} (gamma : Path a a)
    (hi : ∀ p, sigma (faceMap i p) = gamma (oneSimplexHomeomorph p)) :
    singularSimplex ((evaluation sigma beta).comp (edgeB i)) =
      mappedTorusSimplexB (loopPairMap gamma beta) := by
  unfold mappedTorusSimplexB
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  change
    (sigma (StdSimplex.map (Fin.succAbove i ∘ highClock) p),
      beta (intervalPush lowClock p)) =
    (closedLoopMap gamma (((triangleSquareB p).1 : ℝ) : LoopCircle),
      closedLoopMap beta (((triangleSquareB p).2 : ℝ) : LoopCircle))
  rw [StdSimplex.map_comp]
  change
    (sigma (faceMap i (StdSimplex.map highClock p)), beta (intervalPush lowClock p)) = _
  rw [hi, closedLoopMap_apply, closedLoopMap_apply]
  exact congrArg (fun q : unitInterval × unitInterval => (gamma q.1, beta q.2))
    (clocks_triangleB p)

private def edgeChain (sigma : C(StdSimplex ℝ (Fin 3), X)) (beta : Path b b) (i : Fin 3) :
    integerCoefficient.{0} ⟶ (chainComplexZ (X × Y)).X 2 :=
  (singularSet (X × Y)).ιChainComplex
      (singularSimplex ((evaluation sigma beta).comp (edgeB i))) -
    (singularSet (X × Y)).ιChainComplex
      (singularSimplex ((evaluation sigma beta).comp (edgeA i)))

private def prismChain (sigma : C(StdSimplex ℝ (Fin 3), X)) (beta : Path b b) :
    integerCoefficient.{0} ⟶ (chainComplexZ (X × Y)).X 3 :=
  (singularSet (X × Y)).ιChainComplex (prismSimplex sigma beta prismU) -
    (singularSet (X × Y)).ιChainComplex (prismSimplex sigma beta prismV) +
    (singularSet (X × Y)).ιChainComplex (prismSimplex sigma beta prismW)

/-- All twelve affine faces have already been proved before this composition.
The beta endpoints cancel literally even in the unnormalized singular complex. -/
private theorem prismChain_boundary (sigma : C(StdSimplex ℝ (Fin 3), X))
    (beta : Path b b) :
    prismChain sigma beta ≫ (chainComplexZ (X × Y)).d 3 2 =
      edgeChain sigma beta 0 - edgeChain sigma beta 1 + edgeChain sigma beta 2 := by
  rw [prismChain, Preadditive.add_comp, Preadditive.sub_comp,
    SSet.ιChainComplex_d, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, prismSimplex_face,
    prismU_face_zero, prismU_face_one, prismU_face_two, prismU_face_three,
    prismV_face_zero, prismV_face_one, prismV_face_three,
    prismW_face_zero, prismW_face_two, prismW_face_three,
    evaluation_top_bottom, edgeChain, sub_eq_add_neg]
  abel

end Composition

private theorem classes_of_boundary {Z : Type} [TopologicalSpace Z]
    (f0 fc f1 : C(Torus, Z))
    (Q : integerCoefficient.{0} ⟶ (chainComplexZ Z).X 3)
    (hboundary : mappedTorus2ChainZ f1 - mappedTorus2ChainZ fc +
      mappedTorus2ChainZ f0 = Q ≫ (chainComplexZ Z).d 3 2) :
    mappedTorus2ClassZ f1 - mappedTorus2ClassZ fc + mappedTorus2ClassZ f0 = 0 := by
  have hb : Q ≫ (chainComplexZ Z).toCycles 3 2 =
      mappedTorus2CycleZ f1 - mappedTorus2CycleZ fc + mappedTorus2CycleZ f0 := by
    apply (cancel_mono ((chainComplexZ Z).iCycles 2)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i,
      Preadditive.add_comp, Preadditive.sub_comp, mappedTorus2CycleZ_iCycles]
    exact hboundary.symm
  have hz : (mappedTorus2CycleZ f1 - mappedTorus2CycleZ fc +
      mappedTorus2CycleZ f0) ≫ (chainComplexZ Z).homologyπ 2 = 0 := by
    rw [← hb, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ,
      Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change mappedTorus2ClassMapZ f1 - mappedTorus2ClassMapZ fc +
    mappedTorus2ClassMapZ f0 = 0 at hz
  simpa [mappedTorus2ClassZ] using
    congrArg (fun k : integerCoefficient.{0} ⟶ HnObjectZ 2 Z =>
      k.hom (ULift.up (1 : ℤ))) hz

/-- First-variable concatenation in actual integral H2 for every continuous loop.
No prism, boundary, homology or degree certificate is an input. -/
theorem torus2ClassZ_loopPair_first_trans
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha0 alpha1 : Path a a) (beta : Path b b) :
    mappedTorus2ClassZ (loopPairMap (alpha0.trans alpha1) beta) =
      mappedTorus2ClassZ (loopPairMap alpha0 beta) +
        mappedTorus2ClassZ (loopPairMap alpha1 beta) := by
  let sigma : C(StdSimplex ℝ (Fin 3), X) :=
    (alpha0.trans alpha1).toContinuousMap.comp concatenationParameter
  have h0 : ∀ p, sigma (faceMap 0 p) = alpha1 (oneSimplexHomeomorph p) := by
    intro p
    have hh := concatenationSimplex_face_zero alpha0 alpha1
    rw [concatenationSimplex, singularSimplex_face, pathSimplex] at hh
    unfold singularSimplex at hh
    exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), X) => f p)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm.injective hh)
  have h1 : ∀ p, sigma (faceMap 1 p) =
      (alpha0.trans alpha1) (oneSimplexHomeomorph p) := by
    intro p
    change (alpha0.trans alpha1) (concatenationParameter (faceMap 1 p)) = _
    rw [concatenationParameter_face_one]
  have h2 : ∀ p, sigma (faceMap 2 p) = alpha0 (oneSimplexHomeomorph p) := by
    intro p
    have hh := concatenationSimplex_face_two alpha0 alpha1
    rw [concatenationSimplex, singularSimplex_face, pathSimplex] at hh
    unfold singularSimplex at hh
    exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), X) => f p)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm.injective hh)
  have hboundary :
      prismChain sigma beta ≫ (chainComplexZ (X × Y)).d 3 2 =
        mappedTorus2ChainZ (loopPairMap alpha1 beta) -
          mappedTorus2ChainZ (loopPairMap (alpha0.trans alpha1) beta) +
          mappedTorus2ChainZ (loopPairMap alpha0 beta) := by
    simpa only [edgeChain, evaluation_edgeA sigma beta 0 alpha1 h0,
      evaluation_edgeB sigma beta 0 alpha1 h0,
      evaluation_edgeA sigma beta 1 (alpha0.trans alpha1) h1,
      evaluation_edgeB sigma beta 1 (alpha0.trans alpha1) h1,
      evaluation_edgeA sigma beta 2 alpha0 h2,
      evaluation_edgeB sigma beta 2 alpha0 h2,
      mappedTorus2ChainZ_eq_literal] using prismChain_boundary sigma beta
  have hz := classes_of_boundary (loopPairMap alpha0 beta)
    (loopPairMap (alpha0.trans alpha1) beta) (loopPairMap alpha1 beta)
    (prismChain sigma beta) hboundary.symm
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    mappedTorus2ClassZ (loopPairMap alpha0 beta) +
        mappedTorus2ClassZ (loopPairMap alpha1 beta) -
        mappedTorus2ClassZ (loopPairMap (alpha0.trans alpha1) beta) =
      mappedTorus2ClassZ (loopPairMap alpha1 beta) -
        mappedTorus2ClassZ (loopPairMap (alpha0.trans alpha1) beta) +
        mappedTorus2ClassZ (loopPairMap alpha0 beta) := by abel
    _ = 0 := hz

end KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat
