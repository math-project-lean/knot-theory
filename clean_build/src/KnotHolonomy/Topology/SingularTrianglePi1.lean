import KnotHolonomy.Topology.SingularLoopClass

/-!
# Actual singular triangle relations in the based fundamental group

All edge paths are literal affine faces of actual topological simplices.
Path interpolation in the actual convex standard triangle proves the relation.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.SingularTrianglePi1
open SingularLoopClass
abbrev Triangle := StdSimplex ℝ (Fin 3)

/-- Literal convex interpolation between paths in the actual standard triangle. -/
def trianglePathHomotopy {a b : Triangle} (γ δ : Path a b) : Path.Homotopy γ δ where
  toFun q := convexCombPair (R := ℝ) (unitInterval.symm q.1) q.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (γ q.2) (δ q.2)
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff.mpr
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hγ : Continuous (fun (q : unitInterval × unitInterval) ↦ (γ q.2).weights i) := (StdSimplex.continuous_weights_apply ℝ i).comp (γ.continuous.comp continuous_snd)
    have hδ : Continuous (fun (q : unitInterval × unitInterval) ↦ (δ q.2).weights i) := (StdSimplex.continuous_weights_apply ℝ i).comp (δ.continuous.comp continuous_snd)
    fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp
  prop' t s hs := by
    rcases hs with hs | hs
    · simp [hs]
    · rw [Set.mem_singleton_iff] at hs
      simp [hs]

/-- The literal standard edge opposite vertex i, directed by the inherited vertex order. -/
def standardEdge (i : Fin 3) :
    Path (StdSimplex.single (R := ℝ) (Fin.succAbove i (0 : Fin 2)))
      (StdSimplex.single (R := ℝ) (Fin.succAbove i (1 : Fin 2))) where
  toFun t := faceMap i (oneSimplexHomeomorph.symm t)
  continuous_toFun := (faceMap i).continuous.comp oneSimplexHomeomorph.symm.continuous
  source' := by simp [faceMap, StdSimplex.map_single]; rfl
  target' := by simp [faceMap, StdSimplex.map_single]; rfl

abbrev edge01 : Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (StdSimplex.single (R := ℝ) (1 : Fin 3)) := standardEdge 2
abbrev edge12 : Path (StdSimplex.single (R := ℝ) (1 : Fin 3)) (StdSimplex.single (R := ℝ) (2 : Fin 3)) := standardEdge 0
abbrev edge02 : Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (StdSimplex.single (R := ℝ) (2 : Fin 3)) := standardEdge 1

/-- The actual two-edge boundary path and direct edge are homotopic inside the actual triangle. -/
def standardTriangleHomotopy : Path.Homotopy (edge01.trans edge12) edge02 :=
  trianglePathHomotopy _ _

variable {X : Type u} [TopologicalSpace X]

/-- Decode an actual continuous singular edge into its literal path. -/
def edgePath (σ : C(StdSimplex ℝ (Fin 2), X)) :
    Path (σ (StdSimplex.single (R := ℝ) 0)) (σ (StdSimplex.single (R := ℝ) 1)) where
  toFun t := σ (oneSimplexHomeomorph.symm t)
  continuous_toFun := σ.continuous.comp oneSimplexHomeomorph.symm.continuous
  source' := by simp [oneSimplexHomeomorph]
  target' := by simp [oneSimplexHomeomorph]

/-- Decoding and re-encoding is the actual identity on continuous singular edges. -/
theorem pathSimplex_edgePath (σ : C(StdSimplex ℝ (Fin 2), X)) :
    pathSimplex (edgePath σ) = singularSimplex σ := by
  unfold pathSimplex
  congr 1
  ext p
  change σ (oneSimplexHomeomorph.symm (oneSimplexHomeomorph p)) = σ p
  rw [oneSimplexHomeomorph.symm_apply_apply]

/-- The actual triangle edge-path relation after applying the actual continuous simplex. -/
theorem triangle_edge_relation (σ : C(Triangle, X)) :
    Path.Homotopic ((edge01.map σ.continuous).trans (edge12.map σ.continuous))
      (edge02.map σ.continuous) := by
  rw [← Path.map_trans]
  exact ⟨standardTriangleHomotopy.map σ⟩


@[simp] theorem faceMap_single (i : Fin 3) (j : Fin 2) :
    faceMap i (StdSimplex.single (R := ℝ) j) = StdSimplex.single (R := ℝ) (Fin.succAbove i j) := by
  change (StdSimplex.single (R := ℝ) j).map (Fin.succAbove i) = _
  exact StdSimplex.map_single _ _

/-- Close a literal edge with literal selected basepoint paths, in the actual groupoid. -/
def closePathClass {x a b : X} (η : ∀ y : X, Path x y) (p : Path a b) : FundamentalGroup X x :=
  (⟦η a⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a) ≫
    (⟦p⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ≫
      CategoryTheory.inv (C := FundamentalGroupoid X) (⟦η b⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk b)

theorem closePathClass_cast {x a b a' b' : X} (η : ∀ y : X, Path x y)
    (p : Path a b) (ha : a' = a) (hb : b' = b) :
    closePathClass η (p.cast ha hb) = closePathClass η p := by
  cases ha
  cases hb
  rfl

theorem closePathClass_homotopic {x a b : X} (η : ∀ y : X, Path x y)
    {p q : Path a b} (h : Path.Homotopic p q) : closePathClass η p = closePathClass η q := by
  unfold closePathClass
  rw [show (⟦p⟧ : Path.Homotopic.Quotient a b) = ⟦q⟧ from Quotient.sound h]

/-- Middle selected endpoint paths cancel in the actual fundamental groupoid. -/
theorem closePathClass_trans {x a b c : X} (η : ∀ y : X, Path x y) (p : Path a b) (q : Path b c) :
    closePathClass η (p.trans q) = closePathClass η q * closePathClass η p := by
  unfold closePathClass
  change (⟦η a⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a) ≫
      ((⟦p⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ≫
        (⟦q⟧ : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c)) ≫ CategoryTheory.inv (C := FundamentalGroupoid X) (⟦η c⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk c) =
    ((⟦η a⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a) ≫ ⟦p⟧ ≫ CategoryTheory.inv (C := FundamentalGroupoid X) (⟦η b⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk b)) ≫
      ((⟦η b⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk b) ≫ ⟦q⟧ ≫ CategoryTheory.inv (C := FundamentalGroupoid X) (⟦η c⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk c))
  simp [Category.assoc]

/-- Close an actual continuous singular edge; no fundamental-group/homology equivalence is assumed. -/
def closedEdgeClass {x : X} (η : ∀ y : X, Path x y) (σ : C(StdSimplex ℝ (Fin 2), X)) :
    FundamentalGroup X x := closePathClass η (edgePath σ)

theorem closedEdgeClass_face {x : X} (η : ∀ y : X, Path x y) (σ : C(Triangle, X)) (i : Fin 3) :
    closedEdgeClass η (σ.comp (faceMap i)) = closePathClass η ((standardEdge i).map σ.continuous) := by
  have hs : σ (faceMap i (StdSimplex.single (R := ℝ) (0 : Fin 2))) =
      σ (StdSimplex.single (R := ℝ) (Fin.succAbove i (0 : Fin 2))) := congrArg σ (faceMap_single i 0)
  have ht : σ (faceMap i (StdSimplex.single (R := ℝ) (1 : Fin 2))) =
      σ (StdSimplex.single (R := ℝ) (Fin.succAbove i (1 : Fin 2))) := congrArg σ (faceMap_single i 1)
  have hp : edgePath (σ.comp (faceMap i)) = ((standardEdge i).map σ.continuous).cast hs ht := by
    ext t
    rfl
  rw [closedEdgeClass, hp, closePathClass_cast]

/-- Actual face relation for the based loops obtained by closing all three singular edges. -/
theorem closedTriangle_relation {x : X} (η : ∀ y : X, Path x y) (σ : C(Triangle, X)) :
    closedEdgeClass η (σ.comp (faceMap 1)) =
      closedEdgeClass η (σ.comp (faceMap 0)) * closedEdgeClass η (σ.comp (faceMap 2)) := by
  rw [closedEdgeClass_face, closedEdgeClass_face, closedEdgeClass_face]
  change closePathClass η (edge02.map σ.continuous) =
    closePathClass η (edge12.map σ.continuous) * closePathClass η (edge01.map σ.continuous)
  rw [← closePathClass_trans]
  exact (closePathClass_homotopic η (triangle_edge_relation σ)).symm

/-- The actual closed-edge class in the actual integral commutator quotient. -/
def closedEdgeAbelian {x : X} (η : ∀ y : X, Path x y) (σ : C(StdSimplex ℝ (Fin 2), X)) :
    Additive (Abelianization (FundamentalGroup X x)) :=
  Additive.ofMul (Abelianization.of (closedEdgeClass η σ))

/-- The genuine singular triangle boundary maps to zero in the actual abelianized loop module. -/
theorem closedTriangle_abelian_boundary {x : X} (η : ∀ y : X, Path x y) (σ : C(Triangle, X)) :
    closedEdgeAbelian η (σ.comp (faceMap 0)) - closedEdgeAbelian η (σ.comp (faceMap 1)) +
      closedEdgeAbelian η (σ.comp (faceMap 2)) = 0 := by
  have h : closedEdgeAbelian η (σ.comp (faceMap 1)) =
      closedEdgeAbelian η (σ.comp (faceMap 0)) + closedEdgeAbelian η (σ.comp (faceMap 2)) := by
    unfold closedEdgeAbelian
    rw [closedTriangle_relation, map_mul]
    rfl
  rw [h]
  abel

end KnotHolonomy.Topology.SingularTrianglePi1




