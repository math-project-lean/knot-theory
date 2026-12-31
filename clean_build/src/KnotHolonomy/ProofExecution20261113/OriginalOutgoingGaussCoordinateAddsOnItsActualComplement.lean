import KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
import KnotHolonomy.Family.DoubleTwistComplementInfinity

/-! The original B−A torus cycle on the actual positive double-twist
spatial complement. The three singular 3-simplices lie in the square;
they are not nondegenerate geometric tetrahedra, nor assumed to vanish. -/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.Family.DoubleTwistCurve
open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop)
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.Family.DoubleTwistComplementInfinity

namespace KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Topology.SingularLoopClass
open IntegralSingularLoopClass IntegralTorusGaussCycle

private abbrev Sq := unitInterval × unitInterval

private def cutHalf (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def cutOther (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def weighted {n : ℕ} (v : Fin (n+1) → unitInterval) :
    C(StdSimplex ℝ (Fin (n+1)), unitInterval) where
  toFun p := ⟨∑ i, p.weights i * (v i : ℝ),
    Finset.sum_nonneg fun i _ => mul_nonneg (p.weights_nonneg i) (v i).property.1,
    calc
      (∑ i, p.weights i * (v i : ℝ)) ≤ ∑ i, p.weights i :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (p.weights_nonneg i) (v i).property.2
      _ = 1 := p.total_of_fintype⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const).subtype_mk _

private def affine {n : ℕ} (v : Fin (n+1) → Sq) :
    C(StdSimplex ℝ (Fin (n+1)), Sq) :=
  (weighted (fun i => (v i).1)).prodMk (weighted (fun i => (v i).2))

private def mid : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
private def u : Sq := (0,0)
private def v : Sq := (0,1)
private def p : Sq := (mid,0)
private def q : Sq := (mid,1)
private def w : Sq := (1,0)
private def z : Sq := (1,1)

private theorem weighted_face (b : Fin 4 → unitInterval)
    (i : Fin 4) (t : StdSimplex ℝ (Fin 3)) :
    weighted (n:=3) b (faceMap i t) = weighted (n:=2) (b ∘ Fin.succAbove i) t := by
  apply Subtype.ext
  change (∑ j, (t.weights.mapDomain (Fin.succAbove i)) j * (b j : ℝ)) =
    ∑ k, t.weights k * (b (i.succAbove k) : ℝ)
  fin_cases i <;> simp [Finsupp.mapDomain_fintype, Fin.sum_univ_succ, Fin.succAbove]

private theorem affine_face (b : Fin 4 → Sq) (i : Fin 4) (t : StdSimplex ℝ (Fin 3)) :
    affine (n:=3) b (faceMap i t) = affine (n:=2) (b ∘ Fin.succAbove i) t := by
  exact Prod.ext (weighted_face (fun j => (b j).1) i t)
    (weighted_face (fun j => (b j).2) i t)

private theorem affine_triangles (t : StdSimplex ℝ (Fin 3)) :
    affine (n:=2) ![u,v,z] t = triangleSquareA t ∧
    affine (n:=2) ![u,w,z] t = triangleSquareB t ∧
    affine (n:=2) ![u,v,q] t = (cutHalf (triangleSquareA t).1, (triangleSquareA t).2) ∧
    affine (n:=2) ![u,p,q] t = (cutHalf (triangleSquareB t).1, (triangleSquareB t).2) ∧
    affine (n:=2) ![p,q,z] t = (cutOther (triangleSquareA t).1, (triangleSquareA t).2) ∧
    affine (n:=2) ![p,w,z] t = (cutOther (triangleSquareB t).1, (triangleSquareB t).2) := by
  have h : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using t.total_of_fintype
  have hA1 : ((triangleSquareA t).1 : ℝ) = t.weights 2 := rfl
  have hA2 : ((triangleSquareA t).2 : ℝ) = t.weights 1 + t.weights 2 := rfl
  have hB1 : ((triangleSquareB t).1 : ℝ) = t.weights 1 + t.weights 2 := rfl
  have hB2 : ((triangleSquareB t).2 : ℝ) = t.weights 2 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Prod.ext <;> apply Subtype.ext <;>
    simp [affine, weighted, hA1,hA2,hB1,hB2,
      u,v,p,q,w,z,mid,cutHalf,cutOther,Fin.sum_univ_three] <;> linarith

variable {Y : Type} [TopologicalSpace Y]

private def simplex {n : ℕ} (F : C(Torus,Y)) (b : Fin (n+1) → Sq) :
    (singularSet Y) _⦋n⦌ :=
  singularSimplex (F.comp (torusSquare.comp (affine b)))

private def faceChain (F : C(Torus,Y)) (a b c : Sq) :
    integerCoefficient.{0} ⟶ (chainComplexZ Y).X 2 :=
  (singularSet Y).ιChainComplex (simplex F ![a,b,c])

private def tetraChain (F : C(Torus,Y)) (a b c e : Sq) :
    integerCoefficient.{0} ⟶ (chainComplexZ Y).X 3 :=
  (singularSet Y).ιChainComplex (simplex F ![a,b,c,e])

private theorem simplex_face (F : C(Torus,Y)) (b : Fin 4 → Sq) (i : Fin 4) :
    (singularSet Y).δ i (simplex F b) = simplex F (b ∘ Fin.succAbove i) := by
  rw [simplex, singularSimplex_face, simplex]
  apply congrArg singularSimplex
  ext t
  simp only [ContinuousMap.comp_apply, affine_face]

private theorem tetra_boundary (F : C(Torus,Y)) (a b c e : Sq) :
    tetraChain F a b c e ≫ (chainComplexZ Y).d 3 2 =
      faceChain F b c e - faceChain F a c e +
        faceChain F a b e - faceChain F a b c := by
  rw [tetraChain, SSet.ιChainComplex_d]
  simp only [Fin.sum_univ_succ, simplex_face, faceChain]
  -- The four restrictions delete one vertex and keep the remaining order.
  have hv (i : Fin 4) : (![a,b,c,e] : Fin 4 → Sq) ∘ Fin.succAbove i =
      ![![b,c,e], ![a,c,e], ![a,b,e], ![a,b,c]] i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : (![a,b,c,e] : Fin 4 → Sq) ∘ Fin.succ = ![b,c,e] := by
    funext j
    fin_cases j <;> rfl
  simp [hv, h0, sub_eq_add_neg]
  abel

private theorem horizontal_cancel (F : C(Torus,Y)) :
    faceChain F v q z = faceChain F u p w := by
  unfold faceChain simplex
  congr 1
  apply congrArg singularSimplex
  ext t
  have h : t.weights 0 + t.weights 1 + t.weights 2 = 1 := by
    have ht : (∑ i : Fin 3, t.weights i) = 1 := t.total_of_fintype
    simpa only [Fin.sum_univ_three] using ht
  have h1 : (affine (n:=2) ![v,q,z] t).1 = (affine (n:=2) ![u,p,w] t).1 := rfl
  have h2 : (affine (n:=2) ![v,q,z] t).2 = 1 := by
    apply Subtype.ext
    simpa [affine, weighted, v,q,z,Fin.sum_univ_three] using h
  have h3 : (affine (n:=2) ![u,p,w] t).2 = 0 := by
    apply Subtype.ext
    simp [affine, weighted, u,p,w,Fin.sum_univ_three]
  change F (torusSquare (affine (n:=2) ![v,q,z] t)) =
         F (torusSquare (affine (n:=2) ![u,p,w] t))
  apply congrArg F
  have e1 : affine (n:=2) ![v,q,z] t = ((affine (n:=2) ![u,p,w] t).1, 1) :=
    Prod.ext h1 h2
  have e0 : affine (n:=2) ![u,p,w] t = ((affine (n:=2) ![u,p,w] t).1, 0) :=
    Prod.ext rfl h3
  exact (congrArg torusSquare e1).trans
    ((torusSquare_horizontal_endpoints _).trans (congrArg torusSquare e0).symm)

private theorem actual_split (F L R : C(Torus,Y))
    (hL : ∀ s t : unitInterval, F (torusSquare (cutHalf s,t)) = L (torusSquare (s,t)))
    (hR : ∀ s t : unitInterval, F (torusSquare (cutOther s,t)) = R (torusSquare (s,t))) :
    mappedTorus2ClassZ F = mappedTorus2ClassZ L + mappedTorus2ClassZ R := by
  have hcross (G : C(Torus,Y)) (a b c : Sq)
      (S : C(StdSimplex ℝ (Fin 3),Sq))
      (hc : ∀ t, F (torusSquare (affine (n:=2) ![a,b,c] t)) = G (torusSquare (S t))) :
      faceChain F a b c = (singularSet Y).ιChainComplex
        (singularSimplex (G.comp (torusSquare.comp S))) := by
    apply congrArg (fun e : (singularSet Y) _⦋2⦌ => (singularSet Y).ιChainComplex e)
    apply congrArg singularSimplex
    exact ContinuousMap.ext hc
  have hA := hcross F u v z triangleSquareA (fun t => by rw [(affine_triangles t).1])
  have hB := hcross F u w z triangleSquareB (fun t => by rw [(affine_triangles t).2.1])
  have hLA := hcross L u v q triangleSquareA (fun t => by rw [(affine_triangles t).2.2.1]; exact hL _ _)
  have hLB := hcross L u p q triangleSquareB (fun t => by rw [(affine_triangles t).2.2.2.1]; exact hL _ _)
  have hRA := hcross R p q z triangleSquareA (fun t => by rw [(affine_triangles t).2.2.2.2.1]; exact hR _ _)
  have hRB := hcross R p w z triangleSquareB (fun t => by rw [(affine_triangles t).2.2.2.2.2]; exact hR _ _)
  let fill := tetraChain F u p q z - tetraChain F u p w z - tetraChain F u v q z
  have hfill : fill ≫ (chainComplexZ Y).d 3 2 =
      mappedTorus2ChainZ F - mappedTorus2ChainZ L - mappedTorus2ChainZ R := by
    simp only [fill, Preadditive.sub_comp, tetra_boundary, horizontal_cancel,
      mappedTorus2ChainZ_eq_literal, mappedTorusSimplexA, mappedTorusSimplexB]
    rw [← hA,← hB,← hLA,← hLB,← hRA,← hRB]
    abel
  have hcyc : fill ≫ (chainComplexZ Y).toCycles 3 2 =
      mappedTorus2CycleZ F - mappedTorus2CycleZ L - mappedTorus2CycleZ R := by
    apply (cancel_mono ((chainComplexZ Y).iCycles 2)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.sub_comp,
      mappedTorus2CycleZ_iCycles, hfill]
  have hcls : (mappedTorus2CycleZ F - mappedTorus2CycleZ L - mappedTorus2CycleZ R) ≫
      (chainComplexZ Y).homologyπ 2 = 0 := by
    rw [← hcyc, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hcls
  have heq : mappedTorus2ClassMapZ F = mappedTorus2ClassMapZ L + mappedTorus2ClassMapZ R := by
    exact sub_eq_zero.mp (by
      rw [← sub_sub]
      exact hcls)
  simpa only [mappedTorus2ClassZ, ModuleCat.hom_add, LinearMap.add_apply] using
    congrArg (fun m : integerCoefficient.{0} ⟶ HnObjectZ 2 Y =>
      m.hom (ULift.up (1 : ℤ))) heq

/-- Actual coordinate difference in the chart of the original physical representative.
The first clock is the oriented knot and the second is the complement loop. -/
private def actualDifference (m : ℕ) {b : SpatialComplement m} (γ : Path b b)
    (x : Torus) : E3 :=
  versionCoordinates .positive
    ((closedLoopMap γ x.2).1 - circleCurve m (closedLoopMap positiveLoop x.1))

def orderedGauss (m : ℕ) {b : SpatialComplement m} (γ : Path b b) :
    C(Torus,Sphere2) :=
  normalizeToSphere2 (actualDifference m γ)
    ((versionCoordinates .positive).continuous.comp
      (((continuous_subtype_val.comp (closedLoopMap γ).continuous).comp continuous_snd).sub
        (((circleCurve_smooth m).continuous.comp (closedLoopMap positiveLoop).continuous).comp
          continuous_fst)))
    (fun x h => by
      have he := (versionCoordinates .positive).injective
        (h.trans (map_zero (versionCoordinates .positive)).symm)
      exact (closedLoopMap γ x.2).property
        ⟨closedLoopMap positiveLoop x.1, (sub_eq_zero.mp he).symm⟩)

private theorem trans_half {X : Type} [TopologicalSpace X] {b : X}
    (γ δ : Path b b) (s : unitInterval) : (γ.trans δ) (cutHalf s) = γ s := by
  rw [Path.trans_apply, dite_eq_left (show (cutHalf s : ℝ) ≤ 1 / 2 by
    dsimp [cutHalf]; linarith [s.property.2])]
  congr 1
  apply Subtype.ext
  dsimp [cutHalf]
  ring

private theorem trans_other {X : Type} [TopologicalSpace X] {b : X}
    (γ δ : Path b b) (s : unitInterval) : (γ.trans δ) (cutOther s) = δ s := by
  rw [Path.trans_apply]
  split_ifs with h
  · have h0 : s = 0 := by
      apply Subtype.ext
      change (s : ℝ) = 0
      dsimp [cutOther] at h
      linarith [s.property.1]
    subst s
    rw [δ.source]
    convert γ.target using 1
    congr 1
    apply Subtype.ext
    norm_num [cutOther]
  · congr 1
    apply Subtype.ext
    dsimp [cutOther]
    ring

/-- For the actual outgoing source spatial complement, concatenate in its original
second Gauss clock. The earlier clock reversal is applied twice to retain the
original outward coordinate and is not used to infer a meridian sign. -/
private theorem exact_gauss_add
    (m : ℕ) {b : SpatialComplement m} (γ δ : Path b b) :
    gaussCoordinate (orderedGauss m (γ.trans δ)) =
      gaussCoordinate (orderedGauss m γ) + gaussCoordinate (orderedGauss m δ) := by
  let F := orderedGauss m (γ.trans δ)
  let L := orderedGauss m γ
  let R := orderedGauss m δ
  have hL (s t : unitInterval) :
      (F.comp torusSwap) (torusSquare (cutHalf s,t)) = (L.comp torusSwap) (torusSquare (s,t)) := by
    apply Subtype.ext
    simp only [F,L,ContinuousMap.comp_apply, torusSwap, ContinuousMap.coe_mk,
      Prod.swap, torusSquare_apply, normalizeToSphere2_coe, orderedGauss, actualDifference,
      closedLoopMap_apply]
    rw [trans_half]
  have hR (s t : unitInterval) :
      (F.comp torusSwap) (torusSquare (cutOther s,t)) = (R.comp torusSwap) (torusSquare (s,t)) := by
    apply Subtype.ext
    simp only [F,R,ContinuousMap.comp_apply, torusSwap, ContinuousMap.coe_mk,
      Prod.swap, torusSquare_apply, normalizeToSphere2_coe, orderedGauss, actualDifference,
      closedLoopMap_apply]
    rw [trans_other]
  have hh := actual_split (F.comp torusSwap) (L.comp torusSwap) (R.comp torusSwap) hL hR
  have hg := congrArg IntegralHurewiczSphereEquator.sphere2EquatorCoordinatesZ hh
  simp only [map_add, ← torus2ClassZ_naturality] at hg
  change gaussCoordinate (F.comp torusSwap) =
    gaussCoordinate (L.comp torusSwap) + gaussCoordinate (R.comp torusSwap) at hg
  rw [gaussCoordinate_precompose_swap, gaussCoordinate_precompose_swap,
    gaussCoordinate_precompose_swap, ← neg_add] at hg
  exact neg_injective hg
/-- The output map is fixed pointwise in the native Euclidean chart. Both the
same clock and the same sphere class are read on every concatenation. -/
theorem actual_outgoing_gauss_coordinate_adds_on_the_same_based_complement :
  ∀ (m : ℕ), ∃ G : (b : SpatialComplement m) → Path b b → C(Torus, Sphere2),
    (∀ (b : SpatialComplement m) (γ : Path b b) (x : Torus),
      (G b γ x : E3) =
        ‖versionCoordinates .positive
          ((closedLoopMap γ x.2).1 - circleCurve m (closedLoopMap positiveLoop x.1))‖⁻¹ •
        versionCoordinates .positive
          ((closedLoopMap γ x.2).1 - circleCurve m (closedLoopMap positiveLoop x.1))) ∧
    ∀ (b : SpatialComplement m) (γ δ : Path b b),
      gaussCoordinate (G b (γ.trans δ)) =
        gaussCoordinate (G b γ) + gaussCoordinate (G b δ) := by
  intro m
  refine ⟨(fun _ γ => orderedGauss m γ), ?_, ?_⟩
  · intro b γ x
    exact normalizeToSphere2_coe _ _ _ _
  · intro b γ δ
    exact exact_gauss_add m γ δ
end KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
