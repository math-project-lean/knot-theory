import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeFrontAbsoluteExcision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev RawTriangle := StdSimplex ℝ (Fin 3) → V 2
def trueTriangle (b : Bool) : RawTriangle := cubeSimplexValue 2 (planePerm b)
def orderedTriangleValue (L : RawTriangle → ℤ) : ℤ := L (trueTriangle false) - L (trueTriangle true)
theorem actual_four_cube_AW_pairing (L R : RawTriangle → ℤ)
    (outside : ∀ σ, (∀ t, σ t ≠ 0) → L σ = 0) :
    (∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) *
      (L (cube22Face u false) * R (cube22Face u true))) = orderedTriangleValue L * orderedTriangleValue R := by
  have row (s : Fin 6) (a b : Bool) :
      (blockSign a * blockSign b * shuffleSign22 s) *
      (L (cube22Face (s,a,b) false) * R (cube22Face (s,a,b) true)) =
      if s = 0 then (blockSign a * blockSign b) * (L (trueTriangle a) * R (trueTriangle b)) else 0 := by
    by_cases h : s = 0
    · subst s
      have F : cube22Face (0,a,b) false = trueTriangle a := funext (straight_face_original _ rfl false)
      have G : cube22Face (0,a,b) true = trueTriangle b := funext (straight_face_original _ rfl true)
      simp [F,G,shuffleSign22]
    · obtain ⟨i,hi⟩ := mixed_front_outside_support (s,a,b) h
      have hz := outside (cube22Face (s,a,b) false) (fun t ht => by
        have q := hi t; rw [ht] at q; change (0:ℝ) = -1 at q; norm_num at q)
      simp [h,hz]
  simp only [Shuffle22Index,Fintype.sum_prod_type,row]
  simp [Fin.sum_univ_succ,Fintype.sum_bool,blockSign,orderedTriangleValue]
  ring
#print axioms actual_four_cube_AW_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
